import SOA.Solomonoff.Levin
import SOA.Solomonoff.Universal

set_option autoImplicit false

/-!
# Measures on infinite bit sequences from their cylinder functions

A function `μ : List Bool → ℝ≥0∞` that is additive, `μ (x ++ [false]) + μ (x ++ [true]) = μ x`,
with `μ []` finite, is the cylinder function of exactly one finite measure on infinite bit
sequences. This is the Kolmogorov extension theorem for the Cantor space; here it is obtained
from Mathlib's infinite product measure without a separate extension argument.

## The construction

Take independent bits `u z`, one for every finite string `z`, where `u z` is `false` with
probability `μ (z ++ [false]) / μ z` (`treeMeasure`). Reading them along the path they
themselves select, `path u`, gives a random sequence. The event that the path begins with `x`
is a finite box in the product, of probability `μ x / μ []` (`measure_pathCyl`).

## Main definitions

* `cyl x`: the sequences that begin with `x`.
* `seqMeasure μ`: the measure with cylinder function `μ`.

## Main results

* `seqMeasure_cyl`: `seqMeasure μ (cyl x) = μ x`.
* `measure_ext_of_cyl`: finite measures on sequences that agree on cylinders are equal.
* `smul_le_of_cyl_le`: an inequality `c * Q (cyl x) ≤ P (cyl x)` on all cylinders extends to
  `c • Q ≤ P`. This is the step that Müller (*Law without law*, proof of Theorem 4.4) calls
  "elementary measure theory".
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-- The cylinder of `x`: the infinite sequences that begin with `x`. -/
def cyl (x : List Bool) : Set Tape := {ω | ω.take x.length = x}

theorem measurableSet_cyl (x : List Bool) : MeasurableSet (cyl x) := measurableSet_take_eq _ _

@[simp] theorem cyl_nil : cyl [] = Set.univ :=
  Set.eq_univ_of_forall fun ω => by simp [cyl, Tape.take]

theorem mem_cyl_append_singleton {ω : Tape} {x : List Bool} {b : Bool} :
    ω ∈ cyl (x ++ [b]) ↔ ω ∈ cyl x ∧ ω x.length = b := by
  simp only [cyl, Set.mem_ofPred_eq, List.length_append, List.length_singleton, Tape.take_succ,
    List.append_singleton_inj]

/-- Every measure is additive on cylinders. -/
theorem measure_cyl_add (P : Measure Tape) (x : List Bool) :
    P (cyl (x ++ [false])) + P (cyl (x ++ [true])) = P (cyl x) := by
  have hunion : cyl x = cyl (x ++ [false]) ∪ cyl (x ++ [true]) := by
    ext ω
    simp only [Set.mem_union, mem_cyl_append_singleton, ← and_or_left,
      Bool.eq_false_or_eq_true_self, and_true]
  have hd : Disjoint (cyl (x ++ [false])) (cyl (x ++ [true])) :=
    Set.disjoint_left.2 fun ω h₁ h₂ => by
      have := (mem_cyl_append_singleton.1 h₁).2.symm.trans (mem_cyl_append_singleton.1 h₂).2
      exact absurd this (by decide)
  rw [hunion, measure_union hd (measurableSet_cyl _)]

/-! ### Uniqueness -/

theorem isPiSystem_range_cyl : IsPiSystem (Set.range cyl) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨ω, hx, hy⟩
  rcases Tape.take_eq_take_prefix hx hy with h | h
  · refine ⟨y, Set.Subset.antisymm (fun ω' hω' => ⟨?_, hω'⟩) Set.inter_subset_right⟩
    exact (Tape.prefix_take_iff h.length_le).1
      (by rw [show ω'.take y.length = y from hω']; exact h)
  · refine ⟨x, Set.Subset.antisymm (fun ω' hω' => ⟨hω', ?_⟩) Set.inter_subset_left⟩
    exact (Tape.prefix_take_iff h.length_le).1
      (by rw [show ω'.take x.length = x from hω']; exact h)

theorem generateFrom_range_cyl :
    MeasurableSpace.generateFrom (Set.range cyl) = (inferInstance : MeasurableSpace Tape) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_cyl x
  · refine iSup_le fun i => ?_
    rintro _ ⟨S, -, rfl⟩
    have : (fun ω : Tape => ω i) ⁻¹' S =
        ⋃ x ∈ {x : List Bool | ∃ h : i < x.length, x[i] ∈ S}, cyl x := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        exact ⟨ω.take (i + 1), ⟨by simp, by simpa using h⟩, by simp [cyl]⟩
      · rintro ⟨x, ⟨hi, hx⟩, hω⟩
        rwa [← (Tape.take_eq_iff.1 hω).2 i hi] at hx
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun x _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩

/-- Finite measures on bit sequences that agree on all cylinders are equal. -/
theorem measure_ext_of_cyl {P Q : Measure Tape} [IsFiniteMeasure P]
    (h : ∀ x, P (cyl x) = Q (cyl x)) : P = Q :=
  ext_of_generate_finite (Set.range cyl) generateFrom_range_cyl.symm isPiSystem_range_cyl
    (by rintro _ ⟨x, rfl⟩; exact h x) (by simpa using h [])

/-! ### Existence -/

/-- The distribution of a bit that is `false` with probability `min c 1`. -/
noncomputable def bitDist (c : ℝ≥0∞) : Measure Bool :=
  min c 1 • Measure.dirac false + (1 - min c 1) • Measure.dirac true

instance (c : ℝ≥0∞) : IsProbabilityMeasure (bitDist c) :=
  ⟨by simp [bitDist, add_tsub_cancel_of_le (min_le_right c 1)]⟩

theorem bitDist_false (c : ℝ≥0∞) : bitDist c {false} = min c 1 := by
  simp [bitDist]

theorem bitDist_true (c : ℝ≥0∞) : bitDist c {true} = 1 - min c 1 := by
  simp [bitDist]

/-- The conditional probabilities of an additive function multiply back to it. -/
theorem bitDist_mul {μ : List Bool → ℝ≥0∞} {y : List Bool} (hy : μ y ≠ ⊤)
    (hadd : μ (y ++ [false]) + μ (y ++ [true]) = μ y) (b : Bool) :
    bitDist (μ (y ++ [false]) / μ y) {b} * μ y = μ (y ++ [b]) := by
  rcases eq_or_ne (μ y) 0 with h0 | h0
  · rw [h0, mul_zero]
    rw [h0, add_eq_zero] at hadd
    cases b
    · exact hadd.1.symm
    · exact hadd.2.symm
  · have hle : μ (y ++ [false]) / μ y ≤ 1 :=
      ENNReal.div_le_of_le_mul (by rw [one_mul, ← hadd]; exact le_self_add)
    cases b
    · rw [bitDist_false, min_eq_left hle, ENNReal.div_mul_cancel h0 hy]
    · rw [bitDist_true, min_eq_left hle, ENNReal.sub_mul fun _ _ => hy, one_mul,
        ENNReal.div_mul_cancel h0 hy]
      refine ENNReal.sub_eq_of_eq_add ?_ (by rw [add_comm]; exact hadd.symm)
      exact ne_top_of_le_ne_top hy (hadd ▸ le_self_add)

variable (μ : List Bool → ℝ≥0∞)

/-- Independent bits, one for each finite string `z`: the bit at `z` is `false` with the
conditional probability `μ (z ++ [false]) / μ z`. -/
noncomputable def treeMeasure : Measure (List Bool → Bool) :=
  Measure.infinitePi fun z => bitDist (μ (z ++ [false]) / μ z)

instance : IsProbabilityMeasure (treeMeasure μ) := by
  unfold treeMeasure
  infer_instance

/-- The first `n` bits of the path selected by the bits `u`. -/
def pathPrefix (u : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => pathPrefix u n ++ [u (pathPrefix u n)]

/-- The path selected by the bits `u`: after the history `z`, the next bit is `u z`. -/
def path (u : List Bool → Bool) : Tape := fun n => u (pathPrefix u n)

theorem take_path (u : List Bool → Bool) (n : ℕ) : (path u).take n = pathPrefix u n := by
  induction n with
  | zero => simp [Tape.take, pathPrefix]
  | succ n ih => rw [Tape.take_succ, ih, pathPrefix, path]

/-- The event that the selected path begins with `x`. -/
def pathCyl (x : List Bool) : Set (List Bool → Bool) := path ⁻¹' cyl x

theorem mem_pathCyl_append_singleton {u : List Bool → Bool} {x : List Bool} {b : Bool} :
    u ∈ pathCyl (x ++ [b]) ↔ u ∈ pathCyl x ∧ u x = b := by
  simp only [pathCyl, Set.mem_preimage, mem_cyl_append_singleton]
  refine and_congr_right fun h => ?_
  have hx : pathPrefix u x.length = x := (take_path u _).symm.trans h
  rw [path, hx]

variable {μ}

/-- The event that the path begins with `x` is a finite box, and its probability is
`μ x / μ []`. -/
theorem exists_box (hfin : ∀ x, μ x ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    ∃ (s : Finset (List Bool)) (t : List Bool → Set Bool),
      (∀ z ∈ s, z.length < x.length) ∧ pathCyl x = (s : Set (List Bool)).pi t ∧
        μ [] * ∏ z ∈ s, bitDist (μ (z ++ [false]) / μ z) (t z) = μ x := by
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨∅, fun _ => Set.univ, by simp, by simp [pathCyl], by simp⟩
  | append_singleton y b ih =>
    obtain ⟨s, t, hs, hbox, hprod⟩ := ih
    have hy : y ∉ s := fun h => lt_irrefl _ (hs y h)
    refine ⟨insert y s, Function.update t y {b}, fun z hz => ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Nat.lt_succ_self _
      · exact (hs z hz).trans (Nat.lt_succ_self _)
    · have hcongr : (s : Set (List Bool)).pi (Function.update t y {b}) = (s : Set _).pi t :=
        Set.pi_congr rfl fun z hz => Function.update_of_ne (fun h : z = y => hy (h ▸ hz)) _ _
      ext u
      rw [mem_pathCyl_append_singleton, Finset.coe_insert, Set.insert_pi, hcongr, hbox]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.eval, Function.update_self,
        Set.mem_singleton_iff, and_comm]
    · have hcongr : ∏ z ∈ s, bitDist (μ (z ++ [false]) / μ z) (Function.update t y {b} z) =
          ∏ z ∈ s, bitDist (μ (z ++ [false]) / μ z) (t z) :=
        Finset.prod_congr rfl fun z hz => by
          rw [Function.update_of_ne (fun h : z = y => hy (h ▸ hz))]
      rw [Finset.prod_insert hy, Function.update_self, hcongr, mul_left_comm, hprod,
        bitDist_mul (hfin y) (hadd y)]

theorem measurableSet_pathCyl (x : List Bool) : MeasurableSet (pathCyl x) := by
  induction x using List.reverseRecOn with
  | nil => simp [pathCyl]
  | append_singleton y b ih =>
    have : pathCyl (y ++ [b]) = pathCyl y ∩ (fun u : List Bool → Bool => u y) ⁻¹' {b} := by
      ext u
      simp only [mem_pathCyl_append_singleton, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [this]
    exact ih.inter (measurable_pi_apply y (measurableSet_singleton b))

theorem measurable_path : Measurable path := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun u => path u i) ⁻¹' {true} =
      ⋃ x ∈ {x : List Bool | x.length = i},
        pathCyl x ∩ (fun u : List Bool → Bool => u x) ⁻¹' {true} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, exists_prop, pathCyl, cyl]
    constructor
    · intro h
      refine ⟨pathPrefix u i, ?_, ?_, h⟩
      · rw [← take_path, Tape.length_take]
      · rw [← take_path, Tape.length_take]
    · rintro ⟨x, rfl, hx, hu⟩
      rw [path, ← take_path, hx]
      exact hu
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ =>
    (measurableSet_pathCyl x).inter (measurable_pi_apply x (measurableSet_singleton true))

theorem measure_pathCyl (hfin : ∀ x, μ x ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    μ [] * treeMeasure μ (pathCyl x) = μ x := by
  obtain ⟨s, t, -, hbox, hprod⟩ := exists_box hfin hadd x
  have := Measure.infinitePi_pi (μ := fun z : List Bool => bitDist (μ (z ++ [false]) / μ z))
    (s := s) (t := t) fun _ _ => MeasurableSet.of_discrete
  rw [hbox, treeMeasure, this]
  exact hprod

variable (μ)

/-- The measure on infinite bit sequences with cylinder function `μ` (`seqMeasure_cyl`), for an
additive `μ` with `μ []` finite. -/
noncomputable def seqMeasure : Measure Tape := μ [] • (treeMeasure μ).map path

variable {μ}

/-- **Extension.** The cylinder function of `seqMeasure μ` is `μ`. -/
theorem seqMeasure_cyl (hnil : μ [] ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    seqMeasure μ (cyl x) = μ x := by
  have hfin : ∀ x, μ x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hnil (le_nil_of_superadditive (fun x => (hadd x).le) x)
  rw [seqMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_path (measurableSet_cyl x)]
  exact measure_pathCyl hfin hadd x

theorem isFiniteMeasure_seqMeasure (hnil : μ [] ≠ ⊤) : IsFiniteMeasure (seqMeasure μ) := by
  unfold seqMeasure
  exact Measure.smul_finite _ hnil

theorem isProbabilityMeasure_seqMeasure (hnil : μ [] = 1) :
    IsProbabilityMeasure (seqMeasure μ) := by
  unfold seqMeasure
  rw [hnil, one_smul]
  infer_instance

/-- A finite measure on sequences is the `seqMeasure` of its own cylinder function. -/
theorem seqMeasure_measure_cyl (P : Measure Tape) [IsFiniteMeasure P] :
    seqMeasure (fun x => P (cyl x)) = P :=
  have := isFiniteMeasure_seqMeasure (μ := fun x => P (cyl x)) (measure_ne_top P _)
  measure_ext_of_cyl fun x => seqMeasure_cyl (measure_ne_top P _) (measure_cyl_add P) x

/-! ### Domination passes from cylinders to all events -/

/-- If `c * Q (cyl x) ≤ P (cyl x)` for every finite string `x`, then `c • Q ≤ P`: the
difference of the two cylinder functions is additive, so it is itself the cylinder function of
a measure `R`, and `P = c • Q + R`. -/
theorem smul_le_of_cyl_le {P Q : Measure Tape} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ x, c * Q (cyl x) ≤ P (cyl x)) : c • Q ≤ P := by
  set ρ : List Bool → ℝ≥0∞ := fun x => P (cyl x) - c * Q (cyl x) with hρ
  have hcQ : ∀ x, c * Q (cyl x) ≠ ⊤ := fun x => ENNReal.mul_ne_top hc (measure_ne_top Q _)
  have hadd : ∀ x, ρ (x ++ [false]) + ρ (x ++ [true]) = ρ x := fun x => by
    simp only [hρ]
    rw [(ENNReal.cancel_of_ne (hcQ _)).tsub_add_tsub_comm (ENNReal.cancel_of_ne (hcQ _))
      (h _) (h _), measure_cyl_add, ← mul_add, measure_cyl_add]
  have hnil : ρ [] ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top P _) tsub_le_self
  have hfinR := isFiniteMeasure_seqMeasure hnil
  have hPQ : P = c • Q + seqMeasure ρ := by
    refine measure_ext_of_cyl fun x => ?_
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      seqMeasure_cyl hnil hadd,
      add_tsub_cancel_of_le (h x)]
  rw [hPQ]
  exact Measure.le_add_right le_rfl

end SOA.Solomonoff
