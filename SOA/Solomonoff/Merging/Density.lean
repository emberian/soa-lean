import SOA.Solomonoff.Muller.SeqMeasure
import SOA.Solomonoff.Muller.AlmostSure

set_option autoImplicit false

/-!
# Cylinder averages on sequence spaces and Lévy's upward theorem

The events about the first `n` symbols of an infinite sequence over a finite alphabet form a
filtration (`prefixFiltration` on `Tape = ℕ → Bool`, `prefixFiltrationSeq` on `ℕ → α`).
Conditional expectation given the first `n` symbols is the average over the cylinder of those
symbols (`condExp_prefixFiltration`, `condExp_prefixFiltrationSeq`), so Mathlib's martingale
convergence theorem (`MeasureTheory.Integrable.tendsto_ae_condExp`, Lévy's upward theorem) becomes
a statement with no conditional expectation in it: for an integrable `g`, the averages of `g` over
the cylinders shrinking to `z` converge to `g z` for almost every `z`
(`ae_tendsto_cylAverage`, `ae_tendsto_cylAverageSeq`).

For arbitrary finite nonempty alphabets `α`, this file also constructs the canonical Kolmogorov
sequence measure `seqMeasureENN` / `seqMeasureOf` on `ℕ → α` from any additive cylinder function
(`IsSeqMeasure`), via independent tree draws along the selected path.

## Main definitions

* `prefixFiltration`, `prefixFiltrationSeq`: the filtration of the first `n` bits / symbols.
* `cylAverage Q g x`, `cylAverageSeq Q g x`: the `Q`-average of `g` over the cylinder of `x`.
* `seqTake`, `cylSeq`, `seqWords`: prefixes, cylinders, and words of length `n` over `α`.
* `seqMeasureENN`, `seqMeasureOf`, `IsSeqMeasure.toMeasure`: sequence measures on `ℕ → α`.

## Main results

* `seqMeasureENN_cylSeq`, `seqMeasureOf_cylSeq`, `seqMeasureOf_real_cylSeq`: cylinder identities
  for `seqMeasureENN` and `seqMeasureOf`.
* `setIntegral_take_mem`, `setIntegral_comp_take`, `setIntegral_seqTake_mem`,
  `setIntegral_comp_seqTake`: integrals over prefix events are finite sums over words.
* `condExp_prefixFiltration`, `condExp_prefixFiltrationSeq`: conditional expectation given the
  first `n` symbols is the cylinder average almost everywhere.
* `ae_tendsto_cylAverage`, `ae_tendsto_cylAverageSeq`: cylinder averages converge almost
  everywhere.
* `ae_forall_measure_cyl_ne_zero`, `ae_forall_measure_cylSeq_ne_zero`: almost every sequence has
  only cylinders of positive measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Cylinders -/

theorem cyl_take (ω : Tape) (n : ℕ) : cyl (ω.take n) = {ω' | ω'.take n = ω.take n} := by
  rw [cyl, Tape.length_take]

theorem mem_cyl_take (ω : Tape) (n : ℕ) : ω ∈ cyl (ω.take n) := by
  rw [cyl_take]
  rfl

theorem cyl_eq_of_length {x : List Bool} {n : ℕ} (hx : x.length = n) :
    cyl x = {ω | ω.take n = x} := by
  rw [cyl, hx]

theorem cyl_append_subset (x y : List Bool) : cyl (x ++ y) ⊆ cyl x := by
  intro ω hω
  have h : ω.take (x ++ y).length = x ++ y := hω
  have := congrArg (List.take x.length) h
  rwa [Tape.take_take ω (by simp), List.take_left] at this

theorem disjoint_cyl_of_length_eq {x y : List Bool} (hl : x.length = y.length) (hxy : x ≠ y) :
    Disjoint (cyl x) (cyl y) :=
  Set.disjoint_left.2 fun ω hx hy => hxy <| by
    have hx' : ω.take x.length = x := hx
    have hy' : ω.take y.length = y := hy
    rw [← hx', ← hy', hl]

/-- Almost every sequence lies only in cylinders of positive measure. -/
theorem ae_forall_measure_cyl_ne_zero (P : Measure Tape) :
    ∀ᵐ ω ∂P, ∀ n, P (cyl (ω.take n)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ x ∈ {x : List Bool | P (cyl x) = 0}, cyl x) (fun ω hω => ?_)
    ((measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx => hx)
  simp only [Set.mem_ofPred_eq, not_not] at hω
  exact Set.mem_biUnion (x := ω.take n) hω (mem_cyl_take ω n)

/-! ### The filtration of the first `n` bits -/

/-- The filtration on infinite bit sequences whose `n`-th σ-algebra consists of the events about
the first `n` bits. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace Tape) where
  seq n := MeasurableSpace.comap (fun ω : Tape => ω.take n) ⊤
  mono' n m hnm s := by
    rintro ⟨S, -, rfl⟩
    refine ⟨{w | w.take n ∈ S}, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Tape.take_take ω hnm]
  le' n s := by
    rintro ⟨S, -, rfl⟩
    exact measurableSet_take_mem n S

theorem measurableSet_prefixFiltration_iff {n : ℕ} {s : Set Tape} :
    MeasurableSet[prefixFiltration n] s ↔ ∃ S : Set (List Bool), s = {ω | ω.take n ∈ S} :=
  ⟨fun ⟨S, _, h⟩ => ⟨S, h.symm⟩, fun ⟨S, h⟩ => ⟨S, trivial, h.symm⟩⟩

/-- A function of the first `n` bits is measurable for the `n`-th σ-algebra. -/
theorem stronglyMeasurable_prefixFiltration_comp_take (G : List Bool → ℝ) (n : ℕ) :
    StronglyMeasurable[prefixFiltration n] fun ω : Tape => G (ω.take n) :=
  Measurable.stronglyMeasurable
    (measurable_from_top.comp (comap_measurable (m := ⊤) fun ω : Tape => ω.take n))

/-- The first `n` bits of every sequence together generate the whole σ-algebra. -/
theorem iSup_prefixFiltration :
    ⨆ n, prefixFiltration n = (inferInstance : MeasurableSpace Tape) := by
  refine le_antisymm (iSup_le fun n => prefixFiltration.le n) ?_
  refine generateFrom_range_cyl.symm.le.trans (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨x, rfl⟩
  exact le_iSup (fun n => (prefixFiltration n : MeasurableSpace Tape)) x.length _
    (measurableSet_prefixFiltration_iff.2 ⟨{x}, rfl⟩)

/-! ### Integrals of functions of the first `n` bits -/

section Integral

variable (Q : Measure Tape)

/-- A function of the first `n` bits is integrable for a finite measure. -/
theorem integrable_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ) :
    Integrable (fun ω : Tape => G (ω.take n)) Q := by
  refine Integrable.of_bound (measurable_comp_take G n).aestronglyMeasurable
    (∑ x ∈ words Bool n, ‖G x‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun x => ‖G x‖) (fun _ _ => norm_nonneg _)
    (mem_words.2 (Tape.length_take ω n))

variable {Q}

open Classical in
/-- The integral over an event about the first `n` bits is a sum over the words of length `n`. -/
theorem setIntegral_take_mem {g : Tape → ℝ} (hg : Integrable g Q) (n : ℕ)
    (S : Set (List Bool)) :
    ∫ ω in {ω | ω.take n ∈ S}, g ω ∂Q =
      ∑ x ∈ words Bool n, if x ∈ S then ∫ ω in cyl x, g ω ∂Q else 0 := by
  have hset : {ω : Tape | ω.take n ∈ S} = ⋃ x ∈ (words Bool n).filter (· ∈ S), cyl x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, mem_words,
      exists_prop]
    constructor
    · intro h
      exact ⟨ω.take n, ⟨Tape.length_take ω n, h⟩, mem_cyl_take ω n⟩
    · rintro ⟨x, ⟨hx, hxS⟩, hω⟩
      rw [cyl_eq_of_length hx] at hω
      rwa [show ω.take n = x from hω]
  rw [hset, integral_biUnion_finset _ (fun x _ => measurableSet_cyl x) ?_
    (fun x _ => hg.integrableOn), Finset.sum_filter]
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.1 hx).1
  have hy' := (Finset.mem_filter.1 hy).1
  exact disjoint_cyl_of_length_eq
    ((mem_words.1 hx').trans (mem_words.1 hy').symm) hxy

/-- On the cylinder of a word of length `n`, a function of the first `n` bits is constant. -/
theorem setIntegral_cyl_comp_take (G : List Bool → ℝ) {x : List Bool} {n : ℕ}
    (hx : x.length = n) : ∫ ω in cyl x, G (ω.take n) ∂Q = G x * Q.real (cyl x) := by
  have : ∫ ω in cyl x, G (ω.take n) ∂Q = ∫ _ in cyl x, G x ∂Q :=
    setIntegral_congr_fun (measurableSet_cyl x) fun ω hω => by
      rw [cyl_eq_of_length hx] at hω
      rw [show ω.take n = x from hω]
  rw [this, setIntegral_const, smul_eq_mul, mul_comm]

open Classical in
/-- The integral of a function of the first `n` bits over an event about the first `n` bits. -/
theorem setIntegral_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ)
    (S : Set (List Bool)) :
    ∫ ω in {ω | ω.take n ∈ S}, G (ω.take n) ∂Q =
      ∑ x ∈ words Bool n, if x ∈ S then G x * Q.real (cyl x) else 0 := by
  rw [setIntegral_take_mem (integrable_comp_take Q G n)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [setIntegral_cyl_comp_take G (mem_words.1 hx)]

/-- The integral of a function of the first `n` bits is a sum over the words of length `n`. -/
theorem integral_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ) :
    ∫ ω, G (ω.take n) ∂Q = ∑ x ∈ words Bool n, G x * Q.real (cyl x) := by
  have h := setIntegral_comp_take (Q := Q) G n Set.univ
  simpa using h

end Integral

/-! ### Cylinder averages -/

/-- The `Q`-average of `g` over the cylinder of `x` (and `0` if the cylinder is `Q`-null). -/
noncomputable def cylAverage (Q : Measure Tape) (g : Tape → ℝ) (x : List Bool) : ℝ :=
  (∫ ω in cyl x, g ω ∂Q) / Q.real (cyl x)

theorem cylAverage_nonneg {Q : Measure Tape} {g : Tape → ℝ} (hg : ∀ ω, 0 ≤ g ω) (x : List Bool) :
    0 ≤ cylAverage Q g x :=
  div_nonneg (integral_nonneg hg) measureReal_nonneg

variable {Q : Measure Tape} [IsFiniteMeasure Q]

theorem cylAverage_mul_measureReal (g : Tape → ℝ) (x : List Bool) :
    cylAverage Q g x * Q.real (cyl x) = ∫ ω in cyl x, g ω ∂Q := by
  by_cases h : Q.real (cyl x) = 0
  · rw [h, mul_zero, setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 h)]
  · rw [cylAverage, div_mul_cancel₀ _ h]

/-- If `g ≤ h + a` on the cylinder of `x`, the averages satisfy the same inequality. -/
theorem cylAverage_le_add_const {g h : Tape → ℝ} (hg : Integrable g Q) (hh : Integrable h Q)
    {a : ℝ} (ha : 0 ≤ a) {x : List Bool} (hle : ∀ ω ∈ cyl x, g ω ≤ h ω + a) :
    cylAverage Q g x ≤ cylAverage Q h x + a := by
  have h1 : ∫ ω in cyl x, g ω ∂Q ≤ ∫ ω in cyl x, h ω ∂Q + a * Q.real (cyl x) := by
    have := setIntegral_mono_on hg.integrableOn
      ((show Integrable (fun ω => h ω + a) Q from hh.add (integrable_const a)).integrableOn
        (s := cyl x)) (measurableSet_cyl x) hle
    rwa [integral_add hh.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm] at this
  have hq : 0 ≤ Q.real (cyl x) := measureReal_nonneg
  calc cylAverage Q g x ≤ (∫ ω in cyl x, h ω ∂Q + a * Q.real (cyl x)) / Q.real (cyl x) :=
        div_le_div_of_nonneg_right h1 hq
    _ = cylAverage Q h x + a * (Q.real (cyl x) / Q.real (cyl x)) := by
        rw [cylAverage, add_div, mul_div_assoc]
    _ ≤ cylAverage Q h x + a := by
        have := mul_le_of_le_one_right ha (div_self_le_one (Q.real (cyl x)))
        linarith

/-- **Conditional expectation given the first `n` bits** is the average over the cylinder of
those bits. -/
theorem condExp_prefixFiltration {g : Tape → ℝ} (hg : Integrable g Q) (n : ℕ) :
    Q[g | prefixFiltration n] =ᵐ[Q] fun z => cylAverage Q g (z.take n) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (prefixFiltration.le n) hg
    (fun s _ _ => (integrable_comp_take Q _ n).integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_prefixFiltration_comp_take _ n).aestronglyMeasurable).symm
  obtain ⟨S, rfl⟩ := measurableSet_prefixFiltration_iff.1 hs
  classical
  rw [setIntegral_comp_take, setIntegral_take_mem hg]
  exact Finset.sum_congr rfl fun x _ => by rw [cylAverage_mul_measureReal]

/-- **Lévy's upward theorem on the Cantor space.** For an integrable `g`, the averages of `g`
over the cylinders shrinking to `z` converge to `g z`, for almost every `z`. -/
theorem ae_tendsto_cylAverage {g : Tape → ℝ} (hg : Integrable g Q) :
    ∀ᵐ z ∂Q, Tendsto (fun n => cylAverage Q g (z.take n)) atTop (𝓝 (g z)) := by
  obtain ⟨g', hg', hgg'⟩ := hg.aestronglyMeasurable
  have hint : Integrable g' Q := hg.congr hgg'
  have hmeas : StronglyMeasurable[⨆ n, prefixFiltration n] g' := by
    rw [iSup_prefixFiltration]
    exact hg'
  have hav : ∀ x, cylAverage Q g x = cylAverage Q g' x := fun x => by
    rw [cylAverage, cylAverage, setIntegral_congr_ae (measurableSet_cyl x)
      (hgg'.mono fun ω h _ => h)]
  filter_upwards [hint.tendsto_ae_condExp hmeas,
    ae_all_iff.2 fun n => condExp_prefixFiltration hint n, hgg'] with z hz hn hzz
  rw [hzz]
  refine hz.congr fun n => ?_
  rw [hn n, hav]

/-! ## Finite-alphabet sequence spaces `ℕ → α` -/

/-! ### Prefixes, words, and cylinders over an arbitrary alphabet -/

/-- The prefix of length `n` of an infinite sequence `ω : ℕ → α`. On `Tape = ℕ → Bool`, this is
definitionally `Tape.take ω n`. -/
def seqTake {α : Type*} (ω : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => ω i

@[simp] theorem seqTake_zero {α : Type*} (ω : ℕ → α) : seqTake ω 0 = [] := by
  simp [seqTake]

@[simp] theorem length_seqTake {α : Type*} (ω : ℕ → α) (n : ℕ) : (seqTake ω n).length = n := by
  simp [seqTake]

theorem seqTake_succ {α : Type*} (ω : ℕ → α) (n : ℕ) :
    seqTake ω (n + 1) = seqTake ω n ++ [ω n] := by
  rw [seqTake, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem seqTake_take {α : Type*} (ω : ℕ → α) {k n : ℕ} (h : k ≤ n) :
    (seqTake ω n).take k = seqTake ω k := by
  apply List.ext_getElem (by simp [h])
  intro i _ _
  simp [seqTake]

theorem seqTake_eq_iff {α : Type*} {ω : ℕ → α} {x : List α} :
    seqTake ω x.length = x ↔ ∀ (i : ℕ) (hi : i < x.length), ω i = x[i] := by
  rw [List.ext_getElem_iff]
  simp [seqTake]

theorem prefix_seqTake_iff {α : Type*} {ω : ℕ → α} {x : List α} {n : ℕ} (h : x.length ≤ n) :
    x <+: seqTake ω n ↔ seqTake ω x.length = x := by
  rw [List.prefix_iff_eq_take, seqTake_take ω h, eq_comm]

theorem seqTake_eq_seqTake_prefix {α : Type*} {ω : ℕ → α} {x y : List α}
    (hx : seqTake ω x.length = x) (hy : seqTake ω y.length = y) : x <+: y ∨ y <+: x := by
  rcases le_total x.length y.length with h | h
  · left; rw [← hy]; exact (prefix_seqTake_iff h).2 hx
  · right; rw [← hx]; exact (prefix_seqTake_iff h).2 hy

/-- Universe-polymorphic finite set of words of length `n` over a finite alphabet `α`. For
`α : Type`, this agrees with `words α n` (`seqWords_eq_words`). -/
def seqWords (α : Type*) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ((seqWords α n) ×ˢ (Finset.univ : Finset α)).image fun p => p.1 ++ [p.2]

@[simp] theorem seqWords_zero (α : Type*) [Fintype α] [DecidableEq α] :
    seqWords α 0 = {[]} := rfl

@[simp] theorem mem_seqWords {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} {x : List α} :
    x ∈ seqWords α n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [List.length_eq_zero_iff]
  | succ n ih =>
    simp only [seqWords, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists]
    constructor
    · rintro ⟨u, a, hu, rfl⟩
      simp [ih.1 hu]
    · intro hx
      have hne : x ≠ [] := by
        rintro rfl
        simp at hx
      refine ⟨x.dropLast, x.getLast hne, ih.2 (by simp [hx]), List.dropLast_concat_getLast hne⟩

theorem sum_seqWords_succ {α : Type*} [Fintype α] [DecidableEq α] (f : List α → ℝ) (n : ℕ) :
    ∑ w ∈ seqWords α (n + 1), f w = ∑ u ∈ seqWords α n, ∑ a : α, f (u ++ [a]) := by
  rw [seqWords, Finset.sum_image, Finset.sum_product]
  rintro ⟨u, a⟩ - ⟨u', a'⟩ - h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  exact Prod.ext h1 h2

theorem sum_seqWords_add {α : Type*} [Fintype α] [DecidableEq α] (f : List α → ℝ) (n k : ℕ) :
    ∑ w ∈ seqWords α (n + k), f w = ∑ x ∈ seqWords α n, ∑ z ∈ seqWords α k, f (x ++ z) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, sum_seqWords_succ, ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_seqWords_succ fun z => f (x ++ z)]
    simp only [List.append_assoc]

theorem seqWords_eq_words (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    seqWords α n = words α n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqWords, words, ih]

/-- The cylinder of `x`: the infinite sequences `ω : ℕ → α` beginning with `x`. On `Tape`, this is
definitionally `cyl x`. -/
def cylSeq {α : Type*} (x : List α) : Set (ℕ → α) :=
  {ω | List.ofFn (fun i : Fin x.length => ω i) = x}

theorem cylSeq_eq_seqTake {α : Type*} (x : List α) :
    cylSeq x = {ω | seqTake ω x.length = x} := rfl

@[simp] theorem cylSeq_nil {α : Type*} : cylSeq ([] : List α) = Set.univ :=
  Set.eq_univ_of_forall fun _ => by simp [cylSeq]

theorem cylSeq_seqTake {α : Type*} (ω : ℕ → α) (n : ℕ) :
    cylSeq (seqTake ω n) = {ω' | seqTake ω' n = seqTake ω n} := by
  rw [cylSeq_eq_seqTake, length_seqTake]

theorem mem_cylSeq_seqTake {α : Type*} (ω : ℕ → α) (n : ℕ) : ω ∈ cylSeq (seqTake ω n) := by
  rw [cylSeq_seqTake]
  rfl

theorem cylSeq_eq_of_length {α : Type*} {x : List α} {n : ℕ} (hx : x.length = n) :
    cylSeq x = {ω | seqTake ω n = x} := by
  rw [cylSeq_eq_seqTake, hx]

theorem cylSeq_append_subset {α : Type*} (x y : List α) : cylSeq (x ++ y) ⊆ cylSeq x := by
  intro ω hω
  have h : seqTake ω (x ++ y).length = x ++ y := hω
  have := congrArg (List.take x.length) h
  rwa [seqTake_take ω (by simp), List.take_left] at this

theorem disjoint_cylSeq_of_length_eq {α : Type*} {x y : List α} (hl : x.length = y.length)
    (hxy : x ≠ y) : Disjoint (cylSeq x) (cylSeq y) :=
  Set.disjoint_left.2 fun ω hx hy => hxy <| by
    have hx' : seqTake ω x.length = x := hx
    have hy' : seqTake ω y.length = y := hy
    rw [← hx', ← hy', hl]

theorem mem_cylSeq_append_singleton {α : Type*} {ω : ℕ → α} {x : List α} {a : α} :
    ω ∈ cylSeq (x ++ [a]) ↔ ω ∈ cylSeq x ∧ ω x.length = a := by
  simp only [cylSeq_eq_seqTake, Set.mem_ofPred_eq, List.length_append, List.length_singleton,
    seqTake_succ]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem isPiSystem_range_cylSeq {α : Type*} : IsPiSystem (Set.range (cylSeq (α := α))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨ω, hx, hy⟩
  rcases seqTake_eq_seqTake_prefix hx hy with h | h
  · refine ⟨y, Set.Subset.antisymm (fun ω' hω' => ⟨?_, hω'⟩) Set.inter_subset_right⟩
    exact (prefix_seqTake_iff h.length_le).1
      (by rw [show seqTake ω' y.length = y from hω']; exact h)
  · refine ⟨x, Set.Subset.antisymm (fun ω' hω' => ⟨hω', ?_⟩) Set.inter_subset_left⟩
    exact (prefix_seqTake_iff h.length_le).1
      (by rw [show seqTake ω' x.length = x from hω']; exact h)

section MeasurableSeq

variable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem measurableSet_cylSeq (x : List α) : MeasurableSet (cylSeq x) := by
  have : cylSeq x = ⋂ i : Fin x.length, (fun ω : ℕ → α => ω i) ⁻¹' {x[i]} := by
    ext ω
    simp [cylSeq_eq_seqTake, seqTake_eq_iff, Fin.forall_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem measurableSet_seqTake_eq (n : ℕ) (x : List α) :
    MeasurableSet {ω : ℕ → α | seqTake ω n = x} := by
  by_cases hx : x.length = n
  · rw [← cylSeq_eq_of_length hx]
    exact measurableSet_cylSeq x
  · have hemp : {ω : ℕ → α | seqTake ω n = x} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hx (by rw [← h, length_seqTake])
    rw [hemp]
    exact MeasurableSet.empty

theorem measurableSet_seqTake_mem [Fintype α] (n : ℕ) (S : Set (List α)) :
    MeasurableSet {ω : ℕ → α | seqTake ω n ∈ S} := by
  have : {ω : ℕ → α | seqTake ω n ∈ S} =
      ⋃ x ∈ {x : List α | x.length = n ∧ x ∈ S}, cylSeq x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨seqTake ω n, ⟨length_seqTake ω n, h⟩, mem_cylSeq_seqTake ω n⟩
    · rintro ⟨x, ⟨hx, hxS⟩, hω⟩
      rw [cylSeq_eq_of_length hx] at hω
      rwa [show seqTake ω n = x from hω]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => measurableSet_cylSeq x

theorem measurable_comp_seqTake [Fintype α] {β : Type*} [MeasurableSpace β]
    (G : List α → β) (n : ℕ) :
    Measurable fun ω : ℕ → α => G (seqTake ω n) := fun S _ =>
  measurableSet_seqTake_mem n (G ⁻¹' S)

theorem measure_cylSeq_sum [Fintype α] (P : Measure (ℕ → α)) (x : List α) :
    ∑ a : α, P (cylSeq (x ++ [a])) = P (cylSeq x) := by
  have hunion : cylSeq x = ⋃ a ∈ (Finset.univ : Finset α), cylSeq (x ++ [a]) := by
    ext ω
    simp [mem_cylSeq_append_singleton]
  rw [hunion, measure_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun ω ha hb =>
      hab ((mem_cylSeq_append_singleton.1 ha).2.symm.trans (mem_cylSeq_append_singleton.1 hb).2)
  · intro a _
    exact measurableSet_cylSeq _

theorem generateFrom_range_cylSeq [Fintype α] :
    MeasurableSpace.generateFrom (Set.range (cylSeq (α := α))) =
      (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_cylSeq x
  · refine iSup_le fun i => ?_
    rintro _ ⟨S, -, rfl⟩
    have : (fun ω : ℕ → α => ω i) ⁻¹' S =
        ⋃ x ∈ {x : List α | ∃ h : i < x.length, x[i] ∈ S}, cylSeq x := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        exact ⟨seqTake ω (i + 1), ⟨by simp, by simp only [seqTake, List.getElem_ofFn]; exact h⟩,
          mem_cylSeq_seqTake ω (i + 1)⟩
      · rintro ⟨x, ⟨hi, hx⟩, hω⟩
        rwa [← (seqTake_eq_iff.1 hω) i hi] at hx
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun x _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩

/-- Finite measures on `ℕ → α` that agree on all cylinders are equal. -/
theorem measure_ext_of_cylSeq [Fintype α] {P Q : Measure (ℕ → α)} [IsFiniteMeasure P]
    (h : ∀ x, P (cylSeq x) = Q (cylSeq x)) : P = Q :=
  ext_of_generate_finite (Set.range (cylSeq (α := α))) generateFrom_range_cylSeq.symm
    isPiSystem_range_cylSeq (by rintro _ ⟨x, rfl⟩; exact h x) (by simpa using h [])

omit [DiscreteMeasurableSpace α] in
/-- Almost every sequence in `ℕ → α` lies only in cylinders of positive measure. -/
theorem ae_forall_measure_cylSeq_ne_zero [Fintype α] (P : Measure (ℕ → α)) :
    ∀ᵐ ω ∂P, ∀ n, P (cylSeq (seqTake ω n)) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ x ∈ {x : List α | P (cylSeq x) = 0}, cylSeq x) (fun ω hω => ?_)
    ((measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx => hx)
  simp only [Set.mem_ofPred_eq, not_not] at hω
  exact Set.mem_biUnion (x := seqTake ω n) hω (mem_cylSeq_seqTake ω n)

end MeasurableSeq

/-! ### Kolmogorov extension on `ℕ → α` (`seqMeasureENN`, `seqMeasureOf`) -/

section SeqMeasureAlpha

private theorem le_nil_of_superadditive_seq {α : Type*} [Fintype α] {μ : List α → ℝ≥0∞}
    (hsup : ∀ z, ∑ a : α, μ (z ++ [a]) ≤ μ z) (x : List α) : μ x ≤ μ [] := by
  induction x using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton y b ih =>
    exact (Finset.single_le_sum (f := fun a => μ (y ++ [a])) (fun _ _ => zero_le)
      (Finset.mem_univ b)).trans ((hsup y).trans ih)

open Classical in
/-- One-step conditional distribution on `α` after history `z` (falling back to a Dirac mass when
`μ` is zero, infinite, or non-additive at `z`, so `stepDist μ z` is unconditionally a probability
measure). -/
noncomputable def stepDist {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (μ : List α → ℝ≥0∞) (z : List α) : Measure α :=
  if μ z = 0 ∨ μ z = ⊤ ∨ ∑ a : α, μ (z ++ [a]) ≠ μ z then
    Measure.dirac (Classical.arbitrary α)
  else
    ∑ a : α, (μ (z ++ [a]) / μ z) • Measure.dirac a

instance {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (μ : List α → ℝ≥0∞) (z : List α) : IsProbabilityMeasure (stepDist μ z) := by
  classical
  unfold stepDist
  split_ifs with h
  · infer_instance
  · push Not at h
    obtain ⟨hz0, hztop, hsum⟩ := h
    constructor
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hz0 hztop]

theorem stepDist_singleton_mul {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : List α → ℝ≥0∞} {y : List α} (hy : μ y ≠ ⊤)
    (hadd : ∑ a : α, μ (y ++ [a]) = μ y) (b : α) :
    stepDist μ y {b} * μ y = μ (y ++ [b]) := by
  classical
  rcases eq_or_ne (μ y) 0 with h0 | h0
  · rw [h0, mul_zero]
    rw [h0] at hadd
    exact ((Finset.sum_eq_zero_iff.1 hadd) b (Finset.mem_univ b)).symm
  · have hcond : ¬ (μ y = 0 ∨ μ y = ⊤ ∨ ∑ a : α, μ (y ++ [a]) ≠ μ y) := by
      simp [h0, hy, hadd]
    rw [stepDist, ite_eq_right hcond, FunLike.coe_sum, Finset.sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton b),
      smul_eq_mul]
    have hsingle : (∑ a : α, μ (y ++ [a]) / μ y * ({b} : Set α).indicator 1 a) =
        μ (y ++ [b]) / μ y := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [Set.indicator, hab]
      · simp
    rw [hsingle, ENNReal.div_mul_cancel h0 hy]

/-- Independent draws on the tree of histories `List α → α`. -/
noncomputable def seqTreeMeasure {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (μ : List α → ℝ≥0∞) : Measure (List α → α) :=
  Measure.infinitePi (stepDist μ)

instance {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] (μ : List α → ℝ≥0∞) :
    IsProbabilityMeasure (seqTreeMeasure μ) := by
  unfold seqTreeMeasure
  infer_instance

/-- First `n` symbols of the path selected by `u : List α → α`. -/
def seqPathPrefix {α : Type*} (u : List α → α) : ℕ → List α
  | 0 => []
  | n + 1 => seqPathPrefix u n ++ [u (seqPathPrefix u n)]

/-- Infinite path selected by `u : List α → α`. -/
def seqPath {α : Type*} (u : List α → α) : ℕ → α :=
  fun n => u (seqPathPrefix u n)

theorem seqTake_seqPath {α : Type*} (u : List α → α) (n : ℕ) :
    seqTake (seqPath u) n = seqPathPrefix u n := by
  induction n with
  | zero => simp [seqPathPrefix]
  | succ n ih => rw [seqTake_succ, ih, seqPathPrefix, seqPath]

/-- Event that `seqPath u` begins with `x`. -/
def seqPathCyl {α : Type*} (x : List α) : Set (List α → α) :=
  seqPath ⁻¹' cylSeq x

theorem mem_seqPathCyl_append_singleton {α : Type*} {u : List α → α} {x : List α} {b : α} :
    u ∈ seqPathCyl (x ++ [b]) ↔ u ∈ seqPathCyl x ∧ u x = b := by
  simp only [seqPathCyl, Set.mem_preimage, mem_cylSeq_append_singleton]
  refine and_congr_right fun h => ?_
  have hx : seqPathPrefix u x.length = x := (seqTake_seqPath u _).symm.trans h
  rw [seqPath, hx]

theorem measurableSet_seqPathCyl {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (x : List α) : MeasurableSet (seqPathCyl x) := by
  induction x using List.reverseRecOn with
  | nil => simp [seqPathCyl]
  | append_singleton y b ih =>
    have : seqPathCyl (y ++ [b]) = seqPathCyl y ∩ (fun u : List α → α => u y) ⁻¹' {b} := by
      ext u
      simp only [mem_seqPathCyl_append_singleton, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [this]
    exact ih.inter (measurable_pi_apply y (measurableSet_singleton b))

theorem measurable_seqPath {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] : Measurable (seqPath : (List α → α) → ℕ → α) := by
  refine measurable_pi_iff.2 fun i => measurable_to_countable' fun b => ?_
  have : (fun u : List α → α => seqPath u i) ⁻¹' {b} =
      ⋃ x ∈ {x : List α | x.length = i},
        seqPathCyl x ∩ (fun u : List α → α => u x) ⁻¹' {b} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, exists_prop, seqPathCyl, cylSeq_eq_seqTake]
    constructor
    · intro h
      refine ⟨seqPathPrefix u i, ?_, ?_, h⟩
      · rw [← seqTake_seqPath, length_seqTake]
      · rw [← seqTake_seqPath, length_seqTake]
    · rintro ⟨x, rfl, hx, hu⟩
      rw [seqPath, ← seqTake_seqPath, hx]
      exact hu
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ =>
    (measurableSet_seqPathCyl x).inter (measurable_pi_apply x (measurableSet_singleton b))

open Classical in
private theorem exists_box_seq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : List α → ℝ≥0∞} (hfin : ∀ x, μ x ≠ ⊤)
    (hadd : ∀ x, ∑ a : α, μ (x ++ [a]) = μ x) (x : List α) :
    ∃ (s : Finset (List α)) (t : List α → Set α),
      (∀ z ∈ s, z.length < x.length) ∧ seqPathCyl x = (s : Set (List α)).pi t ∧
        μ [] * ∏ z ∈ s, stepDist μ z (t z) = μ x := by
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨∅, fun _ => Set.univ, by simp, by simp [seqPathCyl], by simp⟩
  | append_singleton y b ih =>
    obtain ⟨s, t, hs, hbox, hprod⟩ := ih
    have hy : y ∉ s := fun h => lt_irrefl _ (hs y h)
    refine ⟨insert y s, Function.update t y {b}, fun z hz => ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Nat.lt_succ_self _
      · exact (hs z hz).trans (Nat.lt_succ_self _)
    · have hcongr : (s : Set (List α)).pi (Function.update t y {b}) = (s : Set _).pi t :=
        Set.pi_congr rfl fun z hz => Function.update_of_ne (fun h : z = y => hy (h ▸ hz)) _ _
      ext u
      rw [mem_seqPathCyl_append_singleton, Finset.coe_insert, Set.insert_pi, hcongr, hbox]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Function.eval, Function.update_self,
        Set.mem_singleton_iff, and_comm]
    · have hcongr : ∏ z ∈ s, stepDist μ z (Function.update t y {b} z) =
          ∏ z ∈ s, stepDist μ z (t z) :=
        Finset.prod_congr rfl fun z hz => by
          rw [Function.update_of_ne (fun h : z = y => hy (h ▸ hz))]
      rw [Finset.prod_insert hy, Function.update_self, hcongr, mul_left_comm, hprod,
        stepDist_singleton_mul (hfin y) (hadd y)]

/-- Canonical measure on `ℕ → α` associated to an `ℝ≥0∞`-valued cylinder function `μ`. -/
noncomputable def seqMeasureENN {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : List α → ℝ≥0∞) : Measure (ℕ → α) :=
  μ [] • (seqTreeMeasure μ).map seqPath

theorem seqMeasureENN_cylSeq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : List α → ℝ≥0∞} (hnil : μ [] ≠ ⊤)
    (hadd : ∀ x, ∑ a : α, μ (x ++ [a]) = μ x) (x : List α) :
    seqMeasureENN μ (cylSeq x) = μ x := by
  have hfin : ∀ y, μ y ≠ ⊤ := fun y =>
    ne_top_of_le_ne_top hnil (le_nil_of_superadditive_seq (fun z => (hadd z).le) y)
  rw [seqMeasureENN, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_seqPath (measurableSet_cylSeq x)]
  obtain ⟨s, t, -, hbox, hprod⟩ := exists_box_seq hfin hadd x
  rw [seqPathCyl] at hbox
  have hpi := Measure.infinitePi_pi (μ := stepDist μ) (s := s) (t := t)
    fun _ _ => MeasurableSet.of_discrete
  rw [seqTreeMeasure, hbox, hpi]
  exact hprod

theorem isFiniteMeasure_seqMeasureENN {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : List α → ℝ≥0∞} (hnil : μ [] ≠ ⊤) :
    IsFiniteMeasure (seqMeasureENN μ) := by
  unfold seqMeasureENN
  have : Fact (μ [] < ⊤) := ⟨hnil.lt_top⟩
  exact Measure.smul_finite _ hnil

theorem isProbabilityMeasure_seqMeasureENN {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : List α → ℝ≥0∞} (hnil : μ [] = 1) :
    IsProbabilityMeasure (seqMeasureENN μ) := by
  unfold seqMeasureENN
  rw [hnil, one_smul]
  exact ⟨by rw [Measure.map_apply measurable_seqPath MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

theorem seqMeasureENN_measure_cylSeq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (P : Measure (ℕ → α)) [IsFiniteMeasure P] :
    seqMeasureENN (fun x => P (cylSeq x)) = P :=
  have := isFiniteMeasure_seqMeasureENN (μ := fun x => P (cylSeq x)) (measure_ne_top P _)
  measure_ext_of_cylSeq fun x =>
    seqMeasureENN_cylSeq (measure_ne_top P _) (measure_cylSeq_sum P) x

/-- If `c * Q (cylSeq x) ≤ P (cylSeq x)` on every cylinder `x`, then `c • Q ≤ P` as measures on
`ℕ → α`. -/
theorem smul_le_of_cylSeq_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {P Q : Measure (ℕ → α)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ x, c * Q (cylSeq x) ≤ P (cylSeq x)) :
    c • Q ≤ P := by
  set ρ : List α → ℝ≥0∞ := fun x => P (cylSeq x) - c * Q (cylSeq x) with hρ
  have hcQ : ∀ x, c * Q (cylSeq x) ≠ ⊤ := fun x => ENNReal.mul_ne_top hc (measure_ne_top Q _)
  have hadd : ∀ x, ∑ a : α, ρ (x ++ [a]) = ρ x := fun x => by
    have hsum : (∑ a : α, ρ (x ++ [a])) + c * Q (cylSeq x) = P (cylSeq x) := by
      rw [← measure_cylSeq_sum Q x, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [hρ]
      rw [Finset.sum_congr rfl fun a _ => tsub_add_cancel_of_le (h (x ++ [a])),
        measure_cylSeq_sum P x]
    exact ENNReal.eq_sub_of_add_eq (hcQ x) hsum
  have hnil : ρ [] ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top P _) tsub_le_self
  have := isFiniteMeasure_seqMeasureENN hnil
  have hPQ : P = c • Q + seqMeasureENN ρ := by
    refine measure_ext_of_cylSeq fun x => ?_
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      seqMeasureENN_cylSeq hnil hadd, add_tsub_cancel_of_le (h x)]
  rw [hPQ]
  exact Measure.le_add_right le_rfl

/-- Canonical sequence measure on `ℕ → α` associated to a real-valued cylinder function
`ξ : List α → ℝ`. For any `IsSeqMeasure ξ`, `seqMeasureOf ξ` is a probability measure satisfying
`(seqMeasureOf ξ).real {ω | List.ofFn (fun i : Fin x.length => ω i) = x} = ξ x` and
`seqMeasureOf ξ {ω | List.ofFn (fun i : Fin x.length => ω i) = x} = ENNReal.ofReal (ξ x)`. -/
noncomputable def seqMeasureOf {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ : List α → ℝ) : Measure (ℕ → α) :=
  seqMeasureENN (fun x => ENNReal.ofReal (ξ x))

instance {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ξ : List α → ℝ) : IsFiniteMeasure (seqMeasureOf ξ) :=
  isFiniteMeasure_seqMeasureENN ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_seqMeasureOf {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hnil : ξ [] = 1) : IsProbabilityMeasure (seqMeasureOf ξ) :=
  isProbabilityMeasure_seqMeasureENN (by simp [hnil])

theorem seqMeasureOf_cylSeq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (h0 : ∀ x, 0 ≤ ξ x) (hadd : ∀ x, ∑ a : α, ξ (x ++ [a]) = ξ x)
    (x : List α) :
    seqMeasureOf ξ (cylSeq x) = ENNReal.ofReal (ξ x) :=
  seqMeasureENN_cylSeq ENNReal.ofReal_ne_top (fun y => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h0 (y ++ [a]), hadd y]) x

theorem seqMeasureOf_real_cylSeq {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (h0 : ∀ x, 0 ≤ ξ x) (hadd : ∀ x, ∑ a : α, ξ (x ++ [a]) = ξ x)
    (x : List α) :
    (seqMeasureOf ξ).real (cylSeq x) = ξ x := by
  rw [measureReal_def, seqMeasureOf_cylSeq h0 hadd x, ENNReal.toReal_ofReal (h0 x)]

theorem seqMeasureOf_ofFn {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (h0 : ∀ x, 0 ≤ ξ x) (hadd : ∀ x, ∑ a : α, ξ (x ++ [a]) = ξ x)
    (x : List α) :
    seqMeasureOf ξ {ω : ℕ → α | List.ofFn (fun i : Fin x.length => ω i) = x} =
      ENNReal.ofReal (ξ x) :=
  seqMeasureOf_cylSeq h0 hadd x

theorem seqMeasureOf_real_ofFn {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (h0 : ∀ x, 0 ≤ ξ x) (hadd : ∀ x, ∑ a : α, ξ (x ++ [a]) = ξ x)
    (x : List α) :
    (seqMeasureOf ξ).real {ω : ℕ → α | List.ofFn (fun i : Fin x.length => ω i) = x} = ξ x :=
  seqMeasureOf_real_cylSeq h0 hadd x

/-- Dot-notation alias turning `IsSeqMeasure ξ` into its canonical probability measure on
`ℕ → α`. -/
noncomputable abbrev IsSeqMeasure.toMeasure {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (_ : IsSeqMeasure ξ) : Measure (ℕ → α) :=
  seqMeasureOf ξ

theorem IsSeqMeasure.isProbabilityMeasure_seqMeasureOf {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hξ : IsSeqMeasure ξ) : IsProbabilityMeasure (seqMeasureOf ξ) :=
  SOA.Solomonoff.isProbabilityMeasure_seqMeasureOf hξ.nil

theorem IsSeqMeasure.seqMeasureOf_cylSeq {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hξ : IsSeqMeasure ξ) (x : List α) :
    seqMeasureOf ξ (cylSeq x) = ENNReal.ofReal (ξ x) :=
  SOA.Solomonoff.seqMeasureOf_cylSeq hξ.nonneg hξ.additive x

theorem IsSeqMeasure.seqMeasureOf_real_cylSeq {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hξ : IsSeqMeasure ξ) (x : List α) :
    (seqMeasureOf ξ).real (cylSeq x) = ξ x :=
  SOA.Solomonoff.seqMeasureOf_real_cylSeq hξ.nonneg hξ.additive x

theorem IsSeqMeasure.seqMeasureOf_ofFn {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hξ : IsSeqMeasure ξ) (x : List α) :
    seqMeasureOf ξ {ω : ℕ → α | List.ofFn (fun i : Fin x.length => ω i) = x} =
      ENNReal.ofReal (ξ x) :=
  hξ.seqMeasureOf_cylSeq x

theorem IsSeqMeasure.seqMeasureOf_real_ofFn {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {ξ : List α → ℝ} (hξ : IsSeqMeasure ξ) (x : List α) :
    (seqMeasureOf ξ).real {ω : ℕ → α | List.ofFn (fun i : Fin x.length => ω i) = x} = ξ x :=
  hξ.seqMeasureOf_real_cylSeq x

end SeqMeasureAlpha

/-! ### Prefix filtration, cylinder averages, and Lévy's upward theorem on `ℕ → α` -/

section LevyAlpha

variable {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- The filtration on `ℕ → α` whose `n`-th σ-algebra consists of events determined by the first
`n` symbols `seqTake ω n`. -/
def prefixFiltrationSeq (α : Type*) [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (fun ω : ℕ → α => seqTake ω n) ⊤
  mono' n m hnm s := by
    rintro ⟨S, -, rfl⟩
    refine ⟨{w | w.take n ∈ S}, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, seqTake_take ω hnm]
  le' n s := by
    rintro ⟨S, -, rfl⟩
    exact measurableSet_seqTake_mem n S

theorem measurableSet_prefixFiltrationSeq_iff {n : ℕ} {s : Set (ℕ → α)} :
    MeasurableSet[prefixFiltrationSeq α n] s ↔ ∃ S : Set (List α), s = {ω | seqTake ω n ∈ S} :=
  ⟨fun ⟨S, _, h⟩ => ⟨S, h.symm⟩, fun ⟨S, h⟩ => ⟨S, trivial, h.symm⟩⟩

theorem stronglyMeasurable_prefixFiltrationSeq_comp_seqTake (G : List α → ℝ) (n : ℕ) :
    StronglyMeasurable[prefixFiltrationSeq α n] fun ω : ℕ → α => G (seqTake ω n) :=
  Measurable.stronglyMeasurable
    ((@measurable_from_top (List α) ℝ _).comp
      (comap_measurable (m := ⊤) fun ω : ℕ → α => seqTake ω n))

theorem iSup_prefixFiltrationSeq :
    ⨆ n, prefixFiltrationSeq α n = (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (iSup_le fun n => (prefixFiltrationSeq α).le n) ?_
  refine generateFrom_range_cylSeq.symm.le.trans (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨x, rfl⟩
  exact le_iSup (fun n => (prefixFiltrationSeq α n : MeasurableSpace (ℕ → α))) x.length _
    (measurableSet_prefixFiltrationSeq_iff.2 ⟨{x}, rfl⟩)

theorem integrable_comp_seqTake [DecidableEq α] (Q : Measure (ℕ → α)) [IsFiniteMeasure Q]
    (G : List α → ℝ) (n : ℕ) :
    Integrable (fun ω : ℕ → α => G (seqTake ω n)) Q := by
  refine Integrable.of_bound (measurable_comp_seqTake G n).aestronglyMeasurable
    (∑ x ∈ seqWords α n, ‖G x‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun x => ‖G x‖) (fun _ _ => norm_nonneg _)
    (mem_seqWords.2 (length_seqTake ω n))

open Classical in
theorem setIntegral_seqTake_mem [DecidableEq α] {Q : Measure (ℕ → α)} {g : (ℕ → α) → ℝ}
    (hg : Integrable g Q) (n : ℕ) (S : Set (List α)) :
    ∫ ω in {ω | seqTake ω n ∈ S}, g ω ∂Q =
      ∑ x ∈ seqWords α n, if x ∈ S then ∫ ω in cylSeq x, g ω ∂Q else 0 := by
  have hset : {ω : ℕ → α | seqTake ω n ∈ S} = ⋃ x ∈ (seqWords α n).filter (· ∈ S), cylSeq x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, mem_seqWords, exists_prop]
    constructor
    · intro h
      exact ⟨seqTake ω n, ⟨length_seqTake ω n, h⟩, mem_cylSeq_seqTake ω n⟩
    · rintro ⟨x, ⟨hx, hxS⟩, hω⟩
      rw [cylSeq_eq_of_length hx] at hω
      rwa [show seqTake ω n = x from hω]
  rw [hset, integral_biUnion_finset _ (fun x _ => measurableSet_cylSeq x) ?_
    (fun x _ => hg.integrableOn), Finset.sum_filter]
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.1 hx).1
  have hy' := (Finset.mem_filter.1 hy).1
  exact disjoint_cylSeq_of_length_eq ((mem_seqWords.1 hx').trans (mem_seqWords.1 hy').symm) hxy

omit [Fintype α] in
theorem setIntegral_cylSeq_comp_seqTake {Q : Measure (ℕ → α)} (G : List α → ℝ) {x : List α}
    {n : ℕ} (hx : x.length = n) :
    ∫ ω in cylSeq x, G (seqTake ω n) ∂Q = G x * Q.real (cylSeq x) := by
  have : ∫ ω in cylSeq x, G (seqTake ω n) ∂Q = ∫ _ in cylSeq x, G x ∂Q :=
    setIntegral_congr_fun (measurableSet_cylSeq x) fun ω hω => by
      rw [cylSeq_eq_of_length hx] at hω
      rw [show seqTake ω n = x from hω]
  rw [this, setIntegral_const, smul_eq_mul, mul_comm]

open Classical in
theorem setIntegral_comp_seqTake [DecidableEq α] {Q : Measure (ℕ → α)} [IsFiniteMeasure Q]
    (G : List α → ℝ) (n : ℕ) (S : Set (List α)) :
    ∫ ω in {ω | seqTake ω n ∈ S}, G (seqTake ω n) ∂Q =
      ∑ x ∈ seqWords α n, if x ∈ S then G x * Q.real (cylSeq x) else 0 := by
  rw [setIntegral_seqTake_mem (integrable_comp_seqTake Q G n)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [setIntegral_cylSeq_comp_seqTake G (mem_seqWords.1 hx)]

theorem integral_comp_seqTake [DecidableEq α] {Q : Measure (ℕ → α)} [IsFiniteMeasure Q]
    (G : List α → ℝ) (n : ℕ) :
    ∫ ω, G (seqTake ω n) ∂Q = ∑ x ∈ seqWords α n, G x * Q.real (cylSeq x) := by
  have h := setIntegral_comp_seqTake (Q := Q) G n Set.univ
  simpa using h

/-- The `Q`-average of `g` over the cylinder `cylSeq x` (and `0` if `cylSeq x` is `Q`-null). -/
noncomputable def cylAverageSeq {α : Type*} [MeasurableSpace α]
    (Q : Measure (ℕ → α)) (g : (ℕ → α) → ℝ) (x : List α) : ℝ :=
  (∫ ω in cylSeq x, g ω ∂Q) / Q.real (cylSeq x)

theorem cylAverageSeq_nonneg {α : Type*} [MeasurableSpace α] {Q : Measure (ℕ → α)}
    {g : (ℕ → α) → ℝ} (hg : ∀ ω, 0 ≤ g ω) (x : List α) :
    0 ≤ cylAverageSeq Q g x :=
  div_nonneg (integral_nonneg hg) measureReal_nonneg

theorem cylAverageSeq_mul_measureReal {α : Type*} [MeasurableSpace α] {Q : Measure (ℕ → α)}
    [IsFiniteMeasure Q] (g : (ℕ → α) → ℝ) (x : List α) :
    cylAverageSeq Q g x * Q.real (cylSeq x) = ∫ ω in cylSeq x, g ω ∂Q := by
  by_cases h : Q.real (cylSeq x) = 0
  · rw [h, mul_zero, setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 h)]
  · rw [cylAverageSeq, div_mul_cancel₀ _ h]

omit [Fintype α] in
theorem cylAverageSeq_le_add_const {Q : Measure (ℕ → α)} [IsFiniteMeasure Q]
    {g h : (ℕ → α) → ℝ} (hg : Integrable g Q) (hh : Integrable h Q)
    {a : ℝ} (ha : 0 ≤ a) {x : List α} (hle : ∀ ω ∈ cylSeq x, g ω ≤ h ω + a) :
    cylAverageSeq Q g x ≤ cylAverageSeq Q h x + a := by
  have h1 : ∫ ω in cylSeq x, g ω ∂Q ≤ ∫ ω in cylSeq x, h ω ∂Q + a * Q.real (cylSeq x) := by
    have := setIntegral_mono_on hg.integrableOn
      ((show Integrable (fun ω => h ω + a) Q from hh.add (integrable_const a)).integrableOn
        (s := cylSeq x)) (measurableSet_cylSeq x) hle
    rwa [integral_add hh.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm] at this
  have hq : 0 ≤ Q.real (cylSeq x) := measureReal_nonneg
  calc cylAverageSeq Q g x
      ≤ (∫ ω in cylSeq x, h ω ∂Q + a * Q.real (cylSeq x)) / Q.real (cylSeq x) :=
        div_le_div_of_nonneg_right h1 hq
    _ = cylAverageSeq Q h x + a * (Q.real (cylSeq x) / Q.real (cylSeq x)) := by
        rw [cylAverageSeq, add_div, mul_div_assoc]
    _ ≤ cylAverageSeq Q h x + a := by
        have := mul_le_of_le_one_right ha (div_self_le_one (Q.real (cylSeq x)))
        linarith

/-- **Conditional expectation given the first `n` symbols** is the cylinder average almost
everywhere. -/
theorem condExp_prefixFiltrationSeq [DecidableEq α] {Q : Measure (ℕ → α)} [IsFiniteMeasure Q]
    {g : (ℕ → α) → ℝ} (hg : Integrable g Q) (n : ℕ) :
    Q[g | prefixFiltrationSeq α n] =ᵐ[Q] fun z => cylAverageSeq Q g (seqTake z n) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltrationSeq α).le n) hg
    (fun s _ _ => (integrable_comp_seqTake Q _ n).integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_prefixFiltrationSeq_comp_seqTake _ n).aestronglyMeasurable).symm
  obtain ⟨S, rfl⟩ := measurableSet_prefixFiltrationSeq_iff.1 hs
  classical
  rw [setIntegral_comp_seqTake, setIntegral_seqTake_mem hg]
  exact Finset.sum_congr rfl fun x _ => by rw [cylAverageSeq_mul_measureReal]

/-- **Lévy's upward theorem on `ℕ → α`.** For an integrable `g : (ℕ → α) → ℝ`, the averages of `g`
over the cylinders shrinking to `z` converge to `g z` for `Q`-almost every `z`. -/
theorem ae_tendsto_cylAverageSeq [DecidableEq α] {Q : Measure (ℕ → α)} [IsFiniteMeasure Q]
    {g : (ℕ → α) → ℝ} (hg : Integrable g Q) :
    ∀ᵐ z ∂Q, Tendsto (fun n => cylAverageSeq Q g (seqTake z n)) atTop (𝓝 (g z)) := by
  obtain ⟨g', hg', hgg'⟩ := hg.aestronglyMeasurable
  have hint : Integrable g' Q := hg.congr hgg'
  have hmeas : StronglyMeasurable[⨆ n, prefixFiltrationSeq α n] g' := by
    rw [iSup_prefixFiltrationSeq]
    exact hg'
  have hav : ∀ x, cylAverageSeq Q g x = cylAverageSeq Q g' x := fun x => by
    rw [cylAverageSeq, cylAverageSeq, setIntegral_congr_ae (measurableSet_cylSeq x)
      (hgg'.mono fun ω h _ => h)]
  filter_upwards [hint.tendsto_ae_condExp hmeas,
    ae_all_iff.2 fun n => condExp_prefixFiltrationSeq hint n, hgg'] with z hz hn hzz
  rw [hzz]
  refine hz.congr fun n => ?_
  rw [hn n, hav]

end LevyAlpha

end SOA.Solomonoff
