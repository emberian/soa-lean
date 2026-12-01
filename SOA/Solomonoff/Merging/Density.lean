import SOA.Solomonoff.Muller.SeqMeasure
import SOA.Solomonoff.Muller.AlmostSure

/-!
# Cylinder averages on the Cantor space and Lévy's upward theorem

The events about the first `n` bits of an infinite bit sequence form a filtration,
`prefixFiltration`. Conditional expectation given the first `n` bits is the average over the
cylinder of those bits (`condExp_prefixFiltration`), so Mathlib's martingale convergence theorem
(`MeasureTheory.Integrable.tendsto_ae_condExp`, Lévy's upward theorem) becomes a statement with
no conditional expectation in it: for an integrable `g`, the averages of `g` over the cylinders
shrinking to `z` converge to `g z` for almost every `z` (`ae_tendsto_cylAverage`). This is the
Lebesgue differentiation theorem for the Cantor space, for an arbitrary finite measure.

## Main definitions

* `prefixFiltration`: the filtration of the first `n` bits.
* `cylAverage Q g x`: the `Q`-average of `g` over the cylinder of `x`.

## Main results

* `setIntegral_take_mem`, `setIntegral_comp_take`: integrals over events about the first `n`
  bits are finite sums over words.
* `condExp_prefixFiltration`: `Q[g | first n bits] = cylAverage Q g (z.take n)` almost everywhere.
* `ae_tendsto_cylAverage`: cylinder averages converge almost everywhere.
* `ae_forall_measure_cyl_ne_zero`: almost every sequence has only cylinders of positive measure.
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
    (∑ x ∈ wordsOfLength n, ‖G x‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun x => ‖G x‖) (fun _ _ => norm_nonneg _)
    (mem_wordsOfLength.2 (Tape.length_take ω n))

variable {Q}

open Classical in
/-- The integral over an event about the first `n` bits is a sum over the words of length `n`. -/
theorem setIntegral_take_mem {g : Tape → ℝ} (hg : Integrable g Q) (n : ℕ)
    (S : Set (List Bool)) :
    ∫ ω in {ω | ω.take n ∈ S}, g ω ∂Q =
      ∑ x ∈ wordsOfLength n, if x ∈ S then ∫ ω in cyl x, g ω ∂Q else 0 := by
  have hset : {ω : Tape | ω.take n ∈ S} = ⋃ x ∈ (wordsOfLength n).filter (· ∈ S), cyl x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, mem_wordsOfLength,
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
    ((mem_wordsOfLength.1 hx').trans (mem_wordsOfLength.1 hy').symm) hxy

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
      ∑ x ∈ wordsOfLength n, if x ∈ S then G x * Q.real (cyl x) else 0 := by
  rw [setIntegral_take_mem (integrable_comp_take Q G n)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [setIntegral_cyl_comp_take G (mem_wordsOfLength.1 hx)]

/-- The integral of a function of the first `n` bits is a sum over the words of length `n`. -/
theorem integral_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ) :
    ∫ ω, G (ω.take n) ∂Q = ∑ x ∈ wordsOfLength n, G x * Q.real (cyl x) := by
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

end SOA.Solomonoff
