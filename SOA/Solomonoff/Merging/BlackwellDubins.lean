import SOA.Solomonoff.Merging.Density

set_option autoImplicit false

/-!
# Merging of opinions on sequence spaces (Blackwell–Dubins)

Let `P` and `Q` be finite measures on infinite sequences (`Tape = ℕ → Bool`, or `ℕ → α` over an
arbitrary finite alphabet `α`) with `P ≪ Q`. Then for `P`-almost every sequence `z`, the
conditional distributions of `P` and `Q` given the first `n` symbols of `z` merge in total
variation as `n → ∞`:

  `sup_A |P(A | z₁…zₙ) - Q(A | z₁…zₙ)| → 0`

(`ae_tendsto_condVariation` on `Tape`; `ae_tendsto_condVariation_of_ac` /
`ae_tendsto_condVariation_alpha` on `ℕ → α`).

This is the theorem of Blackwell and Dubins (*Merging of opinions with increasing information*,
Ann. Math. Statist. 33 (1962); the statement is the standard one, the paper was not consulted).
The supremum is over all events, so it covers predictions about every finite or infinite stretch
of the future at once.

## Proof

Let `f = dP/dQ` and let `Dₙ = P(z₁…zₙ) / Q(z₁…zₙ)` be its average over the cylinder of `z₁…zₙ`.
For every event `A`,

  `|P(A | z₁…zₙ) - Q(A | z₁…zₙ)| ≤ (average of |f - Dₙ| over the cylinder) / Dₙ`

(`abs_cond_sub_le`, `abs_cond_sub_le_seq`). For `N ≤ n` the numerator is at most the cylinder
average of `|f - D_N|` plus `|D_N - Dₙ|`. By Lévy's upward theorem (`ae_tendsto_cylAverage`,
`ae_tendsto_cylAverageSeq`) these tend to `|f z - D_N|` and to `|D_N - f z|` as `n → ∞`, and
`D_N → f z` as `N → ∞`; so the numerator tends to `0` (`ae_tendsto_densityGap`,
`ae_tendsto_densityGapSeq`). The denominator tends to `f z`, which is positive for `P`-almost
every `z`.

## Main definitions

* `condVariation P Q x`, `condVariationSeq P Q x`: the total variation distance
  `sup_A |P(A | x) - Q(A | x)|` between the conditional distributions given prefix `x`.

## Main results

* `ae_tendsto_condVariation`, `ae_tendsto_condVariation_of_ac`, `ae_tendsto_condVariation_alpha`:
  merging of opinions under `P ≪ Q`.
* `abs_cond_sub_le_condVariation`, `abs_cond_sub_le_condVariationSeq`: total variation bounds the
  difference on each event.
* `not_ae_tendsto_condVariation_dirac`, `not_ae_tendsto_condVariationSeq_dirac`: absolute
  continuity cannot be dropped.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-- The total variation distance between the conditional distributions of `P` and `Q`, given
that the sequence begins with `x`: the supremum of `|P(A | x) - Q(A | x)|` over events `A`. -/
noncomputable def condVariation (P Q : Measure Tape) (x : List Bool) : ℝ :=
  ⨆ A : {A : Set Tape // MeasurableSet A}, |P[|cyl x].real A - Q[|cyl x].real A|

section Basic

variable (P Q : Measure Tape) (x : List Bool)

theorem abs_cond_sub_le_one (A : Set Tape) : |P[|cyl x].real A - Q[|cyl x].real A| ≤ 1 := by
  have h₁ : P[|cyl x].real A ≤ 1 := measureReal_le_one
  have h₂ : Q[|cyl x].real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ P[|cyl x].real A := measureReal_nonneg
  have h₄ : 0 ≤ Q[|cyl x].real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem condVariation_nonneg : 0 ≤ condVariation P Q x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem condVariation_le_one : condVariation P Q x ≤ 1 :=
  Real.iSup_le (fun A => abs_cond_sub_le_one P Q x A) zero_le_one

variable {P Q x}

/-- `condVariation` bounds the difference of the two conditional probabilities of every event. -/
theorem abs_cond_sub_le_condVariation {A : Set Tape} (hA : MeasurableSet A) :
    |P[|cyl x].real A - Q[|cyl x].real A| ≤ condVariation P Q x :=
  le_ciSup (f := fun A : {A : Set Tape // MeasurableSet A} =>
      |P[|cyl x].real A - Q[|cyl x].real A|)
    ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_cond_sub_le_one P Q x A⟩ ⟨A, hA⟩

theorem cond_cyl_real_apply (P : Measure Tape) (x : List Bool) (A : Set Tape) :
    P[|cyl x].real A = (P.real (cyl x))⁻¹ * P.real (cyl x ∩ A) := by
  rw [measureReal_def, cond_apply (measurableSet_cyl x), ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- Symmetry of conditional total variation `condVariation`. -/
theorem condVariation_symm (P Q : Measure Tape) (x : List Bool) :
    condVariation P Q x = condVariation Q P x := by
  unfold condVariation
  refine congrArg sSup (Set.ext fun r => ?_)
  simp only [Set.mem_range]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, by rw [← hA, abs_sub_comm]⟩,
    fun ⟨A, hA⟩ => ⟨A, by rw [← hA, abs_sub_comm]⟩⟩

/-- Triangle inequality for conditional total variation `condVariation`. -/
theorem condVariation_triangle (P Q₁ Q₂ : Measure Tape) (x : List Bool) :
    condVariation Q₁ Q₂ x ≤ condVariation P Q₁ x + condVariation P Q₂ x := by
  have hnonneg : 0 ≤ condVariation P Q₁ x + condVariation P Q₂ x :=
    add_nonneg (condVariation_nonneg P Q₁ x) (condVariation_nonneg P Q₂ x)
  refine Real.iSup_le (fun A => ?_) hnonneg
  calc |Q₁[|cyl x].real A.1 - Q₂[|cyl x].real A.1|
      ≤ |P[|cyl x].real A.1 - Q₁[|cyl x].real A.1| +
          |P[|cyl x].real A.1 - Q₂[|cyl x].real A.1| := by
        rw [abs_sub_comm (P[|cyl x].real A.1) (Q₁[|cyl x].real A.1)]
        exact abs_sub_le _ _ _
    _ ≤ condVariation P Q₁ x + condVariation P Q₂ x :=
        add_le_add (abs_cond_sub_le_condVariation A.2) (abs_cond_sub_le_condVariation A.2)

end Basic

/-! ### The density and its cylinder averages -/

/-- The density `dP/dQ`, as a real function. -/
noncomputable def density (P Q : Measure Tape) (ω : Tape) : ℝ := (P.rnDeriv Q ω).toReal

/-- The `Q`-average, over the cylinder of `x`, of the distance between the density `dP/dQ` and
its average over that cylinder. -/
noncomputable def densityGap (P Q : Measure Tape) (x : List Bool) : ℝ :=
  cylAverage Q (fun ω => |density P Q ω - cylAverage Q (density P Q) x|) x

theorem densityGap_nonneg (P Q : Measure Tape) (x : List Bool) : 0 ≤ densityGap P Q x :=
  cylAverage_nonneg (fun _ => abs_nonneg _) x

theorem integrable_density {P Q : Measure Tape} [IsFiniteMeasure P] :
    Integrable (density P Q) Q :=
  Measure.integrable_toReal_rnDeriv

variable {P Q : Measure Tape} [IsFiniteMeasure P] [IsFiniteMeasure Q]

attribute [local instance] Measure.haveLebesgueDecomposition_of_finiteMeasure

/-- The average of the density over a cylinder is the ratio of the two measures of it. -/
theorem cylAverage_density (hPQ : P ≪ Q) (x : List Bool) :
    cylAverage Q (density P Q) x = P.real (cyl x) / Q.real (cyl x) := by
  rw [cylAverage]
  congr 1
  exact Measure.setIntegral_toReal_rnDeriv' hPQ (measurableSet_cyl x)

/-- The conditional probabilities of an event under `P` and under `Q` differ by at most the
relative oscillation of the density `dP/dQ` on the cylinder. -/
theorem abs_cond_sub_le (hPQ : P ≪ Q) {x : List Bool} (hx : P (cyl x) ≠ 0) {A : Set Tape}
    (hA : MeasurableSet A) :
    |P[|cyl x].real A - Q[|cyl x].real A| ≤
      densityGap P Q x / cylAverage Q (density P Q) x := by
  have hp : 0 < P.real (cyl x) :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hx)
  have hq : 0 < Q.real (cyl x) :=
    measureReal_nonneg.lt_of_ne'
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 fun h => hx (hPQ h))
  set D := cylAverage Q (density P Q) x with hD
  have hDeq : D = P.real (cyl x) / Q.real (cyl x) := cylAverage_density hPQ x
  have hCA : MeasurableSet (cyl x ∩ A) := (measurableSet_cyl x).inter hA
  have hint : Integrable (fun ω => density P Q ω - D) Q :=
    integrable_density.sub (integrable_const D)
  have h1 : P[|cyl x].real A - Q[|cyl x].real A =
      (P.real (cyl x))⁻¹ * ∫ ω in cyl x ∩ A, (density P Q ω - D) ∂Q := by
    rw [cond_cyl_real_apply, cond_cyl_real_apply,
      integral_sub integrable_density.integrableOn (integrable_const D).integrableOn,
      setIntegral_const, smul_eq_mul]
    have : ∫ ω in cyl x ∩ A, density P Q ω ∂Q = P.real (cyl x ∩ A) :=
      Measure.setIntegral_toReal_rnDeriv' hPQ hCA
    rw [this, hDeq]
    field_simp
  have h2 : |∫ ω in cyl x ∩ A, (density P Q ω - D) ∂Q| ≤
      ∫ ω in cyl x, |density P Q ω - D| ∂Q :=
    (abs_integral_le_integral_abs).trans
      (setIntegral_mono_set hint.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
        (ae_of_all _ Set.inter_subset_left))
  have h3 : ∫ ω in cyl x, |density P Q ω - D| ∂Q = densityGap P Q x * Q.real (cyl x) :=
    (cylAverage_mul_measureReal _ x).symm
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hp)]
  calc (P.real (cyl x))⁻¹ * |∫ ω in cyl x ∩ A, (density P Q ω - D) ∂Q|
      ≤ (P.real (cyl x))⁻¹ * (densityGap P Q x * Q.real (cyl x)) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (inv_pos.2 hp).le
    _ = densityGap P Q x / D := by
        rw [hDeq]
        field_simp

variable (P Q) in
/-- The oscillation of the density on the cylinders shrinking to `z` tends to `0`, for almost
every `z`. -/
theorem ae_tendsto_densityGap :
    ∀ᵐ z ∂Q, Tendsto (fun n => densityGap P Q (z.take n)) atTop (𝓝 0) := by
  have hf : Integrable (density P Q) Q := integrable_density
  have hg : ∀ N, Integrable
      (fun ω => |density P Q ω - cylAverage Q (density P Q) (ω.take N)|) Q := fun N =>
    (hf.sub (integrable_comp_take Q _ N)).abs
  filter_upwards [ae_tendsto_cylAverage hf, ae_all_iff.2 fun N => ae_tendsto_cylAverage (hg N)]
    with z hD hG
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD (ε / 4) (by positivity)
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 (hG N) (ε / 4) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  set D := cylAverage Q (density P Q) with hDdef
  have key : densityGap P Q (z.take n) ≤
      cylAverage Q (fun ω => |density P Q ω - D (ω.take N)|) (z.take n) +
        |D (z.take N) - D (z.take n)| := by
    refine cylAverage_le_add_const (hf.sub (integrable_const _)).abs (hg N) (abs_nonneg _)
      fun ω hω => ?_
    rw [cyl_take] at hω
    have hωN : ω.take N = z.take N := by
      rw [← Tape.take_take ω hnN, ← Tape.take_take z hnN, show ω.take n = z.take n from hω]
    rw [hωN]
    exact abs_sub_le _ _ _
  have h1 := hN n hnN
  have h2 := hN N le_rfl
  have h3 := hN' n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [sub_zero, abs_of_nonneg (densityGap_nonneg P Q _)]
  have h4 : |D (z.take N) - D (z.take n)| ≤
      |D (z.take N) - density P Q z| + |D (z.take n) - density P Q z| := by
    rw [abs_sub_comm (D (z.take n))]
    exact abs_sub_le _ _ _
  have h5 := (abs_lt.1 h3).2
  rw [abs_sub_comm (density P Q z)] at h5
  linarith

/-- **Merging of opinions** (Blackwell–Dubins), for binary sequences. If `P ≪ Q`, then for
`P`-almost every sequence `z` the conditional distributions of `P` and of `Q` given the first
`n` bits of `z` merge in total variation. -/
theorem ae_tendsto_condVariation (hPQ : P ≪ Q) :
    ∀ᵐ z ∂P, Tendsto (fun n => condVariation P Q (z.take n)) atTop (𝓝 0) := by
  filter_upwards [ae_forall_measure_cyl_ne_zero P, hPQ.ae_le (ae_tendsto_densityGap P Q),
    hPQ.ae_le (ae_tendsto_cylAverage (integrable_density (P := P) (Q := Q))),
    Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with z hz hgap hD hpos hfin
  have hfz : density P Q z ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  have h := hgap.div hD hfz
  rw [zero_div] at h
  refine squeeze_zero (fun n => condVariation_nonneg P Q _) (fun n => ?_) h
  have hDn : 0 ≤ cylAverage Q (density P Q) (z.take n) :=
    cylAverage_nonneg (fun _ => ENNReal.toReal_nonneg) _
  exact Real.iSup_le (fun A => abs_cond_sub_le hPQ (hz n) A.2)
    (div_nonneg (densityGap_nonneg P Q _) hDn)

/-! ### Absolute continuity cannot be dropped -/

/-- Two point masses at different sequences never merge: along the sequence carrying `P`, the
total variation distance of the conditionals is `1` from the first bit on. So the hypothesis
`P ≪ Q` of `ae_tendsto_condVariation` cannot be dropped. -/
theorem not_ae_tendsto_condVariation_dirac :
    ¬ ∀ᵐ z ∂(Measure.dirac fun _ => false : Measure Tape),
      Tendsto (fun n => condVariation (Measure.dirac fun _ => false)
        (Measure.dirac fun _ => true) (z.take n)) atTop (𝓝 0) := by
  intro h
  rw [ae_dirac_eq, eventually_pure] at h
  set z : Tape := fun _ => false
  have hge : ∀ n, 1 ≤ n →
      1 ≤ condVariation (Measure.dirac z) (Measure.dirac fun _ => true) (z.take n) := by
    intro n hn
    have hz : z ∈ cyl (z.take n) := mem_cyl_take z n
    have ht : (fun _ => true : Tape) ∉ cyl (z.take n) := by
      rw [cyl_take]
      intro h'
      have := congrFun (List.ofFn_injective h') ⟨0, hn⟩
      simp [z] at this
    have hP : (Measure.dirac z).real (cyl (z.take n)) = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_cyl _),
        Set.indicator_of_mem hz]
      simp
    have hQ : (Measure.dirac (fun _ => true : Tape)).real (cyl (z.take n)) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_cyl _),
        Set.indicator_of_notMem ht]
      simp
    have := abs_cond_sub_le_condVariation (P := Measure.dirac z)
      (Q := Measure.dirac fun _ => true) (x := z.take n) MeasurableSet.univ
    rwa [cond_cyl_real_apply, cond_cyl_real_apply, Set.inter_univ, hP, hQ,
      inv_one, mul_one, mul_zero, sub_zero, abs_one] at this
  have hlt := h.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨n, hn⟩ := (hlt.and (eventually_ge_atTop 1)).exists
  exact absurd (hge n hn.2) (not_le.2 hn.1)

/-! ## Finite-alphabet Blackwell–Dubins merging on `ℕ → α` -/

/-- Total variation distance between the conditional future laws of `P` and `Q` on `ℕ → α` given
that the sequence begins with `x : List α`. On `Tape = ℕ → Bool`, this is definitionally
`condVariation P Q x`. -/
noncomputable def condVariationSeq {α : Type*} [MeasurableSpace α]
    (P Q : Measure (ℕ → α)) (x : List α) : ℝ :=
  ⨆ A : {A : Set (ℕ → α) // MeasurableSet A}, |P[|cylSeq x].real A - Q[|cylSeq x].real A|

section BasicAlpha

variable {α : Type*} [MeasurableSpace α]

theorem abs_cond_sub_le_one_seq (P Q : Measure (ℕ → α)) (x : List α) (A : Set (ℕ → α)) :
    |P[|cylSeq x].real A - Q[|cylSeq x].real A| ≤ 1 := by
  have h₁ : P[|cylSeq x].real A ≤ 1 := measureReal_le_one
  have h₂ : Q[|cylSeq x].real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ P[|cylSeq x].real A := measureReal_nonneg
  have h₄ : 0 ≤ Q[|cylSeq x].real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem condVariationSeq_nonneg (P Q : Measure (ℕ → α)) (x : List α) :
    0 ≤ condVariationSeq P Q x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem condVariationSeq_le_one (P Q : Measure (ℕ → α)) (x : List α) :
    condVariationSeq P Q x ≤ 1 :=
  Real.iSup_le (fun A => abs_cond_sub_le_one_seq P Q x A) zero_le_one

theorem abs_cond_sub_le_condVariationSeq {P Q : Measure (ℕ → α)} {x : List α}
    {A : Set (ℕ → α)} (hA : MeasurableSet A) :
    |P[|cylSeq x].real A - Q[|cylSeq x].real A| ≤ condVariationSeq P Q x :=
  le_ciSup (f := fun A : {A : Set (ℕ → α) // MeasurableSet A} =>
      |P[|cylSeq x].real A - Q[|cylSeq x].real A|)
    ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_cond_sub_le_one_seq P Q x A⟩ ⟨A, hA⟩

theorem cond_cylSeq_real_apply [DiscreteMeasurableSpace α] (P : Measure (ℕ → α)) (x : List α)
    (A : Set (ℕ → α)) :
    P[|cylSeq x].real A = (P.real (cylSeq x))⁻¹ * P.real (cylSeq x ∩ A) := by
  rw [measureReal_def, cond_apply (measurableSet_cylSeq x), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  rfl

end BasicAlpha

section MergingAlpha

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Real-valued Radon–Nikodym density `dP/dQ` on `ℕ → α`. -/
noncomputable def densitySeq {α : Type*} [MeasurableSpace α]
    (P Q : Measure (ℕ → α)) (ω : ℕ → α) : ℝ :=
  (P.rnDeriv Q ω).toReal

/-- `Q`-average over `cylSeq x` of the oscillation of `densitySeq P Q` around its cylinder
average. -/
noncomputable def densityGapSeq {α : Type*} [MeasurableSpace α]
    (P Q : Measure (ℕ → α)) (x : List α) : ℝ :=
  cylAverageSeq Q (fun ω => |densitySeq P Q ω - cylAverageSeq Q (densitySeq P Q) x|) x

theorem densityGapSeq_nonneg {α : Type*} [MeasurableSpace α]
    (P Q : Measure (ℕ → α)) (x : List α) : 0 ≤ densityGapSeq P Q x :=
  cylAverageSeq_nonneg (fun _ => abs_nonneg _) x

theorem integrable_densitySeq {α : Type*} [MeasurableSpace α] {P Q : Measure (ℕ → α)}
    [IsFiniteMeasure P] : Integrable (densitySeq P Q) Q :=
  Measure.integrable_toReal_rnDeriv

omit [Fintype α] [DecidableEq α] in
theorem cylAverageSeq_densitySeq {P Q : Measure (ℕ → α)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (x : List α) :
    cylAverageSeq Q (densitySeq P Q) x = P.real (cylSeq x) / Q.real (cylSeq x) := by
  rw [cylAverageSeq]
  congr 1
  exact Measure.setIntegral_toReal_rnDeriv' hPQ (measurableSet_cylSeq x)

omit [Fintype α] [DecidableEq α] in
theorem abs_cond_sub_le_seq {P Q : Measure (ℕ → α)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) {x : List α} (hx : P (cylSeq x) ≠ 0) {A : Set (ℕ → α)} (hA : MeasurableSet A) :
    |P[|cylSeq x].real A - Q[|cylSeq x].real A| ≤
      densityGapSeq P Q x / cylAverageSeq Q (densitySeq P Q) x := by
  have hp : 0 < P.real (cylSeq x) :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hx)
  have hq : 0 < Q.real (cylSeq x) :=
    measureReal_nonneg.lt_of_ne'
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 fun h => hx (hPQ h))
  set D := cylAverageSeq Q (densitySeq P Q) x
  have hDeq : D = P.real (cylSeq x) / Q.real (cylSeq x) := cylAverageSeq_densitySeq hPQ x
  have hCA : MeasurableSet (cylSeq x ∩ A) := (measurableSet_cylSeq x).inter hA
  have hint : Integrable (fun ω => densitySeq P Q ω - D) Q :=
    integrable_densitySeq.sub (integrable_const D)
  have h1 : P[|cylSeq x].real A - Q[|cylSeq x].real A =
      (P.real (cylSeq x))⁻¹ * ∫ ω in cylSeq x ∩ A, (densitySeq P Q ω - D) ∂Q := by
    rw [cond_cylSeq_real_apply, cond_cylSeq_real_apply,
      integral_sub integrable_densitySeq.integrableOn (integrable_const D).integrableOn,
      setIntegral_const, smul_eq_mul]
    have : ∫ ω in cylSeq x ∩ A, densitySeq P Q ω ∂Q = P.real (cylSeq x ∩ A) :=
      Measure.setIntegral_toReal_rnDeriv' hPQ hCA
    rw [this, hDeq]
    field_simp
  have h2 : |∫ ω in cylSeq x ∩ A, (densitySeq P Q ω - D) ∂Q| ≤
      ∫ ω in cylSeq x, |densitySeq P Q ω - D| ∂Q :=
    (abs_integral_le_integral_abs).trans
      (setIntegral_mono_set hint.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
        (ae_of_all _ Set.inter_subset_left))
  have h3 : ∫ ω in cylSeq x, |densitySeq P Q ω - D| ∂Q = densityGapSeq P Q x * Q.real (cylSeq x) :=
    (cylAverageSeq_mul_measureReal _ x).symm
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hp)]
  calc (P.real (cylSeq x))⁻¹ * |∫ ω in cylSeq x ∩ A, (densitySeq P Q ω - D) ∂Q|
      ≤ (P.real (cylSeq x))⁻¹ * (densityGapSeq P Q x * Q.real (cylSeq x)) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (inv_pos.2 hp).le
    _ = densityGapSeq P Q x / D := by
        rw [hDeq]
        field_simp

theorem ae_tendsto_densityGapSeq (P Q : Measure (ℕ → α)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ z ∂Q, Tendsto (fun n => densityGapSeq P Q (seqTake z n)) atTop (𝓝 0) := by
  have hf : Integrable (densitySeq P Q) Q := integrable_densitySeq
  have hg : ∀ N, Integrable
      (fun ω => |densitySeq P Q ω - cylAverageSeq Q (densitySeq P Q) (seqTake ω N)|) Q := fun N =>
    (hf.sub (integrable_comp_seqTake Q _ N)).abs
  filter_upwards [ae_tendsto_cylAverageSeq hf,
    ae_all_iff.2 fun N => ae_tendsto_cylAverageSeq (hg N)] with z hD hG
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD (ε / 4) (by positivity)
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 (hG N) (ε / 4) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  set D := cylAverageSeq Q (densitySeq P Q)
  have key : densityGapSeq P Q (seqTake z n) ≤
      cylAverageSeq Q (fun ω => |densitySeq P Q ω - D (seqTake ω N)|) (seqTake z n) +
        |D (seqTake z N) - D (seqTake z n)| := by
    refine cylAverageSeq_le_add_const (hf.sub (integrable_const _)).abs (hg N) (abs_nonneg _)
      fun ω hω => ?_
    rw [cylSeq_seqTake] at hω
    have hωN : seqTake ω N = seqTake z N := by
      rw [← seqTake_take ω hnN, ← seqTake_take z hnN, show seqTake ω n = seqTake z n from hω]
    rw [hωN]
    exact abs_sub_le _ _ _
  have h1 := hN n hnN
  have h2 := hN N le_rfl
  have h3 := hN' n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [sub_zero, abs_of_nonneg (densityGapSeq_nonneg P Q _)]
  have h4 : |D (seqTake z N) - D (seqTake z n)| ≤
      |D (seqTake z N) - densitySeq P Q z| + |D (seqTake z n) - densitySeq P Q z| := by
    rw [abs_sub_comm (D (seqTake z n))]
    exact abs_sub_le _ _ _
  have h5 := (abs_lt.1 h3).2
  rw [abs_sub_comm (densitySeq P Q z)] at h5
  linarith

/-- **Blackwell–Dubins merging of opinions on `ℕ → α` under `P ≪ Q` alone.** If `P` and `Q` are
finite measures on `ℕ → α` with `P ≪ Q`, then along `P`-almost every sequence `ω : ℕ → α`, the
total variation distance between the conditional future laws of `P` and `Q` given `seqTake ω n`
tends to `0` as `n → ∞`. -/
theorem ae_tendsto_condVariation_of_ac {P Q : Measure (ℕ → α)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => condVariationSeq P Q (seqTake ω n)) atTop (𝓝 0) := by
  filter_upwards [ae_forall_measure_cylSeq_ne_zero P, hPQ.ae_le (ae_tendsto_densityGapSeq P Q),
    hPQ.ae_le (ae_tendsto_cylAverageSeq (integrable_densitySeq (P := P) (Q := Q))),
    Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with ω hω hgap hD hpos hfin
  have hfz : densitySeq P Q ω ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  have h := hgap.div hD hfz
  rw [zero_div] at h
  refine squeeze_zero (fun _ => condVariationSeq_nonneg P Q _) (fun n => ?_) h
  have hDn : 0 ≤ cylAverageSeq Q (densitySeq P Q) (seqTake ω n) :=
    cylAverageSeq_nonneg (fun _ => ENNReal.toReal_nonneg) _
  exact Real.iSup_le (fun A => abs_cond_sub_le_seq hPQ (hω n) A.2)
    (div_nonneg (densityGapSeq_nonneg P Q _) hDn)

/-- Alias for `ae_tendsto_condVariation_of_ac`: Blackwell–Dubins merging on `ℕ → α`. -/
theorem ae_tendsto_condVariation_alpha {P Q : Measure (ℕ → α)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => condVariationSeq P Q (seqTake ω n)) atTop (𝓝 0) :=
  ae_tendsto_condVariation_of_ac hPQ

omit [Fintype α] [DecidableEq α] in
/-- Absolute continuity cannot be dropped on `ℕ → α`: two Dirac masses on distinct constant
sequences remain at conditional total variation distance `1` for every `n ≥ 1`. -/
theorem not_ae_tendsto_condVariationSeq_dirac {a b : α} (hab : a ≠ b) :
    ¬ ∀ᵐ ω ∂(Measure.dirac (fun _ => a) : Measure (ℕ → α)),
      Tendsto (fun n => condVariationSeq (Measure.dirac (fun _ => a))
        (Measure.dirac (fun _ => b)) (seqTake ω n)) atTop (𝓝 0) := by
  intro h
  rw [ae_dirac_eq, eventually_pure] at h
  set z : ℕ → α := fun _ => a
  have hge : ∀ n, 1 ≤ n →
      1 ≤ condVariationSeq (Measure.dirac z) (Measure.dirac (fun _ => b)) (seqTake z n) := by
    intro n hn
    have hz : z ∈ cylSeq (seqTake z n) := mem_cylSeq_seqTake z n
    have hb : (fun _ => b : ℕ → α) ∉ cylSeq (seqTake z n) := by
      rw [cylSeq_seqTake]
      intro h'
      have := congrFun (List.ofFn_injective h') ⟨0, hn⟩
      exact hab this.symm
    have hP : (Measure.dirac z).real (cylSeq (seqTake z n)) = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_cylSeq _),
        Set.indicator_of_mem hz]
      simp
    have hQ : (Measure.dirac (fun _ => b : ℕ → α)).real (cylSeq (seqTake z n)) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_cylSeq _),
        Set.indicator_of_notMem hb]
      simp
    have := abs_cond_sub_le_condVariationSeq (P := Measure.dirac z)
      (Q := Measure.dirac (fun _ => b)) (x := seqTake z n) MeasurableSet.univ
    rwa [cond_cylSeq_real_apply, cond_cylSeq_real_apply, Set.inter_univ, hP, hQ,
      inv_one, mul_one, mul_zero, sub_zero, abs_one] at this
  have hlt := h.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨n, hn⟩ := (hlt.and (eventually_ge_atTop 1)).exists
  exact absurd (hge n hn.2) (not_le.2 hn.1)

end MergingAlpha

end SOA.Solomonoff

#print axioms SOA.Solomonoff.ae_tendsto_condVariation
#print axioms SOA.Solomonoff.ae_tendsto_condVariation_of_ac
#print axioms SOA.Solomonoff.ae_tendsto_condVariation_alpha
#print axioms SOA.Solomonoff.not_ae_tendsto_condVariationSeq_dirac
