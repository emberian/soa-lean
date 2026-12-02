import SOA.Selection.CosmologicalSelectionLimit
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Stochastic multitype Galton–Watson processes and the $L^2$ and $L \log L$ Kesten–Stigum theorems

`SOA.Selection.CosmologicalSelection` and `SOA.Selection.CosmologicalSelectionLimit` study the
deterministic mean process `genR N Q m₀ n = m₀ ᵥ* M ^ n`, leaving open the stochastic branching
process itself. This file lifts cosmological selection to **stochastic multitype Galton–Watson
branching processes** on a probability space, culminating in both the general filtered $L^2$
Kesten–Stigum theorem and the weak-moment **$L \log L$ multitype Kesten–Stigum theorem** via
level-dependent truncation on the canonical branching space.

## Convention Alignment with `SOA.LinearAlgebra.PerronFrobenius`

Throughout `SOA`, `M.IsPerronTriple r v w` means:
* `M *ᵥ v = r • v` (`v > 0` is the **right** Perron eigenvector: long-run *reproductive value*);
* `w ᵥ* M = r • w` (`w > 0` is the **left** Perron eigenvector: asymptotic *type proportions*);
* `w ⬝ᵥ v = 1`.

Accordingly:
* The **Perron martingale** weights types by their reproductive value `v`:
  `perronMartingale Z r v n ω = (∑ t, (Z n ω t : ℝ) * v t) / r ^ n`.
* The **Kesten–Stigum theorem** proves almost-sure convergence along the left Perron vector `w`:
  `(Z n ω t : ℝ) / r ^ n → W_∞ ω * w t`, so sample-path type proportions converge almost surely on
  `{W_∞ > 0}` to `w t / ∑ s, w s`, matching `CosmologicalSelectionLimit.tendsto_law_genR`.

## Main results

1. **Multitype probability generating function & extinction fixed point (`pgf`, `extinctProb`).**
   * `extinctSeq_monotone`, `tendsto_extinctSeq`, `pgf_extinctProb_eq`,
     `extinctProb_le_of_fixedPoint`: the iterates `q_n = (pgf p)^[n] 0` increase monotonically on
     `[0, 1]^T` to the minimal fixed point `q = pgf p q`.

2. **Canonical stochastic construction on `Measure.infinitePi` (`gwMeasure`, `gwZ`).**
   * Constructed from scratch on countable product space `GWSpc T = (ℕ × T × ℕ) → (T → ℕ)` for
     **any** offspring law `p : T → PMF (T → ℕ)` with zero extra axioms.
   * `gwMeasure_gwZ_eq_zero`, `gwMeasure_eventually_eq_zero`: exact PGF identity
     `(P_s {Z n = 0}).toReal = ((pgf p)^[n] 0) s` and `(P_s {∃ n, Z n = 0}).toReal = extinctProb p s`.
   * `canonical_multitypeGW`, `canonical_boundedVarianceGW`: under finite first / second offspring
     moments, `(gwZ z₀, gwFiltration T, gwMeasure p)` satisfies the general filtered `MultitypeGW`
     and `BoundedVarianceGW` interfaces, with conditional mean `offspringMean p`.

3. **Mean-matrix bridge & extinction / survival phase transition.**
   * `MultitypeGW.integral_Z_eq_vecMul`, `MultitypeGW.integral_Z_eq_genR`: unconditional means
     satisfy `E[Z n] = E[Z 0] ᵥ* M ^ n`, agreeing with `CosmologicalSelection.genR`.
   * `MultitypeGW.ae_eventually_zero_of_perronRoot_lt_one`,
     `extinctProb_eq_one_of_perronRoot_lt_one`: **subcritical (`r < 1`) almost-sure extinction**
     (`q = 1`).
   * `paley_zygmund_pos`, `extinctProb_lt_one_of_supercritical`,
     `extinctProb_lt_one_of_supercritical_llogL`: **supercritical (`r > 1`) positive survival**
     (`∀ s, extinctProb p s < 1` under either second moments or `HasLLogLMoment`).

4. **The Perron martingale & $L^2$ multitype Kesten–Stigum theorem (`BoundedVarianceGW`).**
   * `MultitypeGW.martingale_perronMartingale`, `MultitypeGW.ae_tendsto_perronMartingale`:
     `W_n` is a nonnegative martingale converging almost surely to `W_∞`.
   * `BoundedVarianceGW.tendsto_l2_perronMartingale`, `BoundedVarianceGW.integral_perronLimit_eq`,
     `BoundedVarianceGW.measureReal_perronLimit_pos_ge`,
     `BoundedVarianceGW.ae_tendsto_galtonWatson_perron`,
     `BoundedVarianceGW.ae_tendsto_proportions_on_pos`: $L^2$ convergence, conservation of mean,
     Paley–Zygmund survival lower bound, and almost-sure Kesten–Stigum convergence for arbitrary
     filtered `BoundedVarianceGW` processes.

5. **The weak-moment $L \log L$ multitype Kesten–Stigum theorem (`HasLLogLMoment`).**
   * `tendsto_l1_perronMartingale_llogL`, `integral_perronLimit_eq_llogL`,
     `measureReal_perronLimit_pos_llogL`: level-dependent offspring truncation at `A * r ^ n` on
     `GWSpc T` proves `∫ |W_n - W_∞| → 0`, `E[W_∞] = E[W_0] > 0`, and `P(W_∞ > 0) > 0` without
     second moments.
   * `ae_tendsto_gwZ_perron_llogL`, `ae_tendsto_gwZ_proportions_llogL`: almost-sure convergence
     `(gwZ z₀ n ω t : ℝ) / r ^ n → W_∞ ω * w t` and `gwZ z₀ n ω t / ∑ s, gwZ z₀ n ω s → w t / ∑ s, w s`
     on `{0 < W_∞}` under `HasLLogLMoment`.
   * `GaltonWatsonExample.llogL_infinite_variance_witness`: explicit heavy-tailed two-type
     offspring law satisfying `HasLLogLMoment` with **infinite** second moments
     (`¬ HasSecondMoment`), where `BoundedVarianceGW` fails to apply yet $L \log L$ Kesten–Stigum
     holds unconditionally.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966) 1211–1223.
* T. G. Kurtz, *Inequalities for the law of large numbers*, Ann. Math. Statist. 43 (1972)
  1874–1883; R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of $L \log L$ criteria for mean
  behavior of branching processes*, Ann. Probab. 23 (1995) 1125–1138 (truncation at `A · r^n`).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Ch. V.
* H.-O. Georgii, E. Baake, *Supercritical multitype branching processes: the ancestral types of
  typical individuals*, Adv. Appl. Probab. 35 (2003) 1090–1110, §2.
-/

open Finset Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace SOA.Selection

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### Helper integrability & Cauchy–Schwarz / Paley–Zygmund lemmas -/

section L2Helpers

theorem measurable_comp_at {α β γ : Type*} {mα : MeasurableSpace α} [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable[mα] f) :
    Measurable[mα] (fun a => g (f a)) :=
  fun _ hs => hf (hg hs)

theorem measurable_pi_at {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] (fun a => f a i)) : Measurable[mα] f :=
  (@measurable_pi_iff _ _ _ mα _ f).2 hf

theorem measurable_sq_at {α : Type*} {mα : MeasurableSpace α} {f : α → ℝ}
    (hf : Measurable[mα] f) : Measurable[mα] (fun a => (f a) ^ 2) :=
  measurable_comp_at (g := fun x : ℝ => x ^ 2) (f := f) (continuous_pow 2).measurable hf

theorem integrable_of_sq_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hmeas : AEStronglyMeasurable f P)
    (hsq : Integrable (fun ω => (f ω) ^ 2) P) : Integrable f P := by
  refine (hsq.add (integrable_const (1 : ℝ))).mono' hmeas (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have : (|f ω| - 1) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : |f ω| ^ 2 = (f ω) ^ 2 := sq_abs (f ω)
  nlinarith [abs_nonneg (f ω)]

theorem integrable_mul_of_sq_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf : Integrable (fun ω => (f ω) ^ 2) P) (hg : Integrable (fun ω => (g ω) ^ 2) P) :
    Integrable (fun ω => f ω * g ω) P := by
  refine (hf.add hg).mono' (hf_meas.mul hg_meas) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  have : (|f ω| - |g ω|) ^ 2 ≥ 0 := sq_nonneg _
  have h1 : |f ω| ^ 2 = (f ω) ^ 2 := sq_abs (f ω)
  have h2 : |g ω| ^ 2 = (g ω) ^ 2 := sq_abs (g ω)
  nlinarith

theorem integrable_add_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf : Integrable (fun ω => (f ω) ^ 2) P) (hg : Integrable (fun ω => (g ω) ^ 2) P) :
    Integrable (fun ω => (f ω + g ω) ^ 2) P := by
  refine ((hf.add hg).const_mul 2).mono' ((hf_meas.add hg_meas).pow 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (f ω - g ω)]

theorem integrable_sub_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf : Integrable (fun ω => (f ω) ^ 2) P) (hg : Integrable (fun ω => (g ω) ^ 2) P) :
    Integrable (fun ω => (f ω - g ω) ^ 2) P := by
  simpa [sub_eq_add_neg] using integrable_add_sq hf_meas hg_meas.neg hf (by simpa using hg)

theorem integrable_finset_sum_sq {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hmeas : ∀ i ∈ s, AEStronglyMeasurable (f i) P)
    (hsq : ∀ i ∈ s, Integrable (fun ω => (f i ω) ^ 2) P) :
    Integrable (fun ω => (∑ i ∈ s, f i ω) ^ 2) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hm_s : AEStronglyMeasurable (fun ω => ∑ i ∈ s, f i ω) P :=
      s.aestronglyMeasurable_fun_sum fun i hi => hmeas i (mem_insert_of_mem hi)
    have hsq_s := ih (fun i hi => hmeas i (mem_insert_of_mem hi))
      (fun i hi => hsq i (mem_insert_of_mem hi))
    have := integrable_add_sq (hmeas a (mem_insert_self a s)) hm_s
      (hsq a (mem_insert_self a s)) hsq_s
    simpa [sum_insert ha] using this

/-- Variance nonnegativity `(∫ f)² ≤ ∫ f²` on any probability space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  set m := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (f ω - m) ^ 2) = fun ω => (f ω) ^ 2 - 2 * m * f ω + m ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω => (f ω) ^ 2 - 2 * m * f ω) P :=
    hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  nlinarith

/-- **Paley–Zygmund inequality (`θ = 0`)**: for a nonnegative `L²` random variable `g` with
`0 < ∫ g ∂P`, `P.real {ω | 0 < g ω} ≥ (∫ g ∂P)² / ∫ g² ∂P > 0`. -/
theorem paley_zygmund_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hmeas : Measurable g) (hnn : ∀ ω, 0 ≤ g ω)
    (hg : Integrable g P) (hg2 : Integrable (fun ω => (g ω) ^ 2) P)
    (hpos : 0 < ∫ ω, g ω ∂P) :
    0 < ∫ ω, (g ω) ^ 2 ∂P ∧
      (∫ ω, g ω ∂P) ^ 2 / (∫ ω, (g ω) ^ 2 ∂P) ≤ P.real {ω | 0 < g ω} := by
  have hb_pos : 0 < ∫ ω, (g ω) ^ 2 ∂P :=
    lt_of_lt_of_le (sq_pos_of_pos hpos) (sq_integral_le_integral_sq hg hg2)
  refine ⟨hb_pos, ?_⟩
  set S : Set Ω := {ω | 0 < g ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hmeas
  set a := ∫ ω, g ω ∂P
  set b := ∫ ω, (g ω) ^ 2 ∂P
  have haS : ∫ ω in S, g ω ∂P = a := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ S
    · simp [hω]
    · have hg0 : g ω = 0 := le_antisymm (not_lt.1 hω) (hnn ω)
      simp [hω, hg0]
  have hbS : ∫ ω in S, (g ω) ^ 2 ∂P ≤ b :=
    setIntegral_le_integral hg2 (ae_of_all _ fun ω => sq_nonneg _)
  set c := a / b
  have hc_nn : 0 ≤ ∫ ω in S, (c * g ω - 1) ^ 2 ∂P := setIntegral_nonneg hS fun ω _ => sq_nonneg _
  have hexp : ∀ ω, (c * g ω - 1) ^ 2 = (c ^ 2 * (g ω) ^ 2 - 2 * c * g ω) + 1 :=
    fun _ => by ring
  have hi1 : IntegrableOn (fun ω => c ^ 2 * (g ω) ^ 2) S P := (hg2.const_mul _).integrableOn
  have hi2 : IntegrableOn (fun ω => 2 * c * g ω) S P := (hg.const_mul _).integrableOn
  have hi12 : IntegrableOn (fun ω => c ^ 2 * (g ω) ^ 2 - 2 * c * g ω) S P := hi1.sub hi2
  have hi3 : IntegrableOn (fun _ : Ω => (1 : ℝ)) S P := integrableOn_const (measure_ne_top P S)
  simp_rw [hexp] at hc_nn
  rw [integral_add hi12 hi3, integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, haS] at hc_nn
  have hcb : c ^ 2 * ∫ ω in S, (g ω) ^ 2 ∂P ≤ c ^ 2 * b :=
    mul_le_mul_of_nonneg_left hbS (sq_nonneg c)
  have hident : c ^ 2 * b - 2 * c * a = -(a ^ 2 / b) := by
    simp only [c]; field_simp; ring
  linarith

/-- Weighted Cauchy–Schwarz for finite sums:
`(∑ i ∈ s, w i * x i)² ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i)²` when `0 ≤ w i`. -/
theorem sq_sum_mul_le {ι : Type*} (s : Finset ι) {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i) ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have hl : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i)) = ∑ i ∈ s, w i * x i :=
    sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hr1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = ∑ i ∈ s, w i * (x i) ^ 2 :=
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [hl, hr1, hr2] at h

end L2Helpers

/-! ### Section 1: Multitype probability generating function & extinction fixed point -/

section PGF

/-- The unit hypercube `[0, 1]^T`. -/
def UnitCube (T : Type*) : Set (T → ℝ) := {x | (∀ t, 0 ≤ x t) ∧ ∀ t, x t ≤ 1}

omit [Fintype T] [DecidableEq T] in
theorem zero_mem_unitCube : (0 : T → ℝ) ∈ UnitCube T :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

omit [Fintype T] [DecidableEq T] in
theorem one_mem_unitCube : (1 : T → ℝ) ∈ UnitCube T :=
  ⟨fun _ => zero_le_one, fun _ => le_rfl⟩

omit [DecidableEq T] in
theorem prod_pow_mem_Icc {x : T → ℝ} (hx : x ∈ UnitCube T) (c : T → ℕ) :
    0 ≤ (∏ t, (x t) ^ (c t)) ∧ (∏ t, (x t) ^ (c t)) ≤ 1 :=
  ⟨Finset.prod_nonneg fun t _ => pow_nonneg (hx.1 t) _,
    (Finset.prod_le_prod₀ (fun t _ => pow_nonneg (hx.1 t) _)
      fun t _ => pow_le_one₀ (hx.1 t) (hx.2 t)).trans_eq Finset.prod_const_one⟩

/-- **Multitype probability generating function (PGF)**:
`pgf p s x = ∑' c, (p s c).toReal * ∏ t, (x t) ^ (c t)`. -/
noncomputable def pgf (p : T → PMF (T → ℕ)) (s : T) (x : T → ℝ) : ℝ :=
  ∑' c : T → ℕ, (p s c).toReal * ∏ t, (x t) ^ (c t)

omit [DecidableEq T] in
/-- `pgf p s x` equals the expectation of `∏ t, (x t) ^ (c t)` under `(p s).toMeasure`. -/
theorem pgf_eq_integral (p : T → PMF (T → ℕ)) (s : T) {x : T → ℝ} (hx : x ∈ UnitCube T) :
    pgf p s x = ∫ c, (∏ t, (x t) ^ (c t)) ∂(p s).toMeasure := by
  have hint : Integrable (fun c : T → ℕ => ∏ t, (x t) ^ (c t)) (p s).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun c => ?_)
    have hb := prod_pow_mem_Icc hx c
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  rw [(p s).integral_eq_tsum _ hint]
  rfl

omit [DecidableEq T] in
theorem pgf_mapsTo_unitCube (p : T → PMF (T → ℕ)) {x : T → ℝ} (hx : x ∈ UnitCube T) :
    (fun s => pgf p s x) ∈ UnitCube T := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · dsimp only
    rw [pgf_eq_integral p s hx]
    exact integral_nonneg fun c => (prod_pow_mem_Icc hx c).1
  · dsimp only
    rw [pgf_eq_integral p s hx]
    have hint : Integrable (fun c : T → ℕ => ∏ t, (x t) ^ (c t)) (p s).toMeasure := by
      refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun c => ?_)
      have hb := prod_pow_mem_Icc hx c
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    calc ∫ c, (∏ t, (x t) ^ (c t)) ∂(p s).toMeasure
        ≤ ∫ _c, (1 : ℝ) ∂(p s).toMeasure :=
          integral_mono hint (integrable_const 1) fun c => (prod_pow_mem_Icc hx c).2
      _ = 1 := by simp

omit [DecidableEq T] in
theorem pgf_one (p : T → PMF (T → ℕ)) : (fun s => pgf p s 1) = 1 := by
  funext s
  rw [pgf_eq_integral p s one_mem_unitCube]
  simp

omit [DecidableEq T] in
theorem pgf_zero_apply (p : T → PMF (T → ℕ)) (s : T) :
    pgf p s 0 = (p s 0).toReal := by
  classical
  rw [pgf_eq_integral p s zero_mem_unitCube]
  simp only [Pi.zero_apply]
  have h0 : (fun c : T → ℕ => ∏ t : T, (0 : ℝ) ^ (c t)) =
      Set.indicator ({0} : Set (T → ℕ)) (1 : (T → ℕ) → ℝ) := by
    ext c
    by_cases hc : c = 0
    · subst hc; simp
    · have ⟨t, ht⟩ : ∃ t, c t ≠ 0 := by
        by_contra hall; push Not at hall; exact hc (funext hall)
      simp only [Set.mem_singleton_iff, hc, not_false_eq_true, Set.indicator_of_notMem]
      exact Finset.prod_eq_zero (mem_univ t) (zero_pow ht)
  rw [h0, integral_indicator_one (measurableSet_singleton 0), measureReal_def,
    (p s).toMeasure_apply_singleton 0 (measurableSet_singleton 0)]

omit [DecidableEq T] in
/-- Monotonicity of `pgf` on `[0, 1]^T`. -/
theorem pgf_mono (p : T → PMF (T → ℕ)) {x y : T → ℝ} (hx : x ∈ UnitCube T)
    (hy : y ∈ UnitCube T) (hxy : x ≤ y) (s : T) :
    pgf p s x ≤ pgf p s y := by
  rw [pgf_eq_integral p s hx, pgf_eq_integral p s hy]
  have hint (z : T → ℝ) (hz : z ∈ UnitCube T) :
      Integrable (fun c : T → ℕ => ∏ t, (z t) ^ (c t)) (p s).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun c => ?_)
    have hb := prod_pow_mem_Icc hz c
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  refine integral_mono (hint x hx) (hint y hy) fun c => ?_
  exact Finset.prod_le_prod₀ (fun t _ => pow_nonneg (hx.1 t) _)
    fun t _ => pow_le_pow_left₀ (hx.1 t) (hxy t) _

/-- Generation-`n` extinction probability vector `(pgf p)^[n] 0`. -/
noncomputable def extinctSeq (p : T → PMF (T → ℕ)) (n : ℕ) : T → ℝ :=
  (fun y s => pgf p s y)^[n] 0

omit [DecidableEq T] in
theorem extinctSeq_zero (p : T → PMF (T → ℕ)) : extinctSeq p 0 = 0 := rfl

omit [DecidableEq T] in
theorem extinctSeq_succ (p : T → PMF (T → ℕ)) (n : ℕ) :
    extinctSeq p (n + 1) = fun s => pgf p s (extinctSeq p n) := by
  rw [extinctSeq, Function.iterate_succ_apply']
  rfl

omit [DecidableEq T] in
theorem extinctSeq_mem_unitCube (p : T → PMF (T → ℕ)) (n : ℕ) :
    extinctSeq p n ∈ UnitCube T := by
  induction n with
  | zero => exact zero_mem_unitCube
  | succ n ih => rw [extinctSeq_succ]; exact pgf_mapsTo_unitCube p ih

omit [DecidableEq T] in
theorem extinctSeq_monotone (p : T → PMF (T → ℕ)) : Monotone (extinctSeq p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => intro s; exact (extinctSeq_mem_unitCube p 1).1 s
  | succ n ih =>
    intro s
    rw [extinctSeq_succ, extinctSeq_succ]
    exact pgf_mono p (extinctSeq_mem_unitCube p n) (extinctSeq_mem_unitCube p (n + 1)) ih s

/-- Asymptotic extinction probability vector `q s = ⨆ n, ((pgf p)^[n] 0) s`. -/
noncomputable def extinctProb (p : T → PMF (T → ℕ)) : T → ℝ :=
  fun s => ⨆ n : ℕ, extinctSeq p n s

omit [DecidableEq T] in
theorem extinctProb_mem_unitCube (p : T → PMF (T → ℕ)) : extinctProb p ∈ UnitCube T := by
  have hbdd : ∀ s, BddAbove (Set.range fun n => extinctSeq p n s) :=
    fun s => ⟨1, Set.forall_mem_range.2 fun n => (extinctSeq_mem_unitCube p n).2 s⟩
  refine ⟨fun s => ?_, fun s => ciSup_le fun n => (extinctSeq_mem_unitCube p n).2 s⟩
  exact le_ciSup_of_le (hbdd s) 0 (by simp [extinctSeq_zero])

omit [DecidableEq T] in
theorem tendsto_extinctSeq (p : T → PMF (T → ℕ)) :
    Tendsto (extinctSeq p) atTop (𝓝 (extinctProb p)) := by
  refine tendsto_pi_nhds.2 fun s => ?_
  exact tendsto_atTop_ciSup (fun m n hmn => extinctSeq_monotone p hmn s)
    ⟨1, Set.forall_mem_range.2 fun n => (extinctSeq_mem_unitCube p n).2 s⟩

omit [DecidableEq T] in
/-- Continuity of `pgf` along sequences in `[0, 1]^T`. -/
theorem tendsto_pgf_of_tendsto (p : T → PMF (T → ℕ)) {x : ℕ → T → ℝ} {q : T → ℝ}
    (hx : ∀ n, x n ∈ UnitCube T) (hq : q ∈ UnitCube T) (hlim : Tendsto x atTop (𝓝 q)) (s : T) :
    Tendsto (fun n => pgf p s (x n)) atTop (𝓝 (pgf p s q)) := by
  simp only [fun n => pgf_eq_integral p s (hx n), pgf_eq_integral p s hq]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun _ => Measurable.of_discrete.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun c => ?_) (ae_of_all _ fun c => ?_)
  · have hb := prod_pow_mem_Icc (hx n) c
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  · exact tendsto_finsetProd univ fun t _ => ((tendsto_pi_nhds.1 hlim t).pow (c t))

omit [DecidableEq T] in
/-- **Multitype extinction fixed-point theorem**: `extinctProb p` is a fixed point of `pgf p`. -/
theorem pgf_extinctProb_eq (p : T → PMF (T → ℕ)) :
    (fun s => pgf p s (extinctProb p)) = extinctProb p := by
  funext s
  have h1 : Tendsto (fun n => extinctSeq p (n + 1) s) atTop (𝓝 (extinctProb p s)) :=
    (tendsto_pi_nhds.1 (tendsto_extinctSeq p) s).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => pgf p s (extinctSeq p n)) atTop
      (𝓝 (pgf p s (extinctProb p))) :=
    tendsto_pgf_of_tendsto p (extinctSeq_mem_unitCube p) (extinctProb_mem_unitCube p)
      (tendsto_extinctSeq p) s
  exact tendsto_nhds_unique h2 (h1.congr fun n => by rw [extinctSeq_succ])

omit [DecidableEq T] in
/-- **Minimality of `extinctProb`**: `extinctProb p` is ≤ every sub-fixed point in `[0, 1]^T`. -/
theorem extinctProb_le_of_fixedPoint (p : T → PMF (T → ℕ)) {x : T → ℝ}
    (hx : x ∈ UnitCube T) (hfix : ∀ s, pgf p s x ≤ x s) :
    extinctProb p ≤ x := by
  have hseq : ∀ n, extinctSeq p n ≤ x := fun n => by
    induction n with
    | zero => exact hx.1
    | succ n ih =>
      intro s
      rw [extinctSeq_succ]
      exact (pgf_mono p (extinctSeq_mem_unitCube p n) hx ih s).trans (hfix s)
  intro s
  exact ciSup_le fun n => hseq n s

end PGF

/-! ### Section 2: Canonical stochastic multitype Galton–Watson process on `Measure.infinitePi` -/

section CanonicalConstruction

/-- Ulam–Harris / array index `(n, s, k)`: generation `n`, parent type `s`, `k`-th parent. -/
abbrev GWIdx (T : Type*) := ℕ × T × ℕ

/-- Canonical sample space `(ℕ × T × ℕ) → (T → ℕ)` of i.i.d. offspring arrays. -/
abbrev GWSpc (T : Type*) := GWIdx T → (T → ℕ)

/-- Canonical product probability measure `Measure.infinitePi` for any offspring law `p`. -/
noncomputable def gwMeasure (p : T → PMF (T → ℕ)) : Measure (GWSpc T) :=
  Measure.infinitePi fun idx : GWIdx T => (p idx.2.1).toMeasure

instance (p : T → PMF (T → ℕ)) : IsProbabilityMeasure (gwMeasure p) := by
  unfold gwMeasure; infer_instance

/-- Coordinate projection giving the offspring vector of `(n, s, k)`. -/
def gwOffspring (idx : GWIdx T) (ω : GWSpc T) : T → ℕ := ω idx

omit [Fintype T] [DecidableEq T] in
theorem measurable_gwOffspring (idx : GWIdx T) : Measurable (gwOffspring idx) :=
  measurable_pi_apply idx

omit [Fintype T] [DecidableEq T] in
theorem iIndepFun_gwOffspring (p : T → PMF (T → ℕ)) :
    iIndepFun (gwOffspring (T := T)) (gwMeasure p) :=
  iIndepFun_infinitePi (P := fun idx : GWIdx T => (p idx.2.1).toMeasure)
    (X := fun _ x => x) (fun _ => measurable_id)

omit [Fintype T] [DecidableEq T] in
theorem hasLaw_gwOffspring (p : T → PMF (T → ℕ)) (n : ℕ) (s : T) (k : ℕ) :
    HasLaw (gwOffspring (n, s, k)) (p s).toMeasure (gwMeasure p) :=
  (measurePreserving_eval_infinitePi (fun idx : GWIdx T => (p idx.2.1).toMeasure) (n, s, k)).hasLaw

/-- Natural history filtration `ℱ_n` generated by all offspring coordinates before generation `n`
(`idx.1 < n`). -/
def gwFiltration (T : Type*) [Fintype T] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (GWSpc T)) where
  seq n := ⨆ (idx : GWIdx T) (_ : idx.1 < n),
    MeasurableSpace.comap (gwOffspring idx) inferInstance
  mono' _m _n hmn := biSup_mono fun _ h => h.trans_le hmn
  le' _n := iSup₂_le fun idx _ => (measurable_gwOffspring idx).comap_le

set_option warn.classDefReducibility false in
/-- The σ-algebra generated by generation-`n` offspring (`idx.1 = n`). -/
def gwCurrSigma (T : Type*) [Fintype T] (n : ℕ) : MeasurableSpace (GWSpc T) :=
  ⨆ (idx : GWIdx T) (_ : idx.1 = n), MeasurableSpace.comap (gwOffspring idx) inferInstance

omit [DecidableEq T] in
theorem gwCurrSigma_le (n : ℕ) : gwCurrSigma T n ≤ MeasurableSpace.pi :=
  iSup₂_le fun idx _ => (measurable_gwOffspring idx).comap_le

omit [DecidableEq T] in
/-- Generation-`n` offspring are independent of the history filtration `gwFiltration T n`. -/
theorem indep_gwFiltration_gwCurrSigma (p : T → PMF (T → ℕ)) (n : ℕ) :
    Indep (gwFiltration T n) (gwCurrSigma T n) (gwMeasure p) := by
  change Indep (⨆ idx ∈ {idx : GWIdx T | idx.1 < n}, _)
    (⨆ idx ∈ {idx : GWIdx T | idx.1 = n}, _) (gwMeasure p)
  refine indep_iSup_of_disjoint (fun idx => (measurable_gwOffspring idx).comap_le)
    (iIndepFun_gwOffspring p) ?_
  rw [Set.disjoint_left]
  intro idx hlt heq
  exact absurd heq (ne_of_lt hlt)

/-- **Canonical stochastic multitype Galton–Watson process** started at deterministic `z₀ : T → ℕ`.
-/
def gwZ (z₀ : T → ℕ) : ℕ → GWSpc T → T → ℕ
  | 0 => fun _ => z₀
  | n + 1 => fun ω t => ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), gwOffspring (n, s, k) ω t

omit [DecidableEq T] in
theorem gwZ_eq_zero_mono (z₀ : T → ℕ) {n : ℕ} {ω : GWSpc T} (h0 : gwZ z₀ n ω = 0) :
    gwZ z₀ (n + 1) ω = 0 := by
  funext t
  simp [gwZ, h0]

theorem measurable_sum_range_nat {Ω : Type*} {m : MeasurableSpace Ω} {N : Ω → ℕ}
    (hN : Measurable[m] N) {f : ℕ → Ω → ℕ} (hf : ∀ k, Measurable[m] (f k)) :
    Measurable[m] (fun ω => ∑ k ∈ range (N ω), f k ω) := by
  intro S hS
  have heq : (fun ω => ∑ k ∈ range (N ω), f k ω) ⁻¹' S =
      ⋃ l : ℕ, (N ⁻¹' {l}) ∩ ((fun ω => ∑ k ∈ range l, f k ω) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨l, hl, h⟩ => hl ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun l => ?_
  exact (hN (measurableSet_singleton l)).inter
    ((Finset.measurable_sum (range l) fun k _ => hf k) hS)

omit [DecidableEq T] in
theorem measurable_gwZ (z₀ : T → ℕ) (n : ℕ) :
    Measurable[gwFiltration T n] (gwZ z₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_pi_at fun t => ?_
    have ih' : ∀ s, Measurable[gwFiltration T (n + 1)] (fun ω => gwZ z₀ n ω s) :=
      fun s => (measurable_comp_at (measurable_pi_apply s) ih).mono
        ((gwFiltration T).mono (Nat.le_succ n)) le_rfl
    have hξ : ∀ s k, Measurable[gwFiltration T (n + 1)] (fun ω => gwOffspring (n, s, k) ω t) := by
      intro s k
      have hle : MeasurableSpace.comap (gwOffspring (n, s, k)) inferInstance ≤
          gwFiltration T (n + 1) :=
        le_iSup₂ (f := fun (idx : GWIdx T) (_ : idx.1 < n + 1) =>
          MeasurableSpace.comap (gwOffspring idx) inferInstance)
          (n, s, k) (Nat.lt_succ_self n)
      exact measurable_comp_at (measurable_pi_apply t) (Measurable.of_comap_le hle)
    exact Finset.measurable_sum univ fun s _ => measurable_sum_range_nat (ih' s) (hξ s)

omit [DecidableEq T] in
theorem measurable_gwCurrSigma_offspring (n : ℕ) (s : T) (k : ℕ) :
    Measurable[gwCurrSigma T n] (gwOffspring (n, s, k)) :=
  Measurable.of_comap_le <|
    le_iSup₂ (f := fun (idx : GWIdx T) (_ : idx.1 = n) =>
      MeasurableSpace.comap (gwOffspring idx) inferInstance)
      (n, s, k) rfl

/-- Embedding `(s, k) : Σ s : T, Fin (z s)` into generation `n` of `GWIdx T`. -/
def gwStepEmb (n : ℕ) (z : T → ℕ) (j : Σ s : T, Fin (z s)) : GWIdx T :=
  (n, j.1, j.2.val)

omit [Fintype T] [DecidableEq T] in
theorem gwStepEmb_injective (n : ℕ) (z : T → ℕ) : Function.Injective (gwStepEmb n z) := by
  rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ h
  simp only [gwStepEmb, Prod.mk.injEq, true_and] at h
  obtain ⟨rfl, hk⟩ := h
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))

omit [DecidableEq T] in
/-- Master non-negative Lebesgue disintegration at generation `n`. -/
theorem lintegral_gw_disintegrate (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (n : ℕ)
    (H : (T → ℕ) → GWSpc T → ℝ≥0∞)
    (hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z)) :
    ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) =
      ∫⁻ ω, (∫⁻ ω', H (gwZ z₀ n ω) ω' ∂(gwMeasure p)) ∂(gwMeasure p) := by
  have : Countable (T → ℕ) := inferInstance
  set P := gwMeasure p
  set A : (T → ℕ) → Set (GWSpc T) := fun z => {ω | gwZ z₀ n ω = z}
  have hA_filt : ∀ z, MeasurableSet[gwFiltration T n] (A z) :=
    fun z => measurable_gwZ z₀ n (measurableSet_singleton z)
  have hA_meas : ∀ z, MeasurableSet (A z) := fun z => (gwFiltration T).le n _ (hA_filt z)
  have hA_disj : Pairwise fun z₁ z₂ => Disjoint (A z₁) (A z₂) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hA_univ : (⋃ z, A z) = Set.univ := by
    ext ω; simp [A]
  have hind := indep_gwFiltration_gwCurrSigma p n
  have hpart (F : GWSpc T → ℝ≥0∞) : ∫⁻ ω, F ω ∂P = ∑' z, ∫⁻ ω in A z, F ω ∂P := by
    rw [← setLIntegral_univ, ← hA_univ, lintegral_iUnion hA_meas hA_disj]
  rw [hpart, hpart]
  refine tsum_congr fun z => ?_
  have hcongr1 : ∫⁻ ω in A z, H (gwZ z₀ n ω) ω ∂P = ∫⁻ ω in A z, H z ω ∂P :=
    setLIntegral_congr_fun (hA_meas z) (fun ω hω => by rw [hω])
  have hcongr2 : ∫⁻ ω in A z, (∫⁻ ω', H (gwZ z₀ n ω) ω' ∂P) ∂P =
      P (A z) * ∫⁻ ω', H z ω' ∂P := by
    have : ∫⁻ ω in A z, (∫⁻ ω', H (gwZ z₀ n ω) ω' ∂P) ∂P =
        ∫⁻ _ω in A z, (∫⁻ ω', H z ω' ∂P) ∂P :=
      setLIntegral_congr_fun (hA_meas z) (fun ω hω => by rw [hω])
    rw [this, setLIntegral_const, mul_comm]
  rw [hcongr1, hcongr2, ← lintegral_indicator (hA_meas z)]
  have heq : ∀ ω, (A z).indicator (H z) ω =
      (A z).indicator (fun _ => (1 : ℝ≥0∞)) ω * H z ω := by
    intro ω; by_cases hω : ω ∈ A z <;> simp [hω]
  simp_rw [heq]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    ((gwFiltration T).le n) (gwCurrSigma_le n) hind
    (measurable_const.indicator (hA_filt z)) (hH_meas z)]
  rw [lintegral_indicator (hA_meas z), setLIntegral_const, one_mul]

omit [DecidableEq T] in
/-- Master conditional-expectation disintegration at generation `n`. -/
theorem condExp_gw_disintegrate (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (n : ℕ)
    (H : (T → ℕ) → GWSpc T → ℝ)
    (hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z))
    (hF_int : Integrable (fun ω => H (gwZ z₀ n ω) ω) (gwMeasure p))
    (hμ_int : Integrable (fun ω => ∫ ω', H (gwZ z₀ n ω) ω' ∂(gwMeasure p)) (gwMeasure p)) :
    (gwMeasure p)[fun ω => H (gwZ z₀ n ω) ω | gwFiltration T n] =ᵐ[gwMeasure p]
      fun ω => ∫ ω', H (gwZ z₀ n ω) ω' ∂(gwMeasure p) := by
  have : Countable (T → ℕ) := inferInstance
  set P := gwMeasure p
  set μH : (T → ℕ) → ℝ := fun z => ∫ ω', H z ω' ∂P
  have hμ_sm : StronglyMeasurable[gwFiltration T n] (fun ω => μH (gwZ z₀ n ω)) :=
    (measurable_comp_at Measurable.of_discrete (measurable_gwZ z₀ n)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((gwFiltration T).le n) hF_int
    (fun S _ _ => hμ_int.integrableOn) (fun S hS _ => ?_) hμ_sm.aestronglyMeasurable
  set B : (T → ℕ) → Set (GWSpc T) := fun z => {ω | gwZ z₀ n ω = z} ∩ S
  have hB_filt : ∀ z, MeasurableSet[gwFiltration T n] (B z) :=
    fun z => (measurable_gwZ z₀ n (measurableSet_singleton z)).inter hS
  have hB_meas : ∀ z, MeasurableSet (B z) := fun z => (gwFiltration T).le n _ (hB_filt z)
  have hB_disj : Pairwise fun z₁ z₂ => Disjoint (B z₁) (B z₂) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hB_union : (⋃ z, B z) = S := by
    ext ω; simp [B]
  have hind := indep_gwFiltration_gwCurrSigma p n
  have hμ_on : IntegrableOn (fun ω => μH (gwZ z₀ n ω)) (⋃ z, B z) P :=
    hB_union ▸ hμ_int.integrableOn
  have hF_on : IntegrableOn (fun ω => H (gwZ z₀ n ω) ω) (⋃ z, B z) P :=
    hB_union ▸ hF_int.integrableOn
  rw [← hB_union, integral_iUnion hB_meas hB_disj hμ_on,
    integral_iUnion hB_meas hB_disj hF_on]
  refine tsum_congr fun z => ?_
  have hl : ∫ ω in B z, μH (gwZ z₀ n ω) ∂P = P.real (B z) * μH z := by
    have : ∫ ω in B z, μH (gwZ z₀ n ω) ∂P = ∫ _ω in B z, μH z ∂P :=
      setIntegral_congr_fun (hB_meas z) fun ω hω => by rw [hω.1]
    rw [this, setIntegral_const, smul_eq_mul]
  have hr : ∫ ω in B z, H (gwZ z₀ n ω) ω ∂P = P.real (B z) * μH z := by
    have : ∫ ω in B z, H (gwZ z₀ n ω) ω ∂P = ∫ ω in B z, H z ω ∂P :=
      setIntegral_congr_fun (hB_meas z) fun ω hω => by rw [hω.1]
    rw [this, ← integral_indicator (hB_meas z)]
    have heq : (B z).indicator (H z) = fun ω => (B z).indicator (1 : GWSpc T → ℝ) ω * H z ω := by
      ext ω; by_cases hω : ω ∈ B z <;> simp [hω]
    have hind_pair : IndepFun ((B z).indicator (1 : GWSpc T → ℝ)) (H z) P :=
      indep_of_indep_of_le hind (measurable_const.indicator (hB_filt z)).comap_le
        (hH_meas z).comap_le
    rw [heq, hind_pair.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator (hB_meas z)).aestronglyMeasurable)
      (((hH_meas z).mono (gwCurrSigma_le n) le_rfl).aestronglyMeasurable),
      integral_indicator_one (hB_meas z)]
  rw [hl, hr]

/-! #### Stochastic PGF & Extinction Identity on `CanonicalGW` -/

omit [DecidableEq T] in
/-- **Exact stochastic PGF identity**: for every `x ∈ [0, 1]^T` and `n : ℕ`,
`∫ ω, ∏ t, (x t) ^ (gwZ z₀ n ω t) ∂(gwMeasure p) = ∏ s, (((pgf p)^[n] x) s) ^ (z₀ s)`. -/
theorem integral_prod_pow_gwZ (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (n : ℕ) {x : T → ℝ}
    (hx : x ∈ UnitCube T) :
    ∫ ω, (∏ t, (x t) ^ (gwZ z₀ n ω t)) ∂(gwMeasure p) =
      ∏ s, (((fun y s => pgf p s y)^[n] x) s) ^ (z₀ s) := by
  classical
  induction n generalizing x with
  | zero => simp [gwZ]
  | succ n ih =>
    set P := gwMeasure p
    let H : (T → ℕ) → GWSpc T → ℝ := fun z ω =>
      ∏ s, ∏ k ∈ range (z s), ∏ t, (x t) ^ (gwOffspring (n, s, k) ω t)
    have hstep_eq : ∀ ω, (∏ t, (x t) ^ (gwZ z₀ (n + 1) ω t)) = H (gwZ z₀ n ω) ω := by
      intro ω
      simp only [gwZ, H]
      calc ∏ t, (x t) ^ (∑ s, ∑ k ∈ range (gwZ z₀ n ω s), gwOffspring (n, s, k) ω t)
          = ∏ t, ∏ s, ∏ k ∈ range (gwZ z₀ n ω s), (x t) ^ (gwOffspring (n, s, k) ω t) := by
              refine prod_congr rfl fun t _ => ?_
              rw [← Finset.prod_pow_eq_pow_sum]
              exact prod_congr rfl fun s _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = ∏ s, ∏ k ∈ range (gwZ z₀ n ω s), ∏ t, (x t) ^ (gwOffspring (n, s, k) ω t) := by
              rw [Finset.prod_comm]
              exact prod_congr rfl fun s _ => Finset.prod_comm
    have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
      Finset.measurable_prod univ fun s _ =>
        Finset.measurable_prod (range (z s)) fun k _ =>
          Finset.measurable_prod univ fun t _ =>
            measurable_comp_at (Measurable.of_discrete : Measurable fun m : ℕ => (x t) ^ m)
              (measurable_comp_at (measurable_pi_apply t) (measurable_gwCurrSigma_offspring n s k))
    have hH_int_val : ∀ z, ∫ ω', H z ω' ∂P = ∏ s, (pgf p s x) ^ (z s) := fun z => by
      let g : (T → ℕ) → ℝ := fun c => ∏ t, (x t) ^ (c t)
      have hrew : H z = fun ω => ∏ j : (Σ s : T, Fin (z s)),
          g (gwOffspring (gwStepEmb n z j) ω) := by
        ext ω
        simp only [H, g, gwStepEmb]
        rw [Fintype.prod_sigma]
        exact prod_congr rfl fun s _ => (Fin.prod_univ_eq_prod_range _ (z s)).symm
      have hind_j : iIndepFun (fun j : (Σ s : T, Fin (z s)) =>
          fun ω => g (gwOffspring (gwStepEmb n z j) ω)) P :=
        ((iIndepFun_gwOffspring p).precomp (gwStepEmb_injective n z)).comp
          (fun _ => g) (fun _ => Measurable.of_discrete)
      rw [hrew, hind_j.integral_fun_prod_eq_prod_integral fun j =>
        (measurable_comp_at (Measurable.of_discrete (f := g))
          (measurable_gwOffspring (gwStepEmb n z j))).aestronglyMeasurable]
      rw [Fintype.prod_sigma]
      refine prod_congr rfl fun s _ => ?_
      have hcard : ∀ k : Fin (z s),
          ∫ ω, g (gwOffspring (gwStepEmb n z ⟨s, k⟩) ω) ∂P = pgf p s x := by
        intro k
        have hlaw := hasLaw_gwOffspring p n s k.val
        dsimp only [P]
        rw [pgf_eq_integral p s hx, ← hlaw.map_eq,
          integral_map (measurable_gwOffspring _).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        rfl
      simp [hcard]
    have hF_bdd : Integrable (fun ω => H (gwZ z₀ n ω) ω) P := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
      · rw [← funext hstep_eq]
        exact (Finset.measurable_prod univ fun t _ =>
          measurable_comp_at (Measurable.of_discrete : Measurable fun m : ℕ => (x t) ^ m)
            ((measurable_comp_at (measurable_pi_apply t) (measurable_gwZ z₀ (n + 1))).mono
              ((gwFiltration T).le _) le_rfl))
          |>.aestronglyMeasurable
      · rw [← hstep_eq ω]
        have hb := prod_pow_mem_Icc hx (gwZ z₀ (n + 1) ω)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2
    have hμ_bdd : Integrable (fun ω => ∫ ω', H (gwZ z₀ n ω) ω' ∂P) P := by
      simp only [hH_int_val]
      refine (integrable_const (1 : ℝ)).mono'
        ((measurable_comp_at (Measurable.of_discrete : Measurable fun z : T → ℕ => ∏ s, (pgf p s x) ^ (z s))
          ((measurable_gwZ z₀ n).mono ((gwFiltration T).le n) le_rfl)).aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      have hb := prod_pow_mem_Icc (pgf_mapsTo_unitCube p hx) (gwZ z₀ n ω)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have hce := condExp_gw_disintegrate p z₀ n H hH_meas hF_bdd hμ_bdd
    have hint_eq : ∫ ω, H (gwZ z₀ n ω) ω ∂P = ∫ ω, (∫ ω', H (gwZ z₀ n ω) ω' ∂P) ∂P := by
      dsimp only [P]
      rw [← integral_condExp ((gwFiltration T).le n), integral_congr_ae hce]
    simp only [hstep_eq, hint_eq, hH_int_val]
    dsimp only [P]
    rw [ih (pgf_mapsTo_unitCube p hx), Function.iterate_succ_apply]

omit [DecidableEq T] in
/-- **Generation-`n` extinction probability** of `gwZ z₀`:
`(gwMeasure p).real {ω | gwZ z₀ n ω = 0} = ∏ s, (extinctSeq p n s) ^ (z₀ s)`. -/
theorem gwMeasure_gwZ_eq_zero (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (n : ℕ) :
    (gwMeasure p).real {ω | gwZ z₀ n ω = 0} = ∏ s, (extinctSeq p n s) ^ (z₀ s) := by
  classical
  have hind_zero : (fun ω => ∏ t, (0 : ℝ) ^ (gwZ z₀ n ω t)) =
      Set.indicator {ω | gwZ z₀ n ω = 0} (1 : GWSpc T → ℝ) := by
    ext ω
    by_cases h0 : gwZ z₀ n ω = 0
    · simp [h0]
    · have ⟨t, ht⟩ : ∃ t, gwZ z₀ n ω t ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (funext hall)
      simp only [Set.mem_ofPred_eq, h0, not_false_eq_true, Set.indicator_of_notMem]
      exact Finset.prod_eq_zero (mem_univ t) (zero_pow ht)
  have hmeas0 : MeasurableSet {ω | gwZ z₀ n ω = 0} :=
    (gwFiltration T).le n _ (measurable_gwZ z₀ n (measurableSet_singleton 0))
  have h1 := integral_prod_pow_gwZ p z₀ n zero_mem_unitCube
  simp only [Pi.zero_apply] at h1
  rw [hind_zero, integral_indicator_one hmeas0] at h1
  exact h1

/-- From a single seed individual `Pi.single s 1`, `P_s(Z n = 0) = ((pgf p)^[n] 0) s`. -/
theorem gwMeasure_single_eq_extinctSeq (p : T → PMF (T → ℕ)) (s : T) (n : ℕ) :
    (gwMeasure p).real {ω | gwZ (Pi.single s 1) n ω = 0} = extinctSeq p n s := by
  rw [gwMeasure_gwZ_eq_zero]
  rw [prod_eq_single s]
  · simp
  · intro t _ hts; simp [Pi.single_eq_of_ne hts]
  · simp

/-- **Asymptotic extinction probability from seed `s`**:
`(gwMeasure p).real {ω | ∃ n, gwZ (Pi.single s 1) n ω = 0} = extinctProb p s`. -/
theorem gwMeasure_eventually_eq_zero (p : T → PMF (T → ℕ)) (s : T) :
    (gwMeasure p).real {ω | ∃ n, gwZ (Pi.single s 1) n ω = 0} = extinctProb p s := by
  set E : ℕ → Set (GWSpc T) := fun n => {ω | gwZ (Pi.single s 1) n ω = 0}
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun n ω hω => ?_
    exact gwZ_eq_zero_mono _ hω
  have hunion : {ω | ∃ n, gwZ (Pi.single s 1) n ω = 0} = ⋃ n, E n := by
    ext ω; simp [E]
  have hm := tendsto_measure_iUnion_atTop (μ := gwMeasure p) hmono
  have hreal : Tendsto (fun n => (gwMeasure p).real (E n)) atTop
      (𝓝 ((gwMeasure p).real (⋃ n, E n))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm
  simp only [E, gwMeasure_single_eq_extinctSeq] at hreal
  rw [hunion]
  exact tendsto_nhds_unique hreal (tendsto_pi_nhds.1 (tendsto_extinctSeq p) s)

/-! #### Offspring First & Second Moments on `CanonicalGW` -/

/-- Finite first moments for an offspring law `p`. -/
def HasFirstMoment (p : T → PMF (T → ℕ)) : Prop :=
  ∀ s t, Integrable (fun c : T → ℕ => (c t : ℝ)) (p s).toMeasure

/-- Finite second moments for an offspring law `p`. -/
def HasSecondMoment (p : T → PMF (T → ℕ)) : Prop :=
  ∀ s t, Integrable (fun c : T → ℕ => (c t : ℝ) ^ 2) (p s).toMeasure

omit [DecidableEq T] in
theorem HasSecondMoment.hasFirstMoment {p : T → PMF (T → ℕ)} (h2 : HasSecondMoment p) :
    HasFirstMoment p :=
  fun s t => integrable_of_sq_integrable Measurable.of_discrete.aestronglyMeasurable (h2 s t)

/-- Mean matrix `M s t = E_{p s}[c t]` of an offspring law `p`. -/
noncomputable def offspringMean (p : T → PMF (T → ℕ)) : Matrix T T ℝ :=
  of fun s t => ∫ c, (c t : ℝ) ∂(p s).toMeasure

omit [Fintype T] [DecidableEq T] in
theorem offspringMean_nonneg (p : T → PMF (T → ℕ)) (s t : T) :
    0 ≤ offspringMean p s t :=
  integral_nonneg fun _ => Nat.cast_nonneg _

/-- Total coordinatewise offspring variance `∑ s, ∑ t, E_{p s}[(c t - M s t)²]`. -/
noncomputable def offspringVarBound (p : T → PMF (T → ℕ)) : ℝ :=
  ∑ s, ∑ t, ∫ c, ((c t : ℝ) - offspringMean p s t) ^ 2 ∂(p s).toMeasure

omit [DecidableEq T] in
theorem offspringVarBound_nonneg (p : T → PMF (T → ℕ)) :
    0 ≤ offspringVarBound p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

end CanonicalConstruction

/-! ### Section 3: General filtered `MultitypeGW` interface, mean matrix, & subcritical extinction -/

/-- A **multitype Galton–Watson process** `Z : ℕ → Ω → T → ℕ` adapted to filtration `ℱ` on a
probability space `(Ω, P)` with nonnegative mean matrix `M`. -/
structure MultitypeGW (T : Type*) [Fintype T] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Z : ℕ → Ω → T → ℕ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (M : Matrix T T ℝ) : Prop where
  M_nonneg : ∀ s t, 0 ≤ M s t
  adapted : ∀ n t, Measurable[ℱ n] (fun ω => Z n ω t)
  integrable : ∀ n t, Integrable (fun ω => (Z n ω t : ℝ)) P
  condExp_succ : ∀ n t,
    P[fun ω => (Z (n + 1) ω t : ℝ) | ℱ n] =ᵐ[P] fun ω => ∑ s, (Z n ω s : ℝ) * M s t
  zero_absorbing : ∀ n ω, Z n ω = 0 → Z (n + 1) ω = 0

/-- A multitype Galton–Watson process with **bounded offspring variance** `σSq`. -/
structure BoundedVarianceGW (T : Type*) [Fintype T] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Z : ℕ → Ω → T → ℕ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (M : Matrix T T ℝ)
    (σSq : ℝ) : Prop extends MultitypeGW T Z ℱ P M where
  σSq_nonneg : 0 ≤ σSq
  sq_integrable : ∀ n t, Integrable (fun ω => (Z n ω t : ℝ) ^ 2) P
  step_sq_le : ∀ n t,
    ∫ ω, ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2 ∂P ≤
      σSq * ∑ s, ∫ ω, (Z n ω s : ℝ) ∂P

/-! #### Instantiating `MultitypeGW` and `BoundedVarianceGW` for `CanonicalGW` -/

section CanonicalInstances

omit [DecidableEq T] in
theorem canonical_integrable_gwZ {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (n : ℕ) (t : T) :
    Integrable (fun ω => (gwZ z₀ n ω t : ℝ)) (gwMeasure p) := by
  set P := gwMeasure p
  induction n generalizing t with
  | zero => exact integrable_const (z₀ t : ℝ)
  | succ n ih =>
    have hZt_meas : Measurable (fun ω => gwZ z₀ (n + 1) ω t) :=
      (measurable_comp_at (measurable_pi_apply t) (measurable_gwZ z₀ (n + 1))).mono
        ((gwFiltration T).le _) le_rfl
    have hmeas : AEStronglyMeasurable (fun ω => (gwZ z₀ (n + 1) ω t : ℝ)) P :=
      (measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
        hZt_meas).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Nat.cast_nonneg _)]
    let H : (T → ℕ) → GWSpc T → ℝ≥0∞ := fun z ω =>
      ∑ s, ∑ k ∈ range (z s), (gwOffspring (n, s, k) ω t : ℝ≥0∞)
    have hnorm_eq : (fun ω => ENNReal.ofReal (gwZ z₀ (n + 1) ω t : ℝ)) =
        fun ω => H (gwZ z₀ n ω) ω := by
      ext ω
      rw [ENNReal.ofReal_natCast]
      simp [gwZ, H]
    have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
      Finset.measurable_sum univ fun s _ =>
        Finset.measurable_sum (range (z s)) fun k _ =>
          measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
            (measurable_comp_at (measurable_pi_apply t) (measurable_gwCurrSigma_offspring n s k))
    have hH_lint : ∀ z, ∫⁻ ω', H z ω' ∂P =
        ∑ s, (z s : ℝ≥0∞) * ENNReal.ofReal (offspringMean p s t) := fun z => by
      simp only [H]
      rw [lintegral_finsetSum _ fun s _ =>
        Finset.measurable_sum _ fun k _ =>
          measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
            (measurable_comp_at (measurable_pi_apply t) (measurable_gwOffspring _))]
      refine sum_congr rfl fun s _ => ?_
      rw [lintegral_finsetSum _ fun k _ =>
        measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
          (measurable_comp_at (measurable_pi_apply t) (measurable_gwOffspring _))]
      have hterm : ∀ k : ℕ, ∫⁻ ω', (gwOffspring (n, s, k) ω' t : ℝ≥0∞) ∂P =
          ENNReal.ofReal (offspringMean p s t) := fun k => by
        have hlaw := hasLaw_gwOffspring p n s k
        have hint := hp1 s t
        have hm := ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ => Nat.cast_nonneg _)
        dsimp only [P]
        rw [offspringMean, of_apply, hm, ← hlaw.map_eq,
          lintegral_map (Measurable.of_discrete :
            Measurable fun c : T → ℕ => ENNReal.ofReal (c t : ℝ))
            (measurable_gwOffspring _)]
        congr with ω'
        exact (ENNReal.ofReal_natCast _).symm
      simp [hterm]
    dsimp only [P] at hH_lint ⊢
    rw [hnorm_eq, lintegral_gw_disintegrate p z₀ n H hH_meas]
    simp_rw [hH_lint]
    have hZs_meas : ∀ s, Measurable (fun ω => gwZ z₀ n ω s) := fun s =>
      (measurable_comp_at (measurable_pi_apply s) (measurable_gwZ z₀ n)).mono
        ((gwFiltration T).le n) le_rfl
    rw [lintegral_finsetSum _ fun s _ =>
      (measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
        (hZs_meas s)).mul_const _]
    refine ENNReal.sum_lt_top.2 fun s _ => ?_
    rw [lintegral_mul_const _
      (measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞)) (hZs_meas s))]
    have hs_lt : ∫⁻ ω, (gwZ z₀ n ω s : ℝ≥0∞) ∂P < ∞ := by
      have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Nat.cast_nonneg _)).1 (ih s).2
      have hcast : ∀ ω, ENNReal.ofReal (gwZ z₀ n ω s : ℝ) = (gwZ z₀ n ω s : ℝ≥0∞) :=
        fun _ => ENNReal.ofReal_natCast _
      dsimp only [P]
      simp_rw [hcast] at hfin
      exact hfin
    exact ENNReal.mul_lt_top hs_lt ENNReal.ofReal_lt_top

omit [DecidableEq T] in
/-- **Canonical `MultitypeGW` theorem**: for any offspring law `p` with finite first moments,
`(gwZ z₀, gwFiltration T, gwMeasure p)` is a `MultitypeGW` with mean matrix `offspringMean p`. -/
theorem canonical_multitypeGW {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p) (z₀ : T → ℕ) :
    MultitypeGW T (gwZ z₀) (gwFiltration T) (gwMeasure p) (offspringMean p) where
  M_nonneg := offspringMean_nonneg p
  adapted n t := measurable_comp_at (measurable_pi_apply t) (measurable_gwZ z₀ n)
  integrable := canonical_integrable_gwZ hp1 z₀
  zero_absorbing n _ h0 := gwZ_eq_zero_mono z₀ h0
  condExp_succ n t := by
    set P := gwMeasure p
    let H : (T → ℕ) → GWSpc T → ℝ := fun z ω =>
      ∑ s, ∑ k ∈ range (z s), (gwOffspring (n, s, k) ω t : ℝ)
    have hξ_int : ∀ s k, Integrable (fun ω' => (gwOffspring (n, s, k) ω' t : ℝ)) P := fun s k => by
      have hlaw := hasLaw_gwOffspring p n s k
      dsimp only [P]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hp1 s t)
    have hH_eq : (fun ω => (gwZ z₀ (n + 1) ω t : ℝ)) = fun ω => H (gwZ z₀ n ω) ω := by
      ext ω; simp [gwZ, H]
    have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
      Finset.measurable_sum univ fun s _ =>
        Finset.measurable_sum (range (z s)) fun k _ =>
          measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
            (measurable_comp_at (measurable_pi_apply t) (measurable_gwCurrSigma_offspring n s k))
    have hH_int_val : ∀ z, ∫ ω', H z ω' ∂P = ∑ s, (z s : ℝ) * offspringMean p s t := fun z => by
      simp only [H]
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun k _ => hξ_int s k]
      refine sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ fun k _ => hξ_int s k]
      have hterm : ∀ k : ℕ, ∫ ω', (gwOffspring (n, s, k) ω' t : ℝ) ∂P =
          offspringMean p s t := fun k => by
        have hlaw := hasLaw_gwOffspring p n s k
        dsimp only [P]
        rw [offspringMean, of_apply, ← hlaw.map_eq,
          integral_map (measurable_gwOffspring _).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
      simp [hterm]
    have hμ_int : Integrable (fun ω => ∫ ω', H (gwZ z₀ n ω) ω' ∂P) P := by
      simp only [hH_int_val]
      exact integrable_finsetSum _ fun s _ =>
        (canonical_integrable_gwZ hp1 z₀ n s).mul_const _
    rw [hH_eq]
    have hce := condExp_gw_disintegrate p z₀ n H hH_meas
      (hH_eq ▸ canonical_integrable_gwZ hp1 z₀ (n + 1) t) hμ_int
    exact hce.trans (ae_of_all _ fun ω => hH_int_val _)

omit [DecidableEq T] in
/-- Centered step variance identity on `CanonicalGW`: for any deterministic `z : T → ℕ`,
`E[(∑_{s, k < z s} (ξ_{n,s,k,t} - M s t))²] = ∑ s, z s * Var_{p s}(c t)`. -/
theorem canonical_step_centered_sq (p : T → PMF (T → ℕ)) (hp2 : HasSecondMoment p)
    (n : ℕ) (t : T) (z : T → ℕ) :
    ∫ ω, (∑ s, ∑ k ∈ range (z s),
        ((gwOffspring (n, s, k) ω t : ℝ) - offspringMean p s t)) ^ 2 ∂(gwMeasure p) =
      ∑ s, (z s : ℝ) * ∫ c, ((c t : ℝ) - offspringMean p s t) ^ 2 ∂(p s).toMeasure := by
  classical
  set P := gwMeasure p
  set M := offspringMean p
  let g : (Σ s : T, Fin (z s)) → (T → ℕ) → ℝ := fun j c => (c t : ℝ) - M j.1 t
  let Y : (Σ s : T, Fin (z s)) → GWSpc T → ℝ := fun j ω => g j (gwOffspring (gwStepEmb n z j) ω)
  have hrew : (fun ω => (∑ s, ∑ k ∈ range (z s),
      ((gwOffspring (n, s, k) ω t : ℝ) - M s t)) ^ 2) =
      fun ω => (∑ j : (Σ s : T, Fin (z s)), Y j ω) ^ 2 := by
    ext ω
    congr 1
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun s _ => (Fin.sum_univ_eq_sum_range _ (z s)).symm
  have hind_Y : iIndepFun Y P :=
    ((iIndepFun_gwOffspring p).precomp (gwStepEmb_injective n z)).comp g
      (fun _ => Measurable.of_discrete)
  have hY_meas : ∀ j, AEStronglyMeasurable (Y j) P := fun j =>
    (measurable_comp_at (Measurable.of_discrete (f := g j))
      (measurable_gwOffspring (gwStepEmb n z j))).aestronglyMeasurable
  have hY_sq : ∀ j, Integrable (fun ω => (Y j ω) ^ 2) P := fun j => by
    have hlaw := hasLaw_gwOffspring p n j.1 j.2.val
    have hsub2 : Integrable (fun c : T → ℕ => ((c t : ℝ) - M j.1 t) ^ 2) (p j.1).toMeasure :=
      integrable_sub_sq Measurable.of_discrete.aestronglyMeasurable aestronglyMeasurable_const
        (hp2 j.1 t) (integrable_const _)
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hsub2)
  have hY_mean0 : ∀ j, ∫ ω, Y j ω ∂P = 0 := fun j => by
    have hlaw := hasLaw_gwOffspring p n j.1 j.2.val
    change ∫ ω, g j (gwOffspring (n, j.1, j.2.val) ω) ∂(gwMeasure p) = 0
    rw [← integral_map (measurable_gwOffspring _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hlaw.map_eq]
    simp only [g]
    rw [integral_sub (hp2.hasFirstMoment j.1 t) (integrable_const _), integral_const]
    simp [M, offspringMean]
  have hexp : (fun ω => (∑ j, Y j ω) ^ 2) = fun ω => ∑ j₁, ∑ j₂, Y j₁ ω * Y j₂ ω := by
    ext ω; rw [sq, sum_mul]; exact sum_congr rfl fun j₁ _ => mul_sum _ _ _
  rw [hrew, hexp, integral_finsetSum _ fun j₁ _ =>
    integrable_finsetSum _ fun j₂ _ => integrable_mul_of_sq_integrable (hY_meas j₁) (hY_meas j₂)
      (hY_sq j₁) (hY_sq j₂)]
  have hdiag : ∀ j₁ : (Σ s : T, Fin (z s)),
      ∫ ω, (∑ j₂, Y j₁ ω * Y j₂ ω) ∂P = ∫ ω, (Y j₁ ω) ^ 2 ∂P := fun j₁ => by
    rw [integral_finsetSum _ fun j₂ _ =>
      integrable_mul_of_sq_integrable (hY_meas j₁) (hY_meas j₂) (hY_sq j₁) (hY_sq j₂)]
    rw [sum_eq_single j₁]
    · exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · intro j₂ _ hj
      rw [(hind_Y.indepFun hj.symm).integral_fun_mul_eq_mul_integral (hY_meas j₁) (hY_meas j₂),
        hY_mean0 j₁, zero_mul]
    · simp
  simp only [hdiag]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  have hvar : ∀ k : Fin (z s), ∫ ω, (Y ⟨s, k⟩ ω) ^ 2 ∂P =
      ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure := fun k => by
    have hlaw := hasLaw_gwOffspring p n s k.val
    let g2 : (T → ℕ) → ℝ := fun c => ((c t : ℝ) - M s t) ^ 2
    change ∫ ω, g2 (gwOffspring (n, s, k.val) ω) ∂(gwMeasure p) = ∫ c, g2 c ∂(p s).toMeasure
    rw [← hlaw.map_eq, integral_map (measurable_gwOffspring _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  simp [hvar]

omit [DecidableEq T] in
/-- **Canonical `BoundedVarianceGW` theorem**: for any offspring law `p` with finite second
moments, `(gwZ z₀, gwFiltration T, gwMeasure p)` satisfies `BoundedVarianceGW` with variance
constant `offspringVarBound p`. -/
theorem canonical_boundedVarianceGW {p : T → PMF (T → ℕ)} (hp2 : HasSecondMoment p)
    (z₀ : T → ℕ) :
    BoundedVarianceGW T (gwZ z₀) (gwFiltration T) (gwMeasure p) (offspringMean p)
      (offspringVarBound p) := by
  set P := gwMeasure p
  set M := offspringMean p
  have hgw := canonical_multitypeGW hp2.hasFirstMoment z₀
  have hstep_diff : ∀ n t ω,
      (gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t =
        ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), ((gwOffspring (n, s, k) ω t : ℝ) - M s t) := by
    intro n t ω
    simp only [gwZ, Nat.cast_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hdiff_sq_int_and_le : ∀ n t,
      Integrable (fun ω => ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2) P ∧
        ∫ ω, ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2 ∂P ≤
          offspringVarBound p * ∑ s, ∫ ω, (gwZ z₀ n ω s : ℝ) ∂P := by
    intro n t
    let H : (T → ℕ) → GWSpc T → ℝ≥0∞ := fun z ω =>
      ENNReal.ofReal ((∑ s, ∑ k ∈ range (z s), ((gwOffspring (n, s, k) ω t : ℝ) - M s t)) ^ 2)
    have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
      measurable_comp_at (g := ENNReal.ofReal) ENNReal.measurable_ofReal <|
        measurable_sq_at <|
          Finset.measurable_sum univ fun s _ =>
            Finset.measurable_sum (range (z s)) fun k _ =>
              measurable_comp_at (g := fun m : ℕ => (m : ℝ) - M s t)
                (f := fun ω => gwOffspring (n, s, k) ω t)
                Measurable.of_discrete
                (measurable_comp_at (measurable_pi_apply t) (measurable_gwCurrSigma_offspring n s k))
    have hH_lint : ∀ z, ∫⁻ ω', H z ω' ∂(gwMeasure p) =
        ENNReal.ofReal (∑ s, (z s : ℝ) * ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure) := by
      intro z
      rw [← canonical_step_centered_sq p hp2 n t z]
      have hξ_asm : ∀ s k, AEStronglyMeasurable
          (fun ω => (gwOffspring (n, s, k) ω t : ℝ) - M s t) P := fun s k =>
        (measurable_comp_at (g := fun m : ℕ => (m : ℝ) - M s t)
          (f := fun ω => gwOffspring (n, s, k) ω t)
          Measurable.of_discrete
          ((measurable_pi_apply t).comp (measurable_gwOffspring (n, s, k)))).aestronglyMeasurable
      have hsub2 : ∀ s k, Integrable (fun ω =>
          ((gwOffspring (n, s, k) ω t : ℝ) - M s t) ^ 2) P := fun s k => by
        have hlaw := hasLaw_gwOffspring p n s k
        have hc : Integrable (fun c : T → ℕ => ((c t : ℝ) - M s t) ^ 2) (p s).toMeasure :=
          integrable_sub_sq Measurable.of_discrete.aestronglyMeasurable aestronglyMeasurable_const
            (hp2 s t) (integrable_const _)
        exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
          (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hc)
      have hint_sum : Integrable (fun ω =>
          (∑ s, ∑ k ∈ range (z s), ((gwOffspring (n, s, k) ω t : ℝ) - M s t)) ^ 2) P :=
        integrable_finset_sum_sq univ
          (fun s _ => (range (z s)).aestronglyMeasurable_fun_sum fun k _ => hξ_asm s k)
          (fun s _ => integrable_finset_sum_sq (range (z s))
            (fun k _ => hξ_asm s k) (fun k _ => hsub2 s k))
      exact (ofReal_integral_eq_lintegral_ofReal hint_sum
        (ae_of_all _ fun _ => sq_nonneg _)).symm
    have hlint_eq := lintegral_gw_disintegrate p z₀ n H hH_meas
    simp_rw [hH_lint] at hlint_eq
    have hlin_int : Integrable (fun ω =>
        ∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure) P :=
      integrable_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _
    have hrhs_eq : ∫⁻ ω, ENNReal.ofReal
        (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure) ∂(gwMeasure p) =
        ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) *
          ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure) := by
      change ∫⁻ ω, ENNReal.ofReal _ ∂P = _
      rw [← ofReal_integral_eq_lintegral_ofReal hlin_int (ae_of_all _ fun ω =>
        sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _))]
      rw [integral_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _]
      congr 1
      exact sum_congr rfl fun s _ => integral_mul_const _ _
    rw [hrhs_eq] at hlint_eq
    have hZr_meas : ∀ k u, Measurable (fun ω => (gwZ z₀ k ω u : ℝ)) := fun k u =>
      measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
        ((hgw.adapted k u).mono ((gwFiltration T).le k) le_rfl)
    have hmeas_diff : AEStronglyMeasurable (fun ω =>
        ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2) P :=
      (((hZr_meas (n + 1) t).sub
        (Finset.measurable_sum univ fun s _ => (hZr_meas n s).mul_const _)).pow_const 2)
        |>.aestronglyMeasurable
    have hint_diff : Integrable (fun ω =>
        ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2) P := by
      refine ⟨hmeas_diff, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
      have he : (fun ω => ENNReal.ofReal
          (((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2)) =
          fun ω => H (gwZ z₀ n ω) ω := by
        ext ω; dsimp only [H]; rw [hstep_diff]
      rw [he, hlint_eq]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint_diff, ?_⟩
    have hval : ∫ ω, ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2 ∂P =
        ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) *
          ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => sq_nonneg _)
      have h2 : ∫⁻ ω, ENNReal.ofReal
          (((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2) ∂P =
          ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) :=
        lintegral_congr fun ω => by dsimp only [H]; rw [hstep_diff]
      rw [h2, hlint_eq] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
        (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _))).1 h1
    rw [hval, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_comm (offspringVarBound p)]
    refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => Nat.cast_nonneg _)
    have hv_s : ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure ≤
        ∑ t', ∫ c, ((c t' : ℝ) - M s t') ^ 2 ∂(p s).toMeasure :=
      single_le_sum (f := fun t' => ∫ c, ((c t' : ℝ) - M s t') ^ 2 ∂(p s).toMeasure)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_univ t)
    exact hv_s.trans (single_le_sum
      (f := fun s' => ∑ t', ∫ c, ((c t' : ℝ) - M s' t') ^ 2 ∂(p s').toMeasure)
      (fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_univ s))
  have hsq_all : ∀ n t, Integrable (fun ω => (gwZ z₀ n ω t : ℝ) ^ 2) P := by
    intro n
    induction n with
    | zero => intro t; exact integrable_const ((z₀ t : ℝ) ^ 2)
    | succ n ih =>
      intro t
      have hZr_meas : ∀ k u, Measurable (fun ω => (gwZ z₀ k ω u : ℝ)) := fun k u =>
        measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
          ((hgw.adapted k u).mono ((gwFiltration T).le k) le_rfl)
      have hlin_sq : Integrable (fun ω => (∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2) P :=
        integrable_finset_sum_sq univ
          (fun s _ => ((hZr_meas n s).mul_const _).aestronglyMeasurable)
          (fun s _ => by
            have : (fun ω => ((gwZ z₀ n ω s : ℝ) * M s t) ^ 2) =
                fun ω => (M s t) ^ 2 * (gwZ z₀ n ω s : ℝ) ^ 2 := by ext ω; ring
            rw [this]; exact (ih s).const_mul _)
      have hadd := integrable_add_sq
        (((hZr_meas (n + 1) t).sub
          (Finset.measurable_sum univ fun s _ => (hZr_meas n s).mul_const _))
          |>.aestronglyMeasurable)
        ((Finset.measurable_sum univ fun s _ => (hZr_meas n s).mul_const _)
          |>.aestronglyMeasurable)
        (hdiff_sq_int_and_le n t).1 hlin_sq
      simpa [sub_add_cancel] using hadd
  exact
    { toMultitypeGW := hgw
      σSq_nonneg := offspringVarBound_nonneg p
      sq_integrable := hsq_all
      step_sq_le := fun n t => (hdiff_sq_int_and_le n t).2 }

end CanonicalInstances

/-! #### General `MultitypeGW` Consequences: Mean Evolution & Subcritical Extinction -/

namespace MultitypeGW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ}

omit [DecidableEq T] in
theorem integral_succ (hZ : MultitypeGW T Z ℱ P M) (n : ℕ) (t : T) :
    ∫ ω, (Z (n + 1) ω t : ℝ) ∂P = ∑ s, (∫ ω, (Z n ω s : ℝ) ∂P) * M s t := by
  rw [← integral_condExp (ℱ.le n), integral_congr_ae (hZ.condExp_succ n t),
    integral_finsetSum _ fun s _ => (hZ.integrable n s).mul_const _]
  exact sum_congr rfl fun s _ => integral_mul_const _ _

/-- **Unconditional mean evolution**: `(fun t => E[Z n t]) = (fun s => E[Z 0 s]) ᵥ* M ^ n`. -/
theorem integral_Z_eq_vecMul (hZ : MultitypeGW T Z ℱ P M) (n : ℕ) :
    (fun t => ∫ ω, (Z n ω t : ℝ) ∂P) = (fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ᵥ* M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext t
    rw [hZ.integral_succ n t, pow_succ, ← vecMul_vecMul, ← ih]
    rfl

/-- **Direct bridge to `CosmologicalSelection.genR`**: when `M = meanMatrix N Q`, the expected
type vector at generation `n` equals `genR N Q (E[Z 0]) n`. -/
theorem integral_Z_eq_genR {N : T → ℝ} {Q : T → T → ℝ}
    (hZ : MultitypeGW T Z ℱ P (meanMatrix N Q)) (n : ℕ) :
    (fun t => ∫ ω, (Z n ω t : ℝ) ∂P) = genR N Q (fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) n := by
  rw [hZ.integral_Z_eq_vecMul, genR_eq_vecMul]

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem zero_absorbing_le (hZ : MultitypeGW T Z ℱ P M) {m n : ℕ} (hmn : m ≤ n) {ω : Ω}
    (h0 : Z m ω = 0) : Z n ω = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact h0
  | succ k _ ih => exact hZ.zero_absorbing k ω ih

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem measurable_Z_real (hZ : MultitypeGW T Z ℱ P M) (n : ℕ) (t : T) :
    Measurable (fun ω => (Z n ω t : ℝ)) :=
  measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
    ((hZ.adapted n t).mono (ℱ.le n) le_rfl)

/-- **Subcritical first-moment tail bound**: if `M` has Perron triple `(r, v, w)`, then
`P.real {ω | Z n ω ≠ 0} ≤ ((E[Z 0] ⬝ᵥ v) / min v) * r ^ n`. -/
theorem measureReal_ne_zero_le [Nonempty T] (hZ : MultitypeGW T Z ℱ P M)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (n : ℕ) :
    P.real {ω | Z n ω ≠ 0} ≤
      (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) * r ^ n := by
  set vmin := univ.inf' univ_nonempty v
  have hvmin : 0 < vmin := (lt_inf'_iff _).2 fun t _ => htr.right_pos t
  set S : Set Ω := {ω | Z n ω ≠ 0}
  have hS : MeasurableSet S := by
    have : S = (⋂ t : T, {ω | Z n ω t = 0})ᶜ := by
      ext ω; simp [S, funext_iff]
    rw [this]
    exact (MeasurableSet.iInter fun t =>
      ((hZ.adapted n t).mono (ℱ.le n) le_rfl) (measurableSet_singleton 0)).compl
  have hind_le : ∀ ω, vmin * S.indicator (1 : Ω → ℝ) ω ≤ ∑ t, (Z n ω t : ℝ) * v t := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [hω, Set.indicator_of_mem, Pi.one_apply, mul_one]
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, Z n ω t₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hω (funext hall)
      have h1 : 1 ≤ (Z n ω t₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht₀
      calc vmin ≤ 1 * v t₀ := by rw [one_mul]; exact inf'_le v (mem_univ t₀)
        _ ≤ (Z n ω t₀ : ℝ) * v t₀ := mul_le_mul_of_nonneg_right h1 (htr.right_pos t₀).le
        _ ≤ ∑ t, (Z n ω t : ℝ) * v t :=
            single_le_sum (fun t _ => mul_nonneg (Nat.cast_nonneg _) (htr.right_pos t).le)
              (mem_univ t₀)
    · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
      exact sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (htr.right_pos t).le
  have hint_le : vmin * P.real S ≤ ∫ ω, (∑ t, (Z n ω t : ℝ) * v t) ∂P := by
    calc vmin * P.real S
        = ∫ ω, vmin * S.indicator (1 : Ω → ℝ) ω ∂P := by
            rw [integral_const_mul, integral_indicator_one hS]
      _ ≤ ∫ ω, (∑ t, (Z n ω t : ℝ) * v t) ∂P :=
          integral_mono (((integrable_const (1 : ℝ)).indicator hS).const_mul vmin)
            (integrable_finsetSum _ fun t _ => (hZ.integrable n t).mul_const _) hind_le
  have hexp : ∫ ω, (∑ t, (Z n ω t : ℝ) * v t) ∂P =
      ((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) * r ^ n := by
    rw [integral_finsetSum _ fun t _ => (hZ.integrable n t).mul_const _]
    have : ∑ t, ∫ ω, (Z n ω t : ℝ) * v t ∂P = (fun t => ∫ ω, (Z n ω t : ℝ) ∂P) ⬝ᵥ v := by
      simp only [dotProduct]; exact sum_congr rfl fun t _ => integral_mul_const _ _
    rw [this, hZ.integral_Z_eq_vecMul, ← dotProduct_mulVec,
      pow_mulVec_eq_of_mulVec_eq htr.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hexp] at hint_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hvmin, mul_comm]
  exact hint_le

/-- **Subcritical almost-sure extinction (`r < 1`)**: when the Perron root satisfies `r < 1`,
`Z n ω = 0` eventually for `P`-almost every `ω` (and `P {ω | ∃ n, Z n ω = 0} = 1`). -/
theorem ae_eventually_zero_of_perronRoot_lt_one [Nonempty T] (hZ : MultitypeGW T Z ℱ P M)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr1 : r < 1) :
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω = 0) ∧ P {ω | ∃ n, Z n ω = 0} = 1 := by
  set E : ℕ → Set Ω := fun n => {ω | Z n ω = 0}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n => by
    have : E n = ⋂ t : T, {ω | Z n ω t = 0} := by ext ω; simp [E, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun t =>
      ((hZ.adapted n t).mono (ℱ.le n) le_rfl) (measurableSet_singleton 0)
  have hmono : Monotone E := fun m n hmn ω hω => hZ.zero_absorbing_le hmn hω
  have hcompl_zero : Tendsto (fun n => P.real (E n)ᶜ) atTop (𝓝 0) := by
    have htop : Tendsto (fun n =>
        (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) * r ^ n)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one htr.pos.le hr1).const_mul _
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => hZ.measureReal_ne_zero_le htr n)
      htop
  have hE_one : Tendsto (fun n => P.real (E n)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n => 1 - P.real (E n)ᶜ) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hcompl_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun n => ?_
    rw [measureReal_compl (hE_meas n), probReal_univ]
    ring
  have hunion_lim : Tendsto (fun n => P.real (E n)) atTop (𝓝 (P.real (⋃ n, E n))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop hmono)
  have hunion_real : P.real (⋃ n, E n) = 1 := tendsto_nhds_unique hunion_lim hE_one
  have hunion_one : P (⋃ n, E n) = 1 := by
    rw [measureReal_def] at hunion_real
    exact (ENNReal.toReal_eq_one_iff _).1 hunion_real
  have hex : {ω | ∃ n, Z n ω = 0} = ⋃ n, E n := by ext ω; simp [E]
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ n, Z n ω = 0} := by
    rw [ae_iff]
    change P ({ω | ∃ n, Z n ω = 0}ᶜ) = 0
    rw [prob_compl_eq_zero_iff (hex ▸ MeasurableSet.iUnion hE_meas)]
    exact hex ▸ hunion_one
  refine ⟨hae.mono fun ω ⟨n, hn⟩ => ?_, hex ▸ hunion_one⟩
  exact eventually_atTop.2 ⟨n, fun m hmn => hZ.zero_absorbing_le hmn hn⟩

end MultitypeGW

/-- **Subcritical extinction fixed point (`r < 1` ⇒ `extinctProb p = 1`)**: when `offspringMean p`
has Perron root `r < 1`, the multitype extinction vector is identically `1`. -/
theorem extinctProb_eq_one_of_perronRoot_lt_one [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp1 : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr1 : r < 1) :
    extinctProb p = fun _ => 1 := by
  funext s
  rw [← gwMeasure_eventually_eq_zero p s, measureReal_def]
  rw [((canonical_multitypeGW hp1 (Pi.single s 1)).ae_eventually_zero_of_perronRoot_lt_one
    htr hr1).2]
  simp

/-! ### Section 4: The Perron martingale & $L^2$ multitype Kesten–Stigum theorem -/

/-- **The Perron martingale**: `W n ω = (∑ t, Z n ω t * v t) / r ^ n`. -/
noncomputable def perronMartingale {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (r : ℝ) (v : T → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ t, (Z n ω t : ℝ) * v t) / r ^ n

/-- Almost-sure limit `W_∞ = ℱ.limitProcess (perronMartingale Z r v) P`. -/
noncomputable def perronLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] (Z : ℕ → Ω → T → ℕ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (r : ℝ) (v : T → ℝ) : Ω → ℝ :=
  ℱ.limitProcess (perronMartingale Z r v) P

namespace MultitypeGW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ}

omit [DecidableEq T] mΩ [IsProbabilityMeasure P] in
theorem perronMartingale_nonneg (Z : ℕ → Ω → T → ℕ) {r : ℝ} {v : T → ℝ}
    (hr : 0 < r) (hv : ∀ t, 0 < v t) (n : ℕ) (ω : Ω) :
    0 ≤ perronMartingale Z r v n ω :=
  div_nonneg (sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hv t).le) (pow_nonneg hr.le n)

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem stronglyAdapted_perronMartingale (hZ : MultitypeGW T Z ℱ P M) (r : ℝ) (v : T → ℝ) :
    StronglyAdapted ℱ (perronMartingale Z r v) := fun n =>
  (measurable_comp_at ((measurable_id (α := ℝ)).div_const (r ^ n)) <|
    Finset.measurable_sum univ fun t _ =>
      measurable_comp_at (Measurable.of_discrete : Measurable fun k : ℕ => (k : ℝ) * v t)
        (hZ.adapted n t)).stronglyMeasurable

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem integrable_perronMartingale (hZ : MultitypeGW T Z ℱ P M) (r : ℝ) (v : T → ℝ) (n : ℕ) :
    Integrable (perronMartingale Z r v n) P :=
  (integrable_finsetSum _ fun t _ => (hZ.integrable n t).mul_const (v t)).div_const (r ^ n)

omit [DecidableEq T] in
/-- **`perronMartingale Z r v` is a martingale** with respect to `(ℱ, P)`. -/
theorem martingale_perronMartingale (hZ : MultitypeGW T Z ℱ P M) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) :
    Martingale (perronMartingale Z r v) ℱ P := by
  refine martingale_nat (hZ.stronglyAdapted_perronMartingale r v)
    (hZ.integrable_perronMartingale r v) fun n => ?_
  have hsum_ce : P[fun ω => ∑ t, (Z (n + 1) ω t : ℝ) * v t | ℱ n] =ᵐ[P]
      fun ω => r * ∑ s, (Z n ω s : ℝ) * v s := by
    have hfn : (fun ω => ∑ t, (Z (n + 1) ω t : ℝ) * v t) =
        ∑ t ∈ univ, fun ω => (Z (n + 1) ω t : ℝ) * v t := by
      ext ω; simp
    have h1 := condExp_finsetSum (s := univ) (f := fun t ω => (Z (n + 1) ω t : ℝ) * v t)
      (fun t _ => (hZ.integrable (n + 1) t).mul_const (v t)) (ℱ n)
    rw [← hfn] at h1
    have h2 : ∀ t, P[fun ω => (Z (n + 1) ω t : ℝ) * v t | ℱ n] =ᵐ[P]
        fun ω => (∑ s, (Z n ω s : ℝ) * M s t) * v t := fun t => by
      have hm : (fun ω => (Z (n + 1) ω t : ℝ) * v t) = v t • fun ω => (Z (n + 1) ω t : ℝ) := by
        ext ω; simp [mul_comm]
      rw [hm]
      refine (condExp_smul (v t) _ _).trans ((hZ.condExp_succ n t).mono fun ω hω => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, hω, mul_comm]
    filter_upwards [h1, eventually_all.2 h2] with ω hω1 hω2
    rw [hω1]
    simp only [Finset.sum_apply, hω2, sum_mul]
    rw [Finset.sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hrv := congrFun htr.mulVec_eq s
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrv
    calc ∑ t, (Z n ω s : ℝ) * M s t * v t
        = (Z n ω s : ℝ) * ∑ t, M s t * v t := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = r * ((Z n ω s : ℝ) * v s) := by rw [hrv]; ring
  have hdiv : (perronMartingale Z r v (n + 1)) =
      (r ^ (n + 1))⁻¹ • fun ω => ∑ t, (Z (n + 1) ω t : ℝ) * v t := by
    ext ω; simp [perronMartingale, div_eq_inv_mul]
  rw [hdiv]
  symm
  refine (condExp_smul _ _ _).trans (hsum_ce.mono fun ω hω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, hω, perronMartingale, pow_succ', inv_mul_eq_div]
  exact mul_div_mul_left _ _ htr.pos.ne'

omit [DecidableEq T] in
theorem integral_perronMartingale_eq (hZ : MultitypeGW T Z ℱ P M) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (n : ℕ) :
    ∫ ω, perronMartingale Z r v n ω ∂P = ∫ ω, perronMartingale Z r v 0 ω ∂P := by
  have hm := hZ.martingale_perronMartingale htr
  simpa using (hm.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm

omit [DecidableEq T] in
/-- **Almost-sure convergence of `perronMartingale`** (`W_n → W_∞` a.s., valid for every `r > 0` by
nonnegativity and Doob's $L^1$ martingale convergence theorem). -/
theorem ae_tendsto_perronMartingale (hZ : MultitypeGW T Z ℱ P M) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) :
    ∀ᵐ ω ∂P, Tendsto (fun n => perronMartingale Z r v n ω) atTop
      (𝓝 (perronLimit Z ℱ P r v ω)) := by
  have hm := hZ.martingale_perronMartingale htr
  refine hm.submartingale.ae_tendsto_limitProcess ?_
  have hL1 : ∀ n, eLpNorm (perronMartingale Z r v n) 1 P =
      ENNReal.ofReal (∫ ω, perronMartingale Z r v 0 ω ∂P) := fun n => by
    have hint := hZ.integrable_perronMartingale r v n
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← hZ.integral_perronMartingale_eq htr n,
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ (perronMartingale_nonneg Z htr.pos htr.right_pos n))]
    congr with ω
    rw [← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (perronMartingale_nonneg Z htr.pos htr.right_pos n ω)]
  simp [hL1, ENNReal.ofReal_lt_top]

omit [DecidableEq T] in
theorem ae_nonneg_perronLimit (hZ : MultitypeGW T Z ℱ P M) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) :
    ∀ᵐ ω ∂P, 0 ≤ perronLimit Z ℱ P r v ω :=
  (hZ.ae_tendsto_perronMartingale htr).mono fun ω hω =>
    ge_of_tendsto' hω fun n => perronMartingale_nonneg Z htr.pos htr.right_pos n ω

omit [DecidableEq T] in
/-- Fatou integrability of `perronLimit` for any `MultitypeGW` (first moments alone!). -/
theorem integrable_perronLimit (hZ : MultitypeGW T Z ℱ P M) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) :
    Integrable (perronLimit Z ℱ P r v) P := by
  set W := perronMartingale Z r v
  set Wlim := perronLimit Z ℱ P r v
  have hmeas : AEStronglyMeasurable Wlim P :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hZ.ae_nonneg_perronLimit htr)]
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (W n ω)
  have hF_meas : ∀ n, AEMeasurable (F n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hZ.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.aemeasurable)
  have hF_lim : ∀ᵐ ω ∂P, liminf (fun n => F n ω) atTop = ENNReal.ofReal (Wlim ω) := by
    filter_upwards [hZ.ae_tendsto_perronMartingale htr] with ω hω
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq
  have hF_lint : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (∫ ω, W 0 ω ∂P) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ.integrable_perronMartingale r v n)
      (ae_of_all _ (perronMartingale_nonneg Z htr.pos htr.right_pos n)),
      hZ.integral_perronMartingale_eq htr n]
  calc ∫⁻ ω, ENNReal.ofReal (Wlim ω) ∂P
      = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P :=
        lintegral_congr_ae (hF_lim.mono fun _ h => h.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (∫ ω, W 0 ω ∂P) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hF_lint)
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Expected total population bound `∑ s, E[Z n s] ≤ C * r ^ n` for any `MultitypeGW`. -/
theorem sum_integral_Z_le [Nonempty T] (hZ : MultitypeGW T Z ℱ P M)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (n : ℕ) :
    ∑ s, ∫ ω, (Z n ω s : ℝ) ∂P ≤
      (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) * r ^ n := by
  set vmin := univ.inf' univ_nonempty v
  have hvmin : 0 < vmin := (lt_inf'_iff _).2 fun t _ => htr.right_pos t
  rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]
  have hexp : ∑ s, (∫ ω, (Z n ω s : ℝ) ∂P) * v s =
      ((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) * r ^ n := by
    change (fun s => ∫ ω, (Z n ω s : ℝ) ∂P) ⬝ᵥ v = _
    rw [hZ.integral_Z_eq_vecMul, ← dotProduct_mulVec,
      pow_mulVec_eq_of_mulVec_eq htr.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [← hexp, sum_mul]
  exact sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (inf'_le v (mem_univ s)) (integral_nonneg fun _ => Nat.cast_nonneg _)

/-- **Negative / sharpness test (`r < 1`)**: in the subcritical regime `0 < r < 1`, `W_n` is still
a martingale with constant expectation `E[W_n] = E[W_0]`, yet `W_∞ = 0` almost surely (and
`E[W_∞] = 0`), proving that `1 < r` is essential for non-degeneracy of `W_∞`! -/
theorem perronLimit_ae_eq_zero_of_lt_one [Nonempty T] (hZ : MultitypeGW T Z ℱ P M)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr1 : r < 1) :
    perronLimit Z ℱ P r v =ᵐ[P] 0 ∧ ∫ ω, perronLimit Z ℱ P r v ω ∂P = 0 := by
  have hae0 := (hZ.ae_eventually_zero_of_perronRoot_lt_one htr hr1).1
  have hlim := hZ.ae_tendsto_perronMartingale htr
  have hzero : perronLimit Z ℱ P r v =ᵐ[P] 0 := by
    filter_upwards [hae0, hlim] with ω hω0 hωlim
    have hev : ∀ᶠ n in atTop, perronMartingale Z r v n ω = 0 :=
      hω0.mono fun n hn => by simp [perronMartingale, hn]
    exact tendsto_nhds_unique hωlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  exact ⟨hzero, by rw [integral_congr_ae hzero]; simp⟩

end MultitypeGW

/-! #### Supercritical $L^2$ Martingale Convergence, Survival, & Kesten–Stigum -/

namespace BoundedVarianceGW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem sq_integrable_perronMartingale (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (r : ℝ) (v : T → ℝ) (n : ℕ) :
    Integrable (fun ω => (perronMartingale Z r v n ω) ^ 2) P := by
  have hsum : Integrable (fun ω => (∑ t, (Z n ω t : ℝ) * v t) ^ 2) P :=
    integrable_finset_sum_sq univ
      (fun t _ => ((hB.measurable_Z_real n t).mul_const (v t)).aestronglyMeasurable)
      (fun t _ => by
        have : (fun ω => ((Z n ω t : ℝ) * v t) ^ 2) = fun ω => (v t) ^ 2 * (Z n ω t : ℝ) ^ 2 := by
          ext ω; ring
        rw [this]; exact (hB.sq_integrable n t).const_mul _)
  have : (fun ω => (perronMartingale Z r v n ω) ^ 2) =
      fun ω => (r ^ n)⁻¹ ^ 2 * (∑ t, (Z n ω t : ℝ) * v t) ^ 2 := by
    ext ω; simp [perronMartingale, div_eq_inv_mul, mul_pow]
  rw [this]
  exact hsum.const_mul _

/-- Expected total population bound `∑ s, E[Z n s] ≤ C * r ^ n` from Perron eigenvector `v > 0`. -/
theorem sum_integral_Z_le [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (n : ℕ) :
    ∑ s, ∫ ω, (Z n ω s : ℝ) ∂P ≤
      (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) * r ^ n := by
  set vmin := univ.inf' univ_nonempty v
  have hvmin : 0 < vmin := (lt_inf'_iff _).2 fun t _ => htr.right_pos t
  rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]
  have hexp : ∑ s, (∫ ω, (Z n ω s : ℝ) ∂P) * v s =
      ((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) * r ^ n := by
    change (fun s => ∫ ω, (Z n ω s : ℝ) ∂P) ⬝ᵥ v = _
    rw [hB.integral_Z_eq_vecMul, ← dotProduct_mulVec,
      pow_mulVec_eq_of_mulVec_eq htr.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [← hexp, sum_mul]
  exact sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (inf'_le v (mem_univ s)) (integral_nonneg fun _ => Nat.cast_nonneg _)

/-- **Geometric $L^2$ decay of Perron martingale increments**:
`E[(W_{n+1} - W_n)²] ≤ K * (r⁻¹) ^ n`. -/
theorem increment_sq_le [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (n : ℕ) :
    ∫ ω, (perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω) ^ 2 ∂P ≤
      ((Fintype.card T : ℝ) * (∑ t, (v t) ^ 2) * σSq *
        (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
        (r⁻¹) ^ n := by
  have hdiff : ∀ ω, perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω =
      (∑ t, v t * ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t)) / r ^ (n + 1) := by
    intro ω
    have hrv : ∑ t, (∑ s, (Z n ω s : ℝ) * M s t) * v t = r * ∑ s, (Z n ω s : ℝ) * v s := by
      simp only [sum_mul]
      rw [Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hs := congrFun htr.mulVec_eq s
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hs
      calc ∑ t, (Z n ω s : ℝ) * M s t * v t
          = (Z n ω s : ℝ) * ∑ t, M s t * v t := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = r * ((Z n ω s : ℝ) * v s) := by rw [hs]; ring
    simp only [perronMartingale, mul_sub, sum_sub_distrib]
    have h1 : ∑ t, v t * (Z (n + 1) ω t : ℝ) = ∑ t, (Z (n + 1) ω t : ℝ) * v t :=
      sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : ∑ t, v t * ∑ s, (Z n ω s : ℝ) * M s t = r * ∑ s, (Z n ω s : ℝ) * v s := by
      rw [← hrv]; exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2, sub_div, pow_succ', mul_div_mul_left _ _ htr.pos.ne']
  have hcs : ∀ ω, (perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω) ^ 2 ≤
      ((∑ t, (v t) ^ 2) / (r ^ (n + 1)) ^ 2) *
        ∑ t, ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2 := by
    intro ω
    rw [hdiff ω, div_pow]
    have h1 := sum_mul_sq_le_sq_mul_sq univ v
      (fun t => (Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t)
    calc (∑ t, v t * ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t)) ^ 2 / (r ^ (n + 1)) ^ 2
        ≤ ((∑ t, (v t) ^ 2) * ∑ t, ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2) /
            (r ^ (n + 1)) ^ 2 :=
          div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  have hint_lhs : Integrable (fun ω =>
      (perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω) ^ 2) P :=
    integrable_sub_sq
      (((hB.stronglyAdapted_perronMartingale r v (n + 1)).mono (ℱ.le _)
        ).aestronglyMeasurable)
      (((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).aestronglyMeasurable)
      (hB.sq_integrable_perronMartingale r v (n + 1))
      (hB.sq_integrable_perronMartingale r v n)
  have hint_term : ∀ t, Integrable (fun ω =>
      ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2) P := fun t =>
    integrable_sub_sq (hB.measurable_Z_real (n + 1) t).aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum univ fun s _ =>
        ((hB.measurable_Z_real n s).mul_const _).aestronglyMeasurable)
      (hB.sq_integrable (n + 1) t)
      (integrable_finset_sum_sq univ
        (fun s _ => ((hB.measurable_Z_real n s).mul_const _).aestronglyMeasurable)
        (fun s _ => by
          have : (fun ω => ((Z n ω s : ℝ) * M s t) ^ 2) =
              fun ω => (M s t) ^ 2 * (Z n ω s : ℝ) ^ 2 := by ext ω; ring
          rw [this]; exact (hB.sq_integrable n s).const_mul _))
  have hint_rhs : Integrable (fun ω =>
      ((∑ t, (v t) ^ 2) / (r ^ (n + 1)) ^ 2) *
        ∑ t, ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2) P :=
    (integrable_finsetSum _ fun t _ => hint_term t).const_mul _
  have h1 := integral_mono hint_lhs hint_rhs hcs
  rw [integral_const_mul, integral_finsetSum _ fun t _ => hint_term t] at h1
  have h2 : ∑ t, ∫ ω, ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) ^ 2 ∂P ≤
      (Fintype.card T : ℝ) * (σSq * ∑ s, ∫ ω, (Z n ω s : ℝ) ∂P) := by
    simpa using sum_le_card_nsmul univ _ _ fun t _ => hB.step_sq_le n t
  have h3 := hB.sum_integral_Z_le htr n
  have hv2_nn : 0 ≤ (∑ t, (v t) ^ 2) / (r ^ (n + 1)) ^ 2 :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hr0 : r ≠ 0 := htr.pos.ne'
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0
  calc ∫ ω, (perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω) ^ 2 ∂P
      ≤ ((∑ t, (v t) ^ 2) / (r ^ (n + 1)) ^ 2) *
          ((Fintype.card T : ℝ) * (σSq * ∑ s, ∫ ω, (Z n ω s : ℝ) ∂P)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hv2_nn)
    _ ≤ ((∑ t, (v t) ^ 2) / (r ^ (n + 1)) ^ 2) *
          ((Fintype.card T : ℝ) *
            (σSq * ((((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) * r ^ n))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB.σSq_nonneg)
            (Nat.cast_nonneg _)) hv2_nn
    _ = ((Fintype.card T : ℝ) * (∑ t, (v t) ^ 2) * σSq *
          (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
          (r⁻¹) ^ n := by
        rw [inv_pow, pow_succ]
        field_simp [hr0, hrn]
        ring

theorem summable_increment_sq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    Summable fun n : ℕ =>
      ∫ ω, (perronMartingale Z r v (n + 1) ω - perronMartingale Z r v n ω) ^ 2 ∂P := by
  have hgeom : Summable fun n : ℕ =>
      ((Fintype.card T : ℝ) * (∑ t, (v t) ^ 2) * σSq *
        (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
        (r⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.2 htr.pos.le) (inv_lt_one_of_one_lt₀ hr)).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hB.increment_sq_le htr) hgeom

omit [DecidableEq T] in
/-- **Pythagorean $L^2$ orthogonality of Perron martingale increments**: for `n ≤ m`,
`E[(W_m - W_n)²] = ∑ k ∈ Ico n m, E[(W_{k+1} - W_k)²]`. -/
theorem integral_sub_sq_eq_sum_Ico (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) {n m : ℕ} (hnm : n ≤ m) :
    ∫ ω, (perronMartingale Z r v m ω - perronMartingale Z r v n ω) ^ 2 ∂P =
      ∑ k ∈ Finset.Ico n m,
        ∫ ω, (perronMartingale Z r v (k + 1) ω - perronMartingale Z r v k ω) ^ 2 ∂P := by
  have hm_mart := hB.martingale_perronMartingale htr
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    set W := perronMartingale Z r v
    let g : Ω → ℝ := fun ω => W k ω - W n ω
    let d : Ω → ℝ := fun ω => W (k + 1) ω - W k ω
    have hg_sm : StronglyMeasurable[ℱ k] g :=
      (hm_mart.stronglyAdapted k).sub ((hm_mart.stronglyAdapted n).mono (ℱ.mono hik))
    have hg_asm : AEStronglyMeasurable g P := (hg_sm.mono (ℱ.le k)).aestronglyMeasurable
    have hd_asm : AEStronglyMeasurable d P :=
      (((hm_mart.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hm_mart.stronglyAdapted k).mono (ℱ.le k))).aestronglyMeasurable
    have hg_sq : Integrable (fun ω => (g ω) ^ 2) P :=
      integrable_sub_sq ((hm_mart.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable
        ((hm_mart.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
        (hB.sq_integrable_perronMartingale r v k)
        (hB.sq_integrable_perronMartingale r v n)
    have hd_sq : Integrable (fun ω => (d ω) ^ 2) P :=
      integrable_sub_sq ((hm_mart.stronglyAdapted (k + 1)).mono (ℱ.le _)).aestronglyMeasurable
        ((hm_mart.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable
        (hB.sq_integrable_perronMartingale r v (k + 1))
        (hB.sq_integrable_perronMartingale r v k)
    have hgd_int : Integrable (g * d) P :=
      integrable_mul_of_sq_integrable hg_asm hd_asm hg_sq hd_sq
    have hd_int : Integrable d P :=
      (hB.integrable_perronMartingale r v (k + 1)).sub (hB.integrable_perronMartingale r v k)
    have hce_d : P[d | ℱ k] =ᵐ[P] 0 := by
      have h1 := condExp_sub (hB.integrable_perronMartingale r v (k + 1))
        (hB.integrable_perronMartingale r v k) (ℱ k)
      have h2 := hm_mart.2 k (k + 1) (Nat.le_succ k)
      have h3 := condExp_of_stronglyMeasurable (ℱ.le k) (hm_mart.stronglyAdapted k)
        (hB.integrable_perronMartingale r v k)
      filter_upwards [h1, h2] with ω hω1 hω2
      change P[W (k + 1) - W k | ℱ k] ω = 0
      rw [hω1, Pi.sub_apply, hω2, h3, sub_self]
    have hce_gd : P[g * d | ℱ k] =ᵐ[P] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hg_sm hgd_int hd_int).trans ?_
      filter_upwards [hce_d] with ω hω
      simp [hω]
    have hcross : ∫ ω, g ω * d ω ∂P = 0 := by
      change ∫ ω, (g * d) ω ∂P = 0
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce_gd]
      simp
    have hexp : ∀ ω, (W (k + 1) ω - W n ω) ^ 2 = ((g ω) ^ 2 + 2 * (g ω * d ω)) + (d ω) ^ 2 :=
      fun _ => by simp only [g, d]; ring
    have h2_int : Integrable (fun ω => 2 * (g ω * d ω)) P := hgd_int.const_mul 2
    have h12_int : Integrable (fun ω => (g ω) ^ 2 + 2 * (g ω * d ω)) P := hg_sq.add h2_int
    simp_rw [hexp]
    rw [integral_add h12_int hd_sq,
      integral_add hg_sq h2_int, integral_const_mul, hcross, mul_zero, add_zero,
      Finset.sum_Ico_succ_top hik, ← ih]

/-- Fatou $L^2$ tail bound for `W_∞ - W_n` under `1 < r`. -/
theorem sq_integrable_and_tail_le [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) (n : ℕ) :
    Integrable (fun ω => (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2) P ∧
      ∫ ω, (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2 ∂P ≤
        ∑' j : ℕ, ∫ ω,
          (perronMartingale Z r v (j + n + 1) ω - perronMartingale Z r v (j + n) ω) ^ 2 ∂P := by
  set W := perronMartingale Z r v
  set Wlim := perronLimit Z ℱ P r v
  set a : ℕ → ℝ := fun k => ∫ ω, (W (k + 1) ω - W k ω) ^ 2 ∂P
  have ha_nn : ∀ k, 0 ≤ a k := fun k => integral_nonneg fun _ => sq_nonneg _
  have ha_sum : Summable a := hB.summable_increment_sq htr hr
  have ha_shift : Summable (fun j => a (j + n)) := (summable_nat_add_iff n).2 ha_sum
  have hW_ae := hB.ae_tendsto_perronMartingale htr
  have hWlim_meas : AEStronglyMeasurable Wlim P :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable
  have hdiff_meas : AEStronglyMeasurable (fun ω => (W n ω - Wlim ω) ^ 2) P :=
    ((((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).aestronglyMeasurable).sub
      hWlim_meas).pow 2
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal ((W (m + n) ω - W n ω) ^ 2)
  have hF_meas : ∀ m, AEMeasurable (F m) P := fun m =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((((hB.stronglyAdapted_perronMartingale r v (m + n)).mono (ℱ.le _)).measurable.sub
        ((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable).pow_const 2)
        |>.aemeasurable)
  have hF_lim : ∀ᵐ ω ∂P, liminf (fun m => F m ω) atTop =
      ENNReal.ofReal ((W n ω - Wlim ω) ^ 2) := by
    filter_upwards [hW_ae] with ω hω
    have ht : Tendsto (fun m => F m ω) atTop (𝓝 (ENNReal.ofReal ((Wlim ω - W n ω) ^ 2))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact (((hω.comp (tendsto_add_atTop_nat n)).sub tendsto_const_nhds).pow 2)
    have hsq_symm : (Wlim ω - W n ω) ^ 2 = (W n ω - Wlim ω) ^ 2 := by ring
    rw [hsq_symm] at ht
    exact ht.liminf_eq
  have hF_lint : ∀ m, ∫⁻ ω, F m ω ∂P ≤ ENNReal.ofReal (∑' j, a (j + n)) := fun m => by
    have hint_m : Integrable (fun ω => (W (m + n) ω - W n ω) ^ 2) P :=
      integrable_sub_sq
        (((hB.stronglyAdapted_perronMartingale r v (m + n)).mono (ℱ.le _)).aestronglyMeasurable)
        (((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).aestronglyMeasurable)
        (hB.sq_integrable_perronMartingale r v (m + n))
        (hB.sq_integrable_perronMartingale r v n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun _ => sq_nonneg _),
      hB.integral_sub_sq_eq_sum_Ico htr (Nat.le_add_left n m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrew : ∑ k ∈ Finset.Ico n (m + n), a k = ∑ j ∈ range m, a (j + n) := by
      have : m + n = n + m := Nat.add_comm m n
      rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun j _ => congrArg a (Nat.add_comm n j)
    rw [hrew]
    exact ha_shift.sum_le_tsum (range m) (fun j _ => ha_nn (j + n))
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((W n ω - Wlim ω) ^ 2) ∂P ≤
      ENNReal.ofReal (∑' j, a (j + n)) := by
    calc ∫⁻ ω, ENNReal.ofReal ((W n ω - Wlim ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun m => F m ω) atTop ∂P :=
          lintegral_congr_ae (hF_lim.mono fun _ h => h.symm)
      _ ≤ liminf (fun m => ∫⁻ ω, F m ω ∂P) atTop := lintegral_liminf_le' hF_meas
      _ ≤ ENNReal.ofReal (∑' j, a (j + n)) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall hF_lint)
  have hint_lim : Integrable (fun ω => (W n ω - Wlim ω) ^ 2) P := by
    refine ⟨hdiff_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint_lim, ?_⟩
  have hreal := ofReal_integral_eq_lintegral_ofReal hint_lim (ae_of_all _ fun _ => sq_nonneg _)
  rw [← hreal] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j => ha_nn (j + n))).1 hfatou

/-- **`W_∞` is square-integrable and integrable** when `1 < r`. -/
theorem sq_integrable_perronLimit [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    Integrable (fun ω => (perronLimit Z ℱ P r v ω) ^ 2) P ∧
      Integrable (perronLimit Z ℱ P r v) P := by
  have h0 := (hB.sq_integrable_and_tail_le htr hr 0).1
  have hWlim_meas : AEStronglyMeasurable (perronLimit Z ℱ P r v) P :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable
  have hW0_meas : AEStronglyMeasurable (perronMartingale Z r v 0) P :=
    ((hB.stronglyAdapted_perronMartingale r v 0).mono (ℱ.le 0)).aestronglyMeasurable
  have hsub := integrable_sub_sq hW0_meas
    (hW0_meas.sub hWlim_meas) (hB.sq_integrable_perronMartingale r v 0) h0
  have hsq : Integrable (fun ω => (perronLimit Z ℱ P r v ω) ^ 2) P := by
    simpa [sub_sub_cancel] using hsub
  exact ⟨hsq, integrable_of_sq_integrable hWlim_meas hsq⟩

/-- **$L^2$ convergence of the Perron martingale (`1 < r`)**:
`∫ ω, (W n ω - W_∞ ω)² ∂P → 0` as `n → ∞`. -/
theorem tendsto_l2_perronMartingale [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    Tendsto (fun n => ∫ ω, (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have htail := _root_.tendsto_sum_nat_add fun k =>
    ∫ ω, (perronMartingale Z r v (k + 1) ω - perronMartingale Z r v k ω) ^ 2 ∂P
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => (hB.sq_integrable_and_tail_le htr hr n).2) htail

/-- **Expectation preservation (`E[W_∞] = E[W_0]`)** under `1 < r` and bounded variance. -/
theorem integral_perronLimit_eq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    ∫ ω, perronLimit Z ℱ P r v ω ∂P = ∫ ω, perronMartingale Z r v 0 ω ∂P := by
  set W := perronMartingale Z r v
  set Wlim := perronLimit Z ℱ P r v
  have hlim_int := (hB.sq_integrable_perronLimit htr hr).2
  have hsq_tend := hB.tendsto_l2_perronMartingale htr hr
  have hdiff_zero : Tendsto (fun n => (∫ ω, W n ω ∂P - ∫ ω, Wlim ω ∂P) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hsq_tend
    rw [← integral_sub (hB.integrable_perronMartingale r v n) hlim_int]
    exact sq_integral_le_integral_sq
      ((hB.integrable_perronMartingale r v n).sub hlim_int)
      (hB.sq_integrable_and_tail_le htr hr n).1
  have hconst : ∀ n, (∫ ω, W n ω ∂P - ∫ ω, Wlim ω ∂P) ^ 2 =
      (∫ ω, W 0 ω ∂P - ∫ ω, Wlim ω ∂P) ^ 2 :=
    fun n => by rw [hB.integral_perronMartingale_eq htr n]
  have h0 : (∫ ω, W 0 ω ∂P - ∫ ω, Wlim ω ∂P) ^ 2 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hconst n).symm) hdiff_zero
  linarith [sq_eq_zero_iff.1 h0]

/-- **Non-degeneracy of `W_∞` via Paley–Zygmund**: whenever `0 < E[W_0]`,
`P.real {ω | 0 < W_∞ ω} ≥ (E[W_0])² / E[W_∞²] > 0`. -/
theorem measureReal_perronLimit_pos_ge [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (hW0 : 0 < ∫ ω, perronMartingale Z r v 0 ω ∂P) :
    0 < (∫ ω, perronMartingale Z r v 0 ω ∂P) ^ 2 /
        (∫ ω, (perronLimit Z ℱ P r v ω) ^ 2 ∂P) ∧
      (∫ ω, perronMartingale Z r v 0 ω ∂P) ^ 2 /
        (∫ ω, (perronLimit Z ℱ P r v ω) ^ 2 ∂P) ≤
        P.real {ω | 0 < perronLimit Z ℱ P r v ω} := by
  set Wlim := perronLimit Z ℱ P r v
  -- Replace `Wlim` by `max Wlim 0` pointwise to satisfy `∀ ω, 0 ≤ g ω` without changing a.e.
  let g : Ω → ℝ := fun ω => max (Wlim ω) 0
  have hg_meas : Measurable g :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).measurable.max measurable_const
  have hg_ae : g =ᵐ[P] Wlim :=
    (hB.ae_nonneg_perronLimit htr).mono fun ω hω => max_eq_left hω
  have hg_sq_ae : (fun ω => (g ω) ^ 2) =ᵐ[P] fun ω => (Wlim ω) ^ 2 :=
    hg_ae.mono fun ω hω => by dsimp only; rw [hω]
  obtain ⟨hsq_lim, hint_lim⟩ := hB.sq_integrable_perronLimit htr hr
  have hg_int : Integrable g P := hint_lim.congr hg_ae.symm
  have hg_sq_int : Integrable (fun ω => (g ω) ^ 2) P := hsq_lim.congr hg_sq_ae.symm
  have hg_mean : ∫ ω, g ω ∂P = ∫ ω, perronMartingale Z r v 0 ω ∂P := by
    rw [integral_congr_ae hg_ae, hB.integral_perronLimit_eq htr hr]
  have hg_sq_mean : ∫ ω, (g ω) ^ 2 ∂P = ∫ ω, (Wlim ω) ^ 2 ∂P :=
    integral_congr_ae hg_sq_ae
  obtain ⟨hb_pos, hpz⟩ := paley_zygmund_pos hg_meas (fun _ => le_max_right _ _)
    hg_int hg_sq_int (hg_mean ▸ hW0)
  rw [hg_sq_mean] at hb_pos
  rw [hg_mean, hg_sq_mean] at hpz
  have hset_eq : {ω | 0 < g ω} = {ω | 0 < Wlim ω} := by
    ext ω; simp [g]
  rw [hset_eq] at hpz
  exact ⟨div_pos (sq_pos_of_pos hW0) hb_pos, hpz⟩

/-! #### The $L^2$ Multitype Kesten–Stigum Theorem (`ae_tendsto_galtonWatson_perron`) -/

/-- Transverse remainder `R n ω t = (Z n ω t : ℝ) / r ^ n - W n ω * w t`. -/
noncomputable def ksRemainder {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (r : ℝ) (v w : T → ℝ)
    (n : ℕ) (ω : Ω) (t : T) : ℝ :=
  (Z n ω t : ℝ) / r ^ n - perronMartingale Z r v n ω * w t

/-- Scaled step noise `Δ n ω t = (Z (n+1) ω t - ∑ s, Z n ω s * M s t) / r ^ (n+1)`. -/
noncomputable def ksDelta {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (M : Matrix T T ℝ) (r : ℝ)
    (n : ℕ) (ω : Ω) (t : T) : ℝ :=
  ((Z (n + 1) ω t : ℝ) - ∑ s, (Z n ω s : ℝ) * M s t) / r ^ (n + 1)

/-- Projected step noise `δ n ω t = Δ n ω t - (Δ n ω ⬝ᵥ v) * w t`. -/
noncomputable def ksProjDelta {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (M : Matrix T T ℝ)
    (r : ℝ) (v w : T → ℝ) (n : ℕ) (ω : Ω) (t : T) : ℝ :=
  ksDelta Z M r n ω t - (ksDelta Z M r n ω ⬝ᵥ v) * w t

omit [DecidableEq T] in
/-- Exact linear recursion `R (n + 1) ω = r⁻¹ • (R n ω ᵥ* (M - r • v wᵀ)) + δ n ω`. -/
theorem ksRemainder_succ {Ω : Type*} (Z : ℕ → Ω → T → ℕ) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (n : ℕ) (ω : Ω) :
    ksRemainder Z r v w (n + 1) ω =
      r⁻¹ • (ksRemainder Z r v w n ω ᵥ* (M - r • vecMulVec v w)) +
        ksProjDelta Z M r v w n ω := by
  set B := M - r • vecMulVec v w
  have hwB : w ᵥ* B = 0 := by
    funext t
    have hwt := congrFun htr.vecMul_eq t
    have hvw : ∑ s, w s * v s = 1 := htr.dotProduct_eq
    simp only [B, vecMul_sub, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hwt ⊢
    have hP : (w ᵥ* vecMulVec v w) t = w t := by
      calc (w ᵥ* vecMulVec v w) t = ∑ s, w s * (v s * w t) := by
            simp [vecMul, dotProduct, vecMulVec_apply]
        _ = (∑ s, w s * v s) * w t := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
        _ = w t := by rw [hvw, one_mul]
    rw [hwt, hP, sub_self]
  have hXB : ∀ t, ((fun s => (Z n ω s : ℝ) / r ^ n) ᵥ* B) t =
      (∑ s, ((Z n ω s : ℝ) / r ^ n) * M s t) - r * perronMartingale Z r v n ω * w t := by
    intro t
    simp only [B, vecMul_sub, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [vecMul, dotProduct, vecMulVec_apply, perronMartingale]
    have hrew : ∑ s, (Z n ω s : ℝ) / r ^ n * (v s * w t) =
        (∑ s, (Z n ω s : ℝ) * v s / r ^ n) * w t := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [hrew, ← sum_div]
    ring
  have hRB : ksRemainder Z r v w n ω ᵥ* B = (fun s => (Z n ω s : ℝ) / r ^ n) ᵥ* B := by
    have : ksRemainder Z r v w n ω =
        (fun s => (Z n ω s : ℝ) / r ^ n) - perronMartingale Z r v n ω • w := rfl
    rw [this, sub_vecMul, smul_vecMul, hwB, smul_zero, sub_zero]
  have hW_step : perronMartingale Z r v (n + 1) ω =
      perronMartingale Z r v n ω + (ksDelta Z M r n ω ⬝ᵥ v) := by
    have hrv : ∑ t, (∑ s, (Z n ω s : ℝ) * M s t) * v t = r * ∑ s, (Z n ω s : ℝ) * v s := by
      simp only [sum_mul]
      rw [Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hs := congrFun htr.mulVec_eq s
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hs
      calc ∑ t, (Z n ω s : ℝ) * M s t * v t
          = (Z n ω s : ℝ) * ∑ t, M s t * v t := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = r * ((Z n ω s : ℝ) * v s) := by rw [hs]; ring
    simp only [ksDelta, dotProduct, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib,
      hrv, perronMartingale]
    rw [sub_div, pow_succ', mul_div_mul_left _ _ htr.pos.ne']
    ring
  funext t
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hRB, hXB t, ksRemainder, hW_step, ksProjDelta]
  have hr0 : r ≠ 0 := htr.pos.ne'
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0
  have hX_step : (Z (n + 1) ω t : ℝ) / r ^ (n + 1) =
      r⁻¹ * (∑ s, (Z n ω s : ℝ) / r ^ n * M s t) + ksDelta Z M r n ω t := by
    simp only [ksDelta, pow_succ', div_mul_eq_mul_div, ← sum_div]
    field_simp [hr0, hrn]
    ring
  rw [hX_step]
  field_simp [hr0]
  ring

/-- Duhamel formula for `ksRemainder`:
`R n ω = (r ^ n)⁻¹ • (R 0 ω ᵥ* B ^ n) + ∑ k ∈ range n, (r ^ (n - 1 - k))⁻¹ • (δ k ω ᵥ* B ^ (n - 1 - k))`. -/
theorem ksRemainder_duhamel {Ω : Type*} (Z : ℕ → Ω → T → ℕ) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (n : ℕ) (ω : Ω) :
    ksRemainder Z r v w n ω =
      (r ^ n)⁻¹ • (ksRemainder Z r v w 0 ω ᵥ* (M - r • vecMulVec v w) ^ n) +
        ∑ k ∈ range n, (r ^ (n - 1 - k))⁻¹ •
          (ksProjDelta Z M r v w k ω ᵥ* (M - r • vecMulVec v w) ^ (n - 1 - k)) := by
  set B := M - r • vecMulVec v w
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ksRemainder_succ Z htr n ω, ih, add_vecMul, smul_add, sum_range_succ, add_assoc]
    congr 1
    · rw [smul_vecMul, vecMul_vecMul, ← pow_succ, smul_smul, ← mul_inv, ← pow_succ']
    · congr 1
      · have hvec_sum : ∀ (u : ℕ → T → ℝ),
            (∑ k ∈ range n, u k) ᵥ* B = ∑ k ∈ range n, (u k ᵥ* B) := fun u => by
          funext t
          simp only [vecMul, dotProduct, Finset.sum_apply, sum_mul]
          rw [Finset.sum_comm]
        rw [hvec_sum, smul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hkn : k < n := mem_range.1 hk
        have hexp : n - k = (n - 1 - k) + 1 := by omega
        rw [smul_vecMul, vecMul_vecMul, ← pow_succ, smul_smul, ← mul_inv, ← pow_succ',
          Nat.add_sub_cancel, hexp]
      · simp

/-- Convolution of two geometric bounds is geometric: for `0 ≤ ρ ≤ μ < γ < 1` and `0 ≤ r⁻¹ ≤ γ`,
`∑ k ∈ range n, ρ ^ (n - 1 - k) * (r⁻¹) ^ k ≤ (1 / (1 - μ / γ)) * γ ^ (n - 1)` (`1 ≤ n`). -/
theorem geom_conv_le_geom {ρ r_inv μ γ : ℝ} (hρ0 : 0 ≤ ρ) (hr0 : 0 ≤ r_inv)
    (hρμ : ρ ≤ μ) (hrγ : r_inv ≤ γ) (hμγ : μ < γ) (hγ0 : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range n, ρ ^ (n - 1 - k) * r_inv ^ k ≤
      (1 / (1 - μ / γ)) * γ ^ (n - 1) := by
  have hμ0 : 0 ≤ μ := hρ0.trans hρμ
  have hq0 : 0 ≤ μ / γ := div_nonneg hμ0 hγ0.le
  have hq1 : μ / γ < 1 := (div_lt_one hγ0).2 hμγ
  have hterm : ∀ k ∈ range n,
      ρ ^ (n - 1 - k) * r_inv ^ k ≤ γ ^ (n - 1) * (μ / γ) ^ (n - 1 - k) := by
    intro k hk
    have hkn : k < n := mem_range.1 hk
    have hadd : (n - 1 - k) + k = n - 1 := by omega
    calc ρ ^ (n - 1 - k) * r_inv ^ k
        ≤ μ ^ (n - 1 - k) * γ ^ k :=
          mul_le_mul (pow_le_pow_left₀ hρ0 hρμ _) (pow_le_pow_left₀ hr0 hrγ _)
            (pow_nonneg hr0 _) (pow_nonneg hμ0 _)
      _ = γ ^ (n - 1) * (μ / γ) ^ (n - 1 - k) := by
          have hγp : γ ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hγ0.ne'
          have hγ_split : γ ^ (n - 1) = γ ^ (n - 1 - k) * γ ^ k := by rw [← pow_add, hadd]
          rw [div_pow, hγ_split]
          field_simp [hγp]
  calc ∑ k ∈ range n, ρ ^ (n - 1 - k) * r_inv ^ k
      ≤ ∑ k ∈ range n, γ ^ (n - 1) * (μ / γ) ^ (n - 1 - k) := sum_le_sum hterm
    _ = γ ^ (n - 1) * ∑ k ∈ range n, (μ / γ) ^ (n - 1 - k) := (mul_sum _ _ _).symm
    _ = γ ^ (n - 1) * ∑ m ∈ range n, (μ / γ) ^ m := by
        rw [Finset.sum_range_reflect (fun m => (μ / γ) ^ m) n]
    _ ≤ γ ^ (n - 1) * ∑' m : ℕ, (μ / γ) ^ m :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (range n)
            fun m _ => pow_nonneg hq0 m)
          (pow_nonneg hγ0.le _)
    _ = (1 / (1 - μ / γ)) * γ ^ (n - 1) := by
        rw [tsum_geometric_of_lt_one hq0 hq1, one_div, mul_comm]

/-- **$L^2$ summability of the Kesten–Stigum remainder**:
`∑' n, E[(R n ω t)²] < ∞` when `M` is primitive and `1 < r`. -/
theorem summable_ksRemainder_sq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (hM : M.IsPrimitive) {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (t : T) :
    Summable fun n : ℕ => ∫ ω, (ksRemainder Z r v w n ω t) ^ 2 ∂P := by
  obtain ⟨CB, θ, hθ0, hθr, hBpow⟩ := hM.exists_sub_vecMulVec_pow_le htr
  have hCB0 : 0 ≤ CB := by
    obtain ⟨i₀⟩ := ‹Nonempty T›
    have := hBpow 0 i₀ i₀
    simp at this
    linarith
  set ρ := θ / r
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 htr.pos.le
  have hρ1 : ρ < 1 := (div_lt_one htr.pos).2 hθr
  have hB_scaled : ∀ m s u, |(r ^ m)⁻¹ * ((M - r • vecMulVec v w) ^ m) s u| ≤ CB * ρ ^ m := by
    intro m s u
    rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos htr.pos m)), inv_mul_eq_div]
    calc |((M - r • vecMulVec v w) ^ m) s u| / r ^ m
        ≤ (CB * θ ^ m) / r ^ m :=
          div_le_div_of_nonneg_right (hBpow m s u) (pow_pos htr.pos m).le
      _ = CB * ρ ^ m := by rw [mul_div_assoc, ← div_pow]
  -- Pointwise bound on `|R n ω t|`
  let V₀ : Ω → ℝ := fun ω => ∑ s, |ksRemainder Z r v w 0 ω s|
  let U : ℕ → Ω → ℝ := fun k ω => ∑ s, |ksProjDelta Z M r v w k ω s|
  have hR_le : ∀ n ω, |ksRemainder Z r v w n ω t| ≤
      CB * ρ ^ n * V₀ ω + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω := by
    intro n ω
    have hduh := congrFun (ksRemainder_duhamel Z htr n ω) t
    rw [hduh, Pi.add_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      calc |(r ^ n)⁻¹ * (ksRemainder Z r v w 0 ω s * ((M - r • vecMulVec v w) ^ n) s t)|
          = |(r ^ n)⁻¹ * ((M - r • vecMulVec v w) ^ n) s t| * |ksRemainder Z r v w 0 ω s| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ (CB * ρ ^ n) * |ksRemainder Z r v w 0 ω s| :=
            mul_le_mul_of_nonneg_right (hB_scaled n s t) (abs_nonneg _)
    · rw [Finset.sum_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← mul_assoc, mul_sum]
      refine sum_le_sum fun s _ => ?_
      calc |(r ^ (n - 1 - k))⁻¹ * (ksProjDelta Z M r v w k ω s *
              ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t)|
          = |(r ^ (n - 1 - k))⁻¹ * ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t| *
              |ksProjDelta Z M r v w k ω s| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ (CB * ρ ^ (n - 1 - k)) * |ksProjDelta Z M r v w k ω s| :=
            mul_le_mul_of_nonneg_right (hB_scaled _ s t) (abs_nonneg _)
  -- Square and apply weighted Cauchy–Schwarz on `range n`
  have hS_ρ : ∀ n, ∑ k ∈ range n, ρ ^ (n - 1 - k) ≤ 1 / (1 - ρ) := fun n => by
    rw [Finset.sum_range_reflect (fun m => ρ ^ m) n, one_div, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (range n) fun m _ => pow_nonneg hρ0 m
  have hR_sq_le : ∀ n ω, (ksRemainder Z r v w n ω t) ^ 2 ≤
      2 * CB ^ 2 * (ρ ^ 2) ^ n * (V₀ ω) ^ 2 +
        (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k ω) ^ 2 := by
    intro n ω
    have habs := hR_le n ω
    have hsq1 : (ksRemainder Z r v w n ω t) ^ 2 ≤
        (CB * ρ ^ n * V₀ ω + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 := by
      rw [← sq_abs (ksRemainder Z r v w n ω t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (CB * ρ ^ n * V₀ ω + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 ≤
        2 * (CB * ρ ^ n * V₀ ω) ^ 2 + 2 * (CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 := by
      nlinarith [sq_nonneg (CB * ρ ^ n * V₀ ω - CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω)]
    have hcs := sq_sum_mul_le (range n) (x := fun k => U k ω)
      (fun k _ => pow_nonneg hρ0 (n - 1 - k))
    have hcs' : (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 ≤
        (1 / (1 - ρ)) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k ω) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right (hS_ρ n)
        (sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)))
    calc (ksRemainder Z r v w n ω t) ^ 2
        ≤ 2 * (CB * ρ ^ n * V₀ ω) ^ 2 + 2 * CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 := by
            linarith [show (CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 =
              CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 by ring]
      _ ≤ 2 * CB ^ 2 * (ρ ^ 2) ^ n * (V₀ ω) ^ 2 +
            (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k ω) ^ 2 := by
            have h1 : 2 * (CB * ρ ^ n * V₀ ω) ^ 2 = 2 * CB ^ 2 * (ρ ^ 2) ^ n * (V₀ ω) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul']; ring
            have h2CB : 0 ≤ 2 * CB ^ 2 := by positivity
            have h2 : 2 * CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) ^ 2 ≤
                (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k ω) ^ 2 := by
              rw [mul_assoc (2 * CB ^ 2)]
              exact mul_le_mul_of_nonneg_left hcs' h2CB
            linarith
  -- Integrability and bound on `E[(V₀)²]` and `E[(U k)²]`
  have hR_meas : ∀ n s, Measurable (fun ω => ksRemainder Z r v w n ω s) := fun n s =>
    ((hB.measurable_Z_real n s).div_const _).sub
      (((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.mul_const _)
  have hR_sq_int : ∀ n s, Integrable (fun ω => (ksRemainder Z r v w n ω s) ^ 2) P := fun n s =>
    integrable_sub_sq
      (((hB.measurable_Z_real n s).div_const _).aestronglyMeasurable)
      ((((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.mul_const _)
        |>.aestronglyMeasurable)
      (by
        have : (fun ω => ((Z n ω s : ℝ) / r ^ n) ^ 2) =
            fun ω => (r ^ n)⁻¹ ^ 2 * (Z n ω s : ℝ) ^ 2 := by
          ext ω; simp [div_eq_inv_mul, mul_pow]
        rw [this]; exact (hB.sq_integrable n s).const_mul _)
      (by
        have : (fun ω => (perronMartingale Z r v n ω * w s) ^ 2) =
            fun ω => (w s) ^ 2 * (perronMartingale Z r v n ω) ^ 2 := by ext ω; ring
        rw [this]; exact (hB.sq_integrable_perronMartingale r v n).const_mul _)
  have hV₀_sq_int : Integrable (fun ω => (V₀ ω) ^ 2) P :=
    integrable_finset_sum_sq univ
      (fun s _ => (continuous_abs.measurable.comp (hR_meas 0 s)).aestronglyMeasurable)
      (fun s _ => by simpa [sq_abs] using hR_sq_int 0 s)
  have hDelta_meas : ∀ k s, Measurable (fun ω => ksDelta Z M r k ω s) := fun k s =>
    (((hB.measurable_Z_real (k + 1) s).sub
      (Finset.measurable_sum univ fun u _ => (hB.measurable_Z_real k u).mul_const _)).div_const _)
  have hDelta_sq_int : ∀ k s, Integrable (fun ω => (ksDelta Z M r k ω s) ^ 2) P := fun k s => by
    have hnum : Integrable (fun ω => ((Z (k + 1) ω s : ℝ) - ∑ u, (Z k ω u : ℝ) * M u s) ^ 2) P :=
      integrable_sub_sq (hB.measurable_Z_real (k + 1) s).aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum univ fun u _ =>
          ((hB.measurable_Z_real k u).mul_const _).aestronglyMeasurable)
        (hB.sq_integrable (k + 1) s)
        (integrable_finset_sum_sq univ
          (fun u _ => ((hB.measurable_Z_real k u).mul_const _).aestronglyMeasurable)
          (fun u _ => by
            have : (fun ω => ((Z k ω u : ℝ) * M u s) ^ 2) =
                fun ω => (M u s) ^ 2 * (Z k ω u : ℝ) ^ 2 := by ext ω; ring
            rw [this]; exact (hB.sq_integrable k u).const_mul _))
    have : (fun ω => (ksDelta Z M r k ω s) ^ 2) =
        fun ω => (r ^ (k + 1))⁻¹ ^ 2 * ((Z (k + 1) ω s : ℝ) - ∑ u, (Z k ω u : ℝ) * M u s) ^ 2 := by
      ext ω; simp [ksDelta, div_eq_inv_mul, mul_pow]
    rw [this]; exact hnum.const_mul _
  set K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
  have hK_proj_pos : 0 < K_proj :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sum_nonneg fun s _ => (htr.left_pos s).le)
        ((lt_sup'_iff _).2 ⟨Classical.arbitrary T, mem_univ _, htr.right_pos _⟩).le)
  have hU_le : ∀ k ω, U k ω ≤ K_proj * ∑ s, |ksDelta Z M r k ω s| := by
    intro k ω
    have h1 : ∀ s, |ksProjDelta Z M r v w k ω s| ≤
        |ksDelta Z M r k ω s| + w s * (univ.sup' univ_nonempty v * ∑ u, |ksDelta Z M r k ω u|) := by
      intro s
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (htr.left_pos s), mul_comm _ (w s)]
      refine mul_le_mul_of_nonneg_left ?_ (htr.left_pos s).le
      simp only [dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [abs_mul, abs_of_pos (htr.right_pos u), mul_comm]
      exact mul_le_mul_of_nonneg_right (le_sup' v (mem_univ u)) (abs_nonneg _)
    calc U k ω ≤ ∑ s, (|ksDelta Z M r k ω s| +
            w s * (univ.sup' univ_nonempty v * ∑ u, |ksDelta Z M r k ω u|)) :=
          sum_le_sum fun s _ => h1 s
      _ = K_proj * ∑ s, |ksDelta Z M r k ω s| := by
          rw [sum_add_distrib, ← sum_mul]
          simp only [K_proj]; ring
  have hU_meas : ∀ k, Measurable (U k) := fun k =>
    Finset.measurable_sum univ fun s _ =>
      continuous_abs.measurable.comp
        ((hDelta_meas k s).sub
          ((Finset.measurable_sum univ fun u _ => (hDelta_meas k u).mul_const (v u)).mul_const
            (w s)))
  have hU_sq_int_and_le : ∀ k,
      Integrable (fun ω => (U k ω) ^ 2) P ∧
        ∫ ω, (U k ω) ^ 2 ∂P ≤
          (K_proj ^ 2 * (Fintype.card T : ℝ) ^ 2 * σSq *
            (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
            (r⁻¹) ^ k := by
    intro k
    have hU_pw : ∀ ω, (U k ω) ^ 2 ≤
        (K_proj ^ 2 * (Fintype.card T : ℝ)) * ∑ s, (ksDelta Z M r k ω s) ^ 2 := by
      intro ω
      have hnn : 0 ≤ U k ω := sum_nonneg fun _ _ => abs_nonneg _
      have hsq1 : (U k ω) ^ 2 ≤ K_proj ^ 2 * (∑ s, |ksDelta Z M r k ω s|) ^ 2 := by
        have := pow_le_pow_left₀ hnn (hU_le k ω) 2
        rwa [mul_pow] at this
      have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1 : ℝ))
        (fun s => |ksDelta Z M r k ω s|)
      simp only [one_mul, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
      calc (U k ω) ^ 2 ≤ K_proj ^ 2 * ((Fintype.card T : ℝ) * ∑ s, (ksDelta Z M r k ω s) ^ 2) :=
            hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
        _ = _ := by ring
    have hrhs_int : Integrable (fun ω =>
        (K_proj ^ 2 * (Fintype.card T : ℝ)) * ∑ s, (ksDelta Z M r k ω s) ^ 2) P :=
      (integrable_finsetSum _ fun s _ => hDelta_sq_int k s).const_mul _
    have hU_int : Integrable (fun ω => (U k ω) ^ 2) P := by
      refine hrhs_int.mono' ((hU_meas k).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hU_pw ω
    refine ⟨hU_int, ?_⟩
    have hint_le := integral_mono hU_int hrhs_int hU_pw
    rw [integral_const_mul, integral_finsetSum _ fun s _ => hDelta_sq_int k s] at hint_le
    have hstep_s : ∀ s, ∫ ω, (ksDelta Z M r k ω s) ^ 2 ∂P ≤
        (σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2 := by
      intro s
      have he : ∀ ω, (ksDelta Z M r k ω s) ^ 2 =
          ((r ^ (k + 1)) ^ 2)⁻¹ * ((Z (k + 1) ω s : ℝ) - ∑ u, (Z k ω u : ℝ) * M u s) ^ 2 :=
        fun _ => by rw [ksDelta, div_pow, div_eq_inv_mul]
      simp_rw [he]
      rw [integral_const_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hB.step_sq_le k s) (inv_nonneg.2 (sq_nonneg _))
    have hsum_s : ∑ s : T, ∫ ω, (ksDelta Z M r k ω s) ^ 2 ∂P ≤
        (Fintype.card T : ℝ) * ((σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2) := by
      simpa using sum_le_card_nsmul univ _ _ fun s _ => hstep_s s
    have hZ_sum := hB.sum_integral_Z_le htr k
    have hr0 : r ≠ 0 := htr.pos.ne'
    have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0
    calc ∫ ω, (U k ω) ^ 2 ∂P
        ≤ (K_proj ^ 2 * (Fintype.card T : ℝ)) *
            ((Fintype.card T : ℝ) * ((σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2)) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hsum_s (by positivity))
      _ ≤ (K_proj ^ 2 * (Fintype.card T : ℝ)) *
            ((Fintype.card T : ℝ) *
              ((σSq * ((((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) *
                r ^ k)) / (r ^ (k + 1)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hZ_sum hB.σSq_nonneg) (sq_nonneg _))
            (Nat.cast_nonneg _)) (by positivity)
      _ = (K_proj ^ 2 * (Fintype.card T : ℝ) ^ 2 * σSq *
            (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
            (r⁻¹) ^ k := by
          rw [inv_pow, pow_succ]
          field_simp [hr0, hrk]
          ring
  -- Combine into a single geometric bound on `∫ ω, (R n ω t)² ∂P`
  set C_U := K_proj ^ 2 * (Fintype.card T : ℝ) ^ 2 * σSq *
    (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2
  have hCU_nn : 0 ≤ C_U := by
    have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun s _ => htr.right_pos s
    have hdot_nn : 0 ≤ (fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v :=
      sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
        (htr.right_pos s).le
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hB.σSq_nonneg)
      (div_nonneg hdot_nn hvmin.le)) (sq_nonneg _)
  set μ := max ρ (r⁻¹)
  have hμ1 : μ < 1 := max_lt hρ1 (inv_lt_one_of_one_lt₀ hr)
  have hμ0 : 0 ≤ μ := hρ0.trans (le_max_left _ _)
  set γ := (μ + 1) / 2
  have hμγ : μ < γ := by simp only [γ]; linarith
  have hγ1 : γ < 1 := by simp only [γ]; linarith
  have hγ0 : 0 < γ := hμ0.trans_lt hμγ
  have hρ2_1 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ1 two_ne_zero
  have hdom : Summable fun n : ℕ =>
      (2 * CB ^ 2 * ∫ ω, (V₀ ω) ^ 2 ∂P) * (ρ ^ 2) ^ n +
        (2 * CB ^ 2 * (1 / (1 - ρ)) * C_U * (1 / (1 - μ / γ)) * γ⁻¹) * γ ^ n :=
    ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_1).mul_left _).add
      ((summable_geometric_of_lt_one hγ0.le hγ1).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => ?_) hdom
  have hrhs_n : Integrable (fun ω =>
      2 * CB ^ 2 * (ρ ^ 2) ^ n * (V₀ ω) ^ 2 +
        (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k ω) ^ 2) P :=
    (hV₀_sq_int.const_mul _).add
      ((integrable_finsetSum _ fun k _ => ((hU_sq_int_and_le k).1).const_mul _).const_mul _)
  have hint_R := integral_mono (hR_sq_int n t) hrhs_n (hR_sq_le n)
  rw [integral_add (hV₀_sq_int.const_mul _)
    ((integrable_finsetSum _ fun k _ => ((hU_sq_int_and_le k).1).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => ((hU_sq_int_and_le k).1).const_mul _] at hint_R
  refine hint_R.trans (add_le_add (by ring_nf; exact le_rfl) ?_)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [range_zero, sum_empty, mul_zero, pow_zero, mul_one]
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.2 hρ1.le
    have h1μγ : 0 ≤ 1 - μ / γ := sub_nonneg.2 ((div_lt_one hγ0).2 hμγ).le
    positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hconv_step : ∑ k ∈ range n, ∫ ω, ρ ^ (n - 1 - k) * (U k ω) ^ 2 ∂P ≤
        C_U * ((1 / (1 - μ / γ)) * γ ^ (n - 1)) := by
      calc ∑ k ∈ range n, ∫ ω, ρ ^ (n - 1 - k) * (U k ω) ^ 2 ∂P
          = ∑ k ∈ range n, ρ ^ (n - 1 - k) * ∫ ω, (U k ω) ^ 2 ∂P :=
            sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ ∑ k ∈ range n, ρ ^ (n - 1 - k) * (C_U * (r⁻¹) ^ k) :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hU_sq_int_and_le k).2
              (pow_nonneg hρ0 _)
        _ = C_U * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (r⁻¹) ^ k := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ C_U * ((1 / (1 - μ / γ)) * γ ^ (n - 1)) :=
            mul_le_mul_of_nonneg_left
              (geom_conv_le_geom hρ0 (inv_nonneg.2 htr.pos.le) (le_max_left _ _)
                ((le_max_right _ _).trans hμγ.le) hμγ hγ0 hn1) hCU_nn
    have hγ_pow : γ ^ (n - 1) = γ⁻¹ * γ ^ n := by
      have : n = (n - 1) + 1 := by omega
      nth_rw 2 [this]
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hγ0.ne', one_mul]
    rw [hγ_pow] at hconv_step
    have h1ρ : 0 ≤ 2 * CB ^ 2 * (1 / (1 - ρ)) :=
      mul_nonneg (by positivity) (one_div_nonneg.2 (sub_nonneg.2 hρ1.le))
    calc 2 * CB ^ 2 * (1 / (1 - ρ)) * ∑ k ∈ range n, ∫ ω, ρ ^ (n - 1 - k) * (U k ω) ^ 2 ∂P
        ≤ 2 * CB ^ 2 * (1 / (1 - ρ)) * (C_U * ((1 / (1 - μ / γ)) * (γ⁻¹ * γ ^ n))) :=
          mul_le_mul_of_nonneg_left hconv_step h1ρ
      _ = (2 * CB ^ 2 * (1 / (1 - ρ)) * C_U * (1 / (1 - μ / γ)) * γ⁻¹) * γ ^ n := by ring

/-- Almost-sure decay `R n ω t → 0` by Markov / Borel–Cantelli (`lintegral_tsum` + `ae_lt_top`). -/
theorem ae_tendsto_ksRemainder_zero [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (hM : M.IsPrimitive) {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (t : T) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ksRemainder Z r v w n ω t) atTop (𝓝 0) := by
  have hsum := hB.summable_ksRemainder_sq hM htr hr t
  have hR_meas : ∀ n, Measurable (fun ω => ksRemainder Z r v w n ω t) := fun n =>
    ((hB.measurable_Z_real n t).div_const _).sub
      (((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.mul_const _)
  have hR_sq_int : ∀ n, Integrable (fun ω => (ksRemainder Z r v w n ω t) ^ 2) P := fun n =>
    integrable_sub_sq
      (((hB.measurable_Z_real n t).div_const _).aestronglyMeasurable)
      ((((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.mul_const _)
        |>.aestronglyMeasurable)
      (by
        have : (fun ω => ((Z n ω t : ℝ) / r ^ n) ^ 2) =
            fun ω => (r ^ n)⁻¹ ^ 2 * (Z n ω t : ℝ) ^ 2 := by
          ext ω; simp [div_eq_inv_mul, mul_pow]
        rw [this]; exact (hB.sq_integrable n t).const_mul _)
      (by
        have : (fun ω => (perronMartingale Z r v n ω * w t) ^ 2) =
            fun ω => (w t) ^ 2 * (perronMartingale Z r v n ω) ^ 2 := by ext ω; ring
        rw [this]; exact (hB.sq_integrable_perronMartingale r v n).const_mul _)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((ksRemainder Z r v w n ω t) ^ 2)
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp ((hR_meas n).pow_const 2)
  have htsum_lt_top : ∫⁻ ω, (∑' n, f n ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n => (hf_meas n).aemeasurable]
    have hlint_eq : ∀ n, ∫⁻ ω, f n ω ∂P =
        ENNReal.ofReal (∫ ω, (ksRemainder Z r v w n ω t) ^ 2 ∂P) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hR_sq_int n) (ae_of_all _ fun _ => sq_nonneg _)).symm
    simp only [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P, (∑' n, f n ω) < ∞ :=
    ae_lt_top (Measurable.tsum hf_meas) htsum_lt_top.ne
  refine hae_fin.mono fun ω hω => ?_
  have hsum_ω : Summable (fun n => (ksRemainder Z r v w n ω t) ^ 2) := by
    have hnn : Summable (fun n => ((ksRemainder Z r v w n ω t) ^ 2).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa [f, ENNReal.ofReal] using hω.ne)
    exact (NNReal.summable_coe.2 hnn).congr fun n =>
      Real.coe_toNNReal _ (sq_nonneg _)
  have hsq0 := hsum_ω.tendsto_atTop_zero
  have habs0 : Tendsto (fun n => |ksRemainder Z r v w n ω t|) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hc
    exact hc.congr fun n => Real.sqrt_sq_eq_abs _
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs0)

/-- **The $L^2$ Multitype Kesten–Stigum Theorem (`ae_tendsto_galtonWatson_perron`).**
For any multitype Galton–Watson process with bounded offspring variance, primitive mean matrix `M`,
and Perron triple `(r, v, w)` with `1 < r`, the scaled population vector `(Z n ω t : ℝ) / r ^ n`
converges almost surely to `W_∞ ω * w t`. -/
theorem ae_tendsto_galtonWatson_perron [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (hM : M.IsPrimitive) {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    ∀ᵐ ω ∂P, ∀ t : T, Tendsto (fun n => (Z n ω t : ℝ) / r ^ n) atTop
      (𝓝 (perronLimit Z ℱ P r v ω * w t)) := by
  have hW := hB.ae_tendsto_perronMartingale htr
  have hR : ∀ᵐ ω ∂P, ∀ t : T, Tendsto (fun n => ksRemainder Z r v w n ω t) atTop (𝓝 0) :=
    ae_all_iff.2 fun t => hB.ae_tendsto_ksRemainder_zero hM htr hr t
  filter_upwards [hW, hR] with ω hWω hRω t
  have hsum := (hWω.mul_const (w t)).add (hRω t)
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  simp [ksRemainder]

/-- **Almost-sure convergence of random sample-path type proportions on `{0 < W_∞}`**:
for almost every `ω` with `0 < W_∞ ω`, the random proportion `(Z n ω t : ℝ) / ∑ s, Z n ω s`
converges to the left Perron vector `w t / ∑ s, w s`! -/
theorem ae_tendsto_proportions_on_pos [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (hM : M.IsPrimitive) {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ t : T,
      Tendsto (fun n => (Z n ω t : ℝ) / ∑ s, (Z n ω s : ℝ)) atTop
        (𝓝 (w t / ∑ s, w s)) := by
  have hks := hB.ae_tendsto_galtonWatson_perron hM htr hr
  have hW_pos : 0 < ∑ s, w s := sum_pos (fun s _ => htr.left_pos s) univ_nonempty
  filter_upwards [hks] with ω hω hpos t
  have hden : Tendsto (fun n => ∑ s, (Z n ω s : ℝ) / r ^ n) atTop
      (𝓝 (∑ s, perronLimit Z ℱ P r v ω * w s)) :=
    tendsto_finsetSum _ fun s _ => hω s
  rw [← mul_sum] at hden
  have hdiv := (hω t).div hden (mul_pos hpos hW_pos).ne'
  rw [mul_div_mul_left _ _ hpos.ne'] at hdiv
  refine hdiv.congr fun n => ?_
  simp only [Pi.div_apply, ← sum_div]
  exact div_div_div_cancel_right₀ (pow_ne_zero n htr.pos.ne') _ _

end BoundedVarianceGW

/-! #### Supercritical Survival Probability Strictly Positive from Every Seed Type -/

/-- **Supercritical survival phase transition (`1 < r` ⇒ `∀ s, extinctProb p s < 1`)**:
for any offspring law `p` with finite second moments and Perron triple `(r, v, w)` with `1 < r`,
starting from ANY single seed individual of type `s` yields strictly positive survival probability
(`extinctProb p s < 1`). -/
theorem extinctProb_lt_one_of_supercritical [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp2 : HasSecondMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (s : T) :
    extinctProb p s < 1 := by
  set P := gwMeasure p
  set Z := gwZ (Pi.single s 1)
  have hB := canonical_boundedVarianceGW hp2 (Pi.single s 1)
  have hW0 : ∫ ω, perronMartingale Z r v 0 ω ∂P = v s := by
    have h0 : perronMartingale Z r v 0 = fun _ => v s := by
      ext ω
      simp only [perronMartingale, pow_zero, div_one, Z, gwZ]
      rw [sum_eq_single s]
      · simp
      · intro t _ hts; simp [Pi.single_eq_of_ne hts]
      · simp
    simp [h0]
  have hpz := hB.measureReal_perronLimit_pos_ge htr hr (hW0 ▸ htr.right_pos s)
  set E_ext : Set (GWSpc T) := {ω | ∃ n, Z n ω = 0}
  set E_pos : Set (GWSpc T) := {ω | 0 < perronLimit Z (gwFiltration T) P r v ω}
  have hE_ext_meas : MeasurableSet E_ext := by
    have : E_ext = ⋃ n, ⋂ t, {ω | Z n ω t = 0} := by ext ω; simp [E_ext, funext_iff]
    rw [this]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t =>
      ((hB.adapted n t).mono ((gwFiltration T).le n) le_rfl) (measurableSet_singleton 0)
  have hE_pos_meas : MeasurableSet E_pos :=
    measurableSet_lt measurable_const
      ((gwFiltration T).stronglyMeasurable_limitProcess.mono (iSup_le (gwFiltration T).le)).measurable
  have hae_tend := hB.ae_tendsto_perronMartingale htr
  -- On the full-measure event where `W_n → W_∞`, `E_ext` and `E_pos` cannot both occur.
  have hae_disj : ∀ᵐ ω ∂P, ¬ (ω ∈ E_ext ∧ ω ∈ E_pos) := by
    filter_upwards [hae_tend] with ω hω ⟨⟨n, hn⟩, hpos⟩
    have hev : ∀ᶠ m in atTop, perronMartingale Z r v m ω = 0 :=
      eventually_atTop.2 ⟨n, fun m hnm => by
        dsimp only [Z] at hn ⊢
        have hm0 : gwZ (Pi.single s 1) m ω = 0 := hB.zero_absorbing_le hnm hn
        simp [perronMartingale, hm0]⟩
    have hlim0 : perronLimit Z (gwFiltration T) P r v ω = 0 :=
      tendsto_nhds_unique hω (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    linarith [show 0 < perronLimit Z (gwFiltration T) P r v ω from hpos]
  have hinter_zero : P (E_ext ∩ E_pos) = 0 := by
    rwa [ae_iff, show {ω | ¬ ¬ (ω ∈ E_ext ∧ ω ∈ E_pos)} = E_ext ∩ E_pos by ext; simp] at hae_disj
  have hsum_le : P.real E_ext + P.real E_pos ≤ 1 := by
    have hunion : P (E_ext ∪ E_pos) = P E_ext + P E_pos := by
      have := measure_union_add_inter E_ext hE_pos_meas (μ := P)
      rwa [hinter_zero, add_zero] at this
    have hle1 : P (E_ext ∪ E_pos) ≤ 1 := prob_le_one
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top (hunion ▸ hle1)
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  rw [← gwMeasure_eventually_eq_zero p s]
  linarith [hpz.1, hpz.2]

/-! ### Section 5: The Weak-Moment $L \log L$ Multitype Kesten–Stigum Theorem -/

section LLogLKestenStigum

open BoundedVarianceGW

/-- Total offspring count `∑ u, (c u : ℝ)` of an offspring vector `c : T → ℕ`. -/
def offspringSize (c : T → ℕ) : ℝ :=
  ∑ u : T, (c u : ℝ)

omit [DecidableEq T] in
theorem offspringSize_nonneg (c : T → ℕ) : 0 ≤ offspringSize c :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

omit [DecidableEq T] in
theorem coord_le_offspringSize (c : T → ℕ) (t : T) : (c t : ℝ) ≤ offspringSize c :=
  single_le_sum (f := fun u : T => (c u : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ t)

/-- **The $L \log L$ ("$X \log X$") offspring moment condition**: finite first moments together
with `∑' c, (p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c)) < ∞` for every
parent type `s : T`. -/
def HasLLogLMoment (p : T → PMF (T → ℕ)) : Prop :=
  HasFirstMoment p ∧
    ∀ s : T, Summable fun c : T → ℕ =>
      (p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c))

/-- Equivalence between `Integrable f p.toMeasure` and `Summable fun a => (p a).toReal * f a` for
nonnegative functions on a countable discrete measurable space. -/
theorem pmf_integrable_nonneg_iff_summable {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    Integrable f p.toMeasure ↔ Summable fun a => (p a).toReal * f a := by
  have hp_top : ∀ a, p a ≠ ∞ := fun a =>
    ((le_tsum p a).trans_lt (p.tsum_coe.trans_lt ENNReal.one_lt_top)).ne
  have hterm : ∀ a, ENNReal.ofReal (f a) * p a = ENNReal.ofReal ((p a).toReal * f a) := fun a => by
    conv_lhs =>
      rw [mul_comm, ← ENNReal.ofReal_toReal (hp_top a),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  constructor
  · intro hint
    have hlt := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).1 hint.2
    rw [lintegral_countable'] at hlt
    simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), hterm] at hlt
    have hnn : Summable (fun a => ((p a).toReal * f a).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 hlt.ne
    exact (NNReal.summable_coe.2 hnn).congr fun a =>
      Real.coe_toNNReal _ (mul_nonneg ENNReal.toReal_nonneg (hf a))
  · intro hsum
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf), lintegral_countable']
    simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg ENNReal.toReal_nonneg (hf a)) hsum]
    exact ENNReal.ofReal_lt_top

theorem pmf_integral_nonneg_eq_tsum {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hsum : Summable fun a => (p a).toReal * f a) :
    ∫ a, f a ∂p.toMeasure = ∑' a, (p a).toReal * f a := by
  rw [p.integral_eq_tsum f ((pmf_integrable_nonneg_iff_summable p hf).2 hsum)]
  rfl

omit [DecidableEq T] in
theorem HasFirstMoment.integrable_offspringSize {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (s : T) :
    Integrable offspringSize (p s).toMeasure :=
  integrable_finsetSum univ fun u _ => hp1 s u

omit [DecidableEq T] in
theorem HasFirstMoment.summable_offspringSize {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (s : T) :
    Summable fun c : T → ℕ => (p s c).toReal * offspringSize c := by
  have : Countable (T → ℕ) := inferInstance
  exact (pmf_integrable_nonneg_iff_summable (p s) offspringSize_nonneg).1
    (hp1.integrable_offspringSize s)

omit [DecidableEq T] in
/-- Finite second moments imply `HasLLogLMoment` (`0 ≤ x log(max 1 x) ≤ x²`). -/
theorem HasSecondMoment.hasLLogLMoment {p : T → PMF (T → ℕ)} (hp2 : HasSecondMoment p) :
    HasLLogLMoment p := by
  have : Countable (T → ℕ) := inferInstance
  refine ⟨hp2.hasFirstMoment, fun s => ?_⟩
  have hsq_int : Integrable (fun c : T → ℕ => (offspringSize c) ^ 2) (p s).toMeasure :=
    integrable_finset_sum_sq univ (fun _ _ => Measurable.of_discrete.aestronglyMeasurable)
      (fun u _ => hp2 s u)
  have hsq_sum : Summable fun c : T → ℕ => (p s c).toReal * (offspringSize c) ^ 2 :=
    (pmf_integrable_nonneg_iff_summable (p s) (fun _ => sq_nonneg _)).1 hsq_int
  refine Summable.of_nonneg_of_le
    (fun c => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
      (Real.log_nonneg (le_max_left 1 _)))
    (fun c => ?_) hsq_sum
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set x := offspringSize c
  have hx : 0 ≤ x := offspringSize_nonneg c
  by_cases hx1 : x ≤ 1
  · rw [max_eq_left hx1, Real.log_one, mul_zero]
    exact sq_nonneg x
  · push Not at hx1
    have hxp : 0 < x := zero_lt_one.trans hx1
    rw [max_eq_right hx1.le, sq]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hxp).trans (by linarith)) hx

/-! #### Elementary Geometric & Logarithmic Truncation Series Estimates -/

theorem ennreal_tsum_finsetSum {ι β : Type*} (s : Finset ι) (f : β → ι → ℝ≥0∞) :
    (∑' b, ∑ i ∈ s, f b i) = ∑ i ∈ s, ∑' b, f b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

theorem summable_and_tsum_le_of_ennreal {β : Type*} {a : β → ℝ} {B : ℝ}
    (ha : ∀ b, 0 ≤ a b) (hB : 0 ≤ B)
    (hle : (∑' b, ENNReal.ofReal (a b)) ≤ ENNReal.ofReal B) :
    Summable a ∧ (∑' b, a b) ≤ B := by
  have hne_top : (∑' b, ENNReal.ofReal (a b)) ≠ ∞ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hnn : Summable (fun b => (a b).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne_top
  have hsum : Summable a :=
    (NNReal.summable_coe.2 hnn).congr fun b => Real.coe_toNNReal _ (ha b)
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg ha hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hle

/-- **Truncated $L^2$ geometric sum estimate (first moments alone!)**:
for `0 < A`, `1 < r`, and `0 ≤ x`,
`∑' n : ℕ, (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2 ≤ (r / (r - 1)) * A * x`. -/
theorem tsum_trunc_sq_le {A r x : ℝ} (hA : 0 < A) (hr : 1 < r) (hx : 0 ≤ x) :
    Summable (fun n : ℕ => (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2) ∧
      (∑' n : ℕ, (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2) ≤
        (r / (r - 1)) * A * x := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_sub : 0 < r - 1 := sub_pos.2 hr
  have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let f : ℕ → ℝ := fun n => (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    dsimp only [f]; split_ifs <;> positivity
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun n => ?_)
      ((summable_geometric_of_lt_one hrinv0 hrinv1).mul_right (x ^ 2))
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; positivity
  refine ⟨hsum, ?_⟩
  by_cases hS : ∃ n : ℕ, x ≤ A * r ^ n
  · set n₀ := Nat.find hS
    have hn₀ : x ≤ A * r ^ n₀ := Nat.find_spec hS
    have hmin : ∀ k < n₀, ¬ (x ≤ A * r ^ k) := fun k hk => Nat.find_min hS hk
    rw [← hsum.sum_add_tsum_nat_add n₀]
    have hinit : ∑ k ∈ range n₀, f k = 0 :=
      sum_eq_zero fun k hk => by simp [f, hmin k (mem_range.1 hk)]
    rw [hinit, zero_add]
    have hbase : (r⁻¹) ^ n₀ * x ^ 2 ≤ A * x := by
      have hrn₀ : 0 < r ^ n₀ := pow_pos hr0 n₀
      calc (r⁻¹) ^ n₀ * x ^ 2
          = (r ^ n₀)⁻¹ * (x * x) := by rw [inv_pow, sq]
        _ ≤ (r ^ n₀)⁻¹ * ((A * r ^ n₀) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn₀ hx) (inv_nonneg.2 hrn₀.le)
        _ = A * x := by field_simp [hrn₀.ne']
    have htail_le : ∀ j : ℕ, f (j + n₀) ≤ (A * x) * (r⁻¹) ^ j := fun j => by
      dsimp only [f]
      split_ifs
      · calc (r⁻¹) ^ (j + n₀) * x ^ 2
            = ((r⁻¹) ^ n₀ * x ^ 2) * (r⁻¹) ^ j := by rw [pow_add]; ring
          _ ≤ (A * x) * (r⁻¹) ^ j :=
              mul_le_mul_of_nonneg_right hbase (pow_nonneg hrinv0 j)
      · rw [zero_mul]; positivity
    calc ∑' j : ℕ, f (j + n₀)
        ≤ ∑' j : ℕ, (A * x) * (r⁻¹) ^ j :=
          Summable.tsum_le_tsum htail_le ((summable_nat_add_iff n₀).2 hsum)
            ((summable_geometric_of_lt_one hrinv0 hrinv1).mul_left _)
      _ = (A * x) * (1 - r⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hrinv0 hrinv1]
      _ = (r / (r - 1)) * A * x := by
          field_simp [hr0.ne', hr_sub.ne']
  · push Not at hS
    have hzero : ∀ n, (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2 = 0 := fun n => by
      simp [not_le.2 (hS n)]
    simp_rw [hzero]
    rw [tsum_zero]
    positivity

/-- Number of generations `n : ℕ` where `A * r ^ n < x`. -/
noncomputable def tailGenSum (A r x : ℝ) : ℝ :=
  ∑' n : ℕ, if A * r ^ n < x then (1 : ℝ) else 0

theorem tailGenSum_nonneg (A r x : ℝ) : 0 ≤ tailGenSum A r x :=
  tsum_nonneg fun _ => by split_ifs <;> norm_num

theorem tailGenSum_eq_zero_of_le {A r x : ℝ} (hA0 : 0 ≤ A) (hr : 1 ≤ r) (hx : x ≤ A) :
    tailGenSum A r x = 0 := by
  have h0 : ∀ n : ℕ, (if A * r ^ n < x then (1 : ℝ) else 0) = 0 := fun n => by
    have hge : A ≤ A * r ^ n := le_mul_of_one_le_right hA0 (one_le_pow₀ hr)
    simp [not_lt.2 (hx.trans hge)]
  simp [tailGenSum, h0]

/-- **$L \log L$ generation-count bound**: for `1 ≤ A` and `1 < r`,
`tailGenSum A r x ≤ Real.log (max 1 x) / Real.log r + 1`. -/
theorem summable_and_tailGenSum_le {A r x : ℝ} (hA : 1 ≤ A) (hr : 1 < r) :
    Summable (fun n : ℕ => if A * r ^ n < x then (1 : ℝ) else 0) ∧
      tailGenSum A r x ≤ Real.log (max 1 x) / Real.log r + 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  by_cases hx1 : x ≤ 1
  · have hfn0 : ∀ n : ℕ, (if A * r ^ n < x then (1 : ℝ) else 0) = 0 := fun n => by
      have hge : 1 ≤ A * r ^ n := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hr.le)
      simp [not_lt.2 (hx1.trans hge)]
    refine ⟨summable_zero.congr fun n => (hfn0 n).symm, ?_⟩
    rw [tailGenSum]
    simp_rw [hfn0]
    rw [tsum_zero]
    have hlog_nn : 0 ≤ Real.log (max 1 x) := Real.log_nonneg (le_max_left 1 x)
    positivity
  · push Not at hx1
    have hxp : 0 < x := zero_lt_one.trans hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    set N := Nat.floor (Real.log x / Real.log r) + 1
    have hsupp : ∀ n ∉ range N, (if A * r ^ n < x then (1 : ℝ) else 0) = 0 := by
      intro n hn
      have hNn : N ≤ n := not_lt.1 (mt mem_range.2 hn)
      have hlt_N : Real.log x / Real.log r < (N : ℝ) := by
        dsimp only [N]; exact_mod_cast Nat.lt_floor_add_one (Real.log x / Real.log r)
      have hlt_n : Real.log x / Real.log r < (n : ℝ) :=
        hlt_N.trans_le (by exact_mod_cast hNn)
      have hlog_lt : Real.log x < Real.log (r ^ n) := by
        rw [Real.log_pow]
        exact (div_lt_iff₀ hlogr).1 hlt_n
      have hx_lt_rn : x < r ^ n := (Real.log_lt_log_iff hxp (pow_pos hr0 n)).1 hlog_lt
      have hrn_le : r ^ n ≤ A * r ^ n := le_mul_of_one_le_left (pow_nonneg hr0.le n) hA
      simp [not_lt.2 (hx_lt_rn.le.trans hrn_le)]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tailGenSum, tsum_eq_sum hsupp]
    have hcard : ∑ n ∈ range N, (if A * r ^ n < x then (1 : ℝ) else 0) ≤ (N : ℝ) := by
      calc ∑ n ∈ range N, (if A * r ^ n < x then (1 : ℝ) else 0)
          ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp
    have hN_le : (N : ℝ) ≤ Real.log x / Real.log r + 1 := by
      dsimp only [N]
      push_cast
      linarith [Nat.floor_le (div_nonneg hlogx hlogr.le)]
    rw [max_eq_right hx1.le]
    exact hcard.trans hN_le

/-- Total $L \log L$ truncation defect across types at cutoff `A`. -/
noncomputable def llogLDefect (p : T → PMF (T → ℕ)) (r A : ℝ) : ℝ :=
  ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c * tailGenSum A r (offspringSize c)

omit [DecidableEq T] in
theorem llogLDefect_nonneg (p : T → PMF (T → ℕ)) (r A : ℝ) : 0 ≤ llogLDefect p r A :=
  sum_nonneg fun _ _ => tsum_nonneg fun c =>
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
      (tailGenSum_nonneg A r _)

omit [DecidableEq T] in
theorem summable_llogLDefect_term {p : T → PMF (T → ℕ)} (hL : HasLLogLMoment p)
    {A r : ℝ} (hA : 1 ≤ A) (hr : 1 < r) (s : T) :
    Summable fun c : T → ℕ =>
      (p s c).toReal * offspringSize c * tailGenSum A r (offspringSize c) := by
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hdom : Summable fun c : T → ℕ =>
      (1 / Real.log r) * ((p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c))) +
        (p s c).toReal * offspringSize c :=
    ((hL.2 s).mul_left _).add (hL.1.summable_offspringSize s)
  refine Summable.of_nonneg_of_le
    (fun c => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
      (tailGenSum_nonneg A r _))
    (fun c => ?_) hdom
  have hle := (summable_and_tailGenSum_le (x := offspringSize c) hA hr).2
  calc (p s c).toReal * offspringSize c * tailGenSum A r (offspringSize c)
      ≤ (p s c).toReal * offspringSize c *
          (Real.log (max 1 (offspringSize c)) / Real.log r + 1) :=
        mul_le_mul_of_nonneg_left hle
          (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
    _ = (1 / Real.log r) * ((p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c))) +
          (p s c).toReal * offspringSize c := by ring

omit [DecidableEq T] in
/-- **Dominated convergence of the $L \log L$ defect**: `llogLDefect p r (m + 1) → 0` as `m → ∞`. -/
theorem tendsto_llogLDefect_zero {p : T → PMF (T → ℕ)} (hL : HasLLogLMoment p)
    {r : ℝ} (hr : 1 < r) :
    Tendsto (fun m : ℕ => llogLDefect p r ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hs_tend : ∀ s : T, Tendsto (fun m : ℕ =>
      ∑' c : T → ℕ, (p s c).toReal * offspringSize c *
        tailGenSum ((m : ℝ) + 1) r (offspringSize c)) atTop (𝓝 0) := fun s => by
    let bound : (T → ℕ) → ℝ := fun c =>
      (1 / Real.log r) * ((p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c))) +
        (p s c).toReal * offspringSize c
    have hbound_sum : Summable bound :=
      ((hL.2 s).mul_left _).add (hL.1.summable_offspringSize s)
    have hpt : ∀ c : T → ℕ, Tendsto (fun m : ℕ =>
        (p s c).toReal * offspringSize c * tailGenSum ((m : ℝ) + 1) r (offspringSize c))
        atTop (𝓝 0) := fun c => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (offspringSize c))] with m hm
      have hle : offspringSize c ≤ (m : ℝ) + 1 :=
        (Nat.le_ceil _).trans ((by exact_mod_cast hm : (Nat.ceil (offspringSize c) : ℝ) ≤ m).trans
          (by linarith))
      rw [tailGenSum_eq_zero_of_le (by positivity) hr.le hle, mul_zero]
    have hdom : ∀ᶠ m : ℕ in atTop, ∀ c : T → ℕ,
        ‖(p s c).toReal * offspringSize c *
          tailGenSum ((m : ℝ) + 1) r (offspringSize c)‖ ≤ bound c := by
      refine Eventually.of_forall fun m c => ?_
      have hnn : 0 ≤ (p s c).toReal * offspringSize c *
          tailGenSum ((m : ℝ) + 1) r (offspringSize c) :=
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
          (tailGenSum_nonneg _ r _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle := (summable_and_tailGenSum_le (A := (m : ℝ) + 1) (x := offspringSize c)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) hr).2
      calc (p s c).toReal * offspringSize c * tailGenSum ((m : ℝ) + 1) r (offspringSize c)
          ≤ (p s c).toReal * offspringSize c *
              (Real.log (max 1 (offspringSize c)) / Real.log r + 1) :=
            mul_le_mul_of_nonneg_left hle
              (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
        _ = bound c := by dsimp only [bound]; ring
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  simpa [llogLDefect] using tendsto_finsetSum univ fun s _ => hs_tend s

/-! #### General Step Sums & Level-Dependent Offspring Truncation on `GWSpc T` -/

theorem measurable_sum_range_real {Ω : Type*} {m : MeasurableSpace Ω} {N : Ω → ℕ}
    (hN : Measurable[m] N) {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable[m] (f k)) :
    Measurable[m] (fun ω => ∑ k ∈ range (N ω), f k ω) := by
  intro S hS
  have heq : (fun ω => ∑ k ∈ range (N ω), f k ω) ⁻¹' S =
      ⋃ l : ℕ, (N ⁻¹' {l}) ∩ ((fun ω => ∑ k ∈ range l, f k ω) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨N ω, rfl, h⟩, fun ⟨l, hl, h⟩ => hl ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun l =>
    (hN (measurableSet_singleton l)).inter ((Finset.measurable_sum (range l) fun k _ => hf k) hS)

/-- Additive step functional `∑ s, ∑ k < gwZ z₀ n ω s, φ s (gwOffspring (n, s, k) ω)` on `GWSpc T`.
-/
def gwStepSum (φ : T → (T → ℕ) → ℝ) (z₀ : T → ℕ) (n : ℕ) (ω : GWSpc T) : ℝ :=
  ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), φ s (gwOffspring (n, s, k) ω)

omit [DecidableEq T] in
theorem measurable_gwStepSum_filt (φ : T → (T → ℕ) → ℝ) (z₀ : T → ℕ) (n : ℕ) :
    Measurable[gwFiltration T (n + 1)] (gwStepSum φ z₀ n) := by
  refine Finset.measurable_sum univ fun s _ => ?_
  have hN : Measurable[gwFiltration T (n + 1)] (fun ω => gwZ z₀ n ω s) :=
    (measurable_comp_at (measurable_pi_apply s) (measurable_gwZ z₀ n)).mono
      ((gwFiltration T).mono (Nat.le_succ n)) le_rfl
  have hξ : ∀ k, Measurable[gwFiltration T (n + 1)] (fun ω => φ s (gwOffspring (n, s, k) ω)) := by
    intro k
    have hle : MeasurableSpace.comap (gwOffspring (n, s, k)) inferInstance ≤
        gwFiltration T (n + 1) :=
      le_iSup₂ (f := fun (idx : GWIdx T) (_ : idx.1 < n + 1) =>
        MeasurableSpace.comap (gwOffspring idx) inferInstance)
        (n, s, k) (Nat.lt_succ_self n)
    exact measurable_comp_at (g := φ s) (f := gwOffspring (n, s, k))
      Measurable.of_discrete (Measurable.of_comap_le hle)
  exact measurable_sum_range_real hN hξ

omit [DecidableEq T] in
theorem measurable_gwStepSum (φ : T → (T → ℕ) → ℝ) (z₀ : T → ℕ) (n : ℕ) :
    Measurable (gwStepSum φ z₀ n) :=
  (measurable_gwStepSum_filt φ z₀ n).mono ((gwFiltration T).le (n + 1)) le_rfl

omit [DecidableEq T] in
/-- Expectation of a nonnegative `gwStepSum` via `lintegral_gw_disintegrate`. -/
theorem integral_gwStepSum_nonneg {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_nn : ∀ s c, 0 ≤ φ s c)
    (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure) (z₀ : T → ℕ) (n : ℕ) :
    Integrable (gwStepSum φ z₀ n) (gwMeasure p) ∧
      ∫ ω, gwStepSum φ z₀ n ω ∂(gwMeasure p) =
        ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) * ∫ c, φ s c ∂(p s).toMeasure := by
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
  have hstep_nn : ∀ ω, 0 ≤ gwStepSum φ z₀ n ω := fun ω =>
    sum_nonneg fun s _ => sum_nonneg fun _ _ => hφ_nn s _
  let H : (T → ℕ) → GWSpc T → ℝ≥0∞ := fun z ω =>
    ENNReal.ofReal (∑ s, ∑ k ∈ range (z s), φ s (gwOffspring (n, s, k) ω))
  have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
    measurable_comp_at (g := ENNReal.ofReal) ENNReal.measurable_ofReal <|
      Finset.measurable_sum univ fun s _ =>
        Finset.measurable_sum (range (z s)) fun k _ =>
          measurable_comp_at (g := φ s) (f := gwOffspring (n, s, k))
            Measurable.of_discrete (measurable_gwCurrSigma_offspring n s k)
  have hH_lint : ∀ z, ∫⁻ ω', H z ω' ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (z s : ℝ) * ∫ c, φ s c ∂(p s).toMeasure) := fun z => by
    have hξ_int : ∀ s k, Integrable (fun ω' => φ s (gwOffspring (n, s, k) ω')) P := fun s k => by
      have hlaw := hasLaw_gwOffspring p n s k
      dsimp only [P]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hφ_int s)
    have hsum_int : Integrable (fun ω' =>
        ∑ s, ∑ k ∈ range (z s), φ s (gwOffspring (n, s, k) ω')) (gwMeasure p) :=
      integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun k _ => hξ_int s k
    have hval : ∫ ω', (∑ s, ∑ k ∈ range (z s), φ s (gwOffspring (n, s, k) ω')) ∂P =
        ∑ s, (z s : ℝ) * ∫ c, φ s c ∂(p s).toMeasure := by
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun k _ => hξ_int s k]
      refine sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ fun k _ => hξ_int s k]
      have hterm : ∀ k : ℕ, ∫ ω', φ s (gwOffspring (n, s, k) ω') ∂P =
          ∫ c, φ s c ∂(p s).toMeasure := fun k => by
        have hlaw := hasLaw_gwOffspring p n s k
        dsimp only [P]
        rw [← hlaw.map_eq, integral_map (measurable_gwOffspring _).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      simp [hterm]
    rw [← hval]
    exact (ofReal_integral_eq_lintegral_ofReal hsum_int
      (ae_of_all _ fun _ => sum_nonneg fun s _ => sum_nonneg fun _ _ => hφ_nn s _)).symm
  have hlint_eq := lintegral_gw_disintegrate p z₀ n H hH_meas
  simp_rw [hH_lint] at hlint_eq
  have hlin_int : Integrable (fun ω =>
      ∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, φ s c ∂(p s).toMeasure) P :=
    integrable_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _
  have hrhs_eq : ∫⁻ ω, ENNReal.ofReal
      (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, φ s c ∂(p s).toMeasure) ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c, φ s c ∂(p s).toMeasure) := by
    change ∫⁻ ω, ENNReal.ofReal _ ∂P = _
    rw [← ofReal_integral_eq_lintegral_ofReal hlin_int (ae_of_all _ fun ω =>
      sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (hφ_nn s)))]
    rw [integral_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _]
    congr 1
    exact sum_congr rfl fun s _ => integral_mul_const _ _
  rw [hrhs_eq] at hlint_eq
  have hint : Integrable (gwStepSum φ z₀ n) P := by
    refine ⟨(measurable_gwStepSum φ z₀ n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hstep_nn)]
    change ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) < ∞
    rw [hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hstep_nn)
  change ENNReal.ofReal _ = ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) at h1
  rw [hlint_eq] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hstep_nn)
    (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (hφ_nn s)))).1 h1

omit [DecidableEq T] in
/-- Conditional expectation (`= 0`) and $L^2$ second-moment bound for centered `gwStepSum`. -/
theorem condExp_and_sq_gwStepSum_centered {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    Integrable (gwStepSum φc z₀ n) (gwMeasure p) ∧
      Integrable (fun ω => (gwStepSum φc z₀ n ω) ^ 2) (gwMeasure p) ∧
      (gwMeasure p)[gwStepSum φc z₀ n | gwFiltration T n] =ᵐ[gwMeasure p] 0 ∧
      ∫ ω, (gwStepSum φc z₀ n ω) ^ 2 ∂(gwMeasure p) ≤
        ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
          ∫ c, (φ s c) ^ 2 ∂(p s).toMeasure := by
  classical
  intro φc
  set P := gwMeasure p
  set μφ : T → ℝ := fun s => ∫ c', φ s c' ∂(p s).toMeasure
  have hgw := canonical_multitypeGW hp1 z₀
  have hφc_sq_int : ∀ s, Integrable (fun c => (φc s c) ^ 2) (p s).toMeasure := fun s =>
    integrable_sub_sq Measurable.of_discrete.aestronglyMeasurable aestronglyMeasurable_const
      (hφ2_int s) (integrable_const _)
  -- Step 1: Fixed-`z` centered variance identity via `iIndepFun`
  have hdet_sq : ∀ z : T → ℕ,
      ∫ ω, (∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)) ^ 2 ∂(gwMeasure p) =
        ∑ s, (z s : ℝ) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure := fun z => by
    let g : (Σ s : T, Fin (z s)) → (T → ℕ) → ℝ := fun j c => φc j.1 c
    let Y : (Σ s : T, Fin (z s)) → GWSpc T → ℝ := fun j ω => g j (gwOffspring (gwStepEmb n z j) ω)
    have hrew : (fun ω => (∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)) ^ 2) =
        fun ω => (∑ j : (Σ s : T, Fin (z s)), Y j ω) ^ 2 := by
      ext ω; congr 1; rw [Fintype.sum_sigma]
      exact sum_congr rfl fun s _ => (Fin.sum_univ_eq_sum_range _ (z s)).symm
    have hind_Y : iIndepFun Y P :=
      ((iIndepFun_gwOffspring p).precomp (gwStepEmb_injective n z)).comp g
        (fun _ => Measurable.of_discrete)
    have hY_meas : ∀ j, AEStronglyMeasurable (Y j) P := fun j =>
      (measurable_comp_at (g := g j) (f := gwOffspring (gwStepEmb n z j))
        Measurable.of_discrete (measurable_gwOffspring _)).aestronglyMeasurable
    have hY_sq : ∀ j, Integrable (fun ω => (Y j ω) ^ 2) P := fun j => by
      have hlaw := hasLaw_gwOffspring p n j.1 j.2.val
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hφc_sq_int j.1)
    have hY_mean0 : ∀ j, ∫ ω, Y j ω ∂(gwMeasure p) = 0 := fun j => by
      have hlaw := hasLaw_gwOffspring p n j.1 j.2.val
      change ∫ ω, g j (gwOffspring (n, j.1, j.2.val) ω) ∂(gwMeasure p) = 0
      rw [← integral_map (measurable_gwOffspring _).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hlaw.map_eq]
      simp only [g, φc]
      rw [integral_sub (hφ_int j.1) (integrable_const _), integral_const]
      simp
    have hexp : (fun ω => (∑ j, Y j ω) ^ 2) = fun ω => ∑ j₁, ∑ j₂, Y j₁ ω * Y j₂ ω := by
      ext ω; rw [sq, sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
    dsimp only [P] at hY_meas hY_sq hind_Y
    rw [hrew, hexp, integral_finsetSum _ fun j₁ _ =>
      integrable_finsetSum _ fun j₂ _ => integrable_mul_of_sq_integrable (hY_meas j₁) (hY_meas j₂)
        (hY_sq j₁) (hY_sq j₂)]
    have hdiag : ∀ j₁ : (Σ s : T, Fin (z s)),
        ∫ ω, (∑ j₂, Y j₁ ω * Y j₂ ω) ∂(gwMeasure p) = ∫ ω, (Y j₁ ω) ^ 2 ∂(gwMeasure p) := fun j₁ => by
      rw [integral_finsetSum _ fun j₂ _ =>
        integrable_mul_of_sq_integrable (hY_meas j₁) (hY_meas j₂) (hY_sq j₁) (hY_sq j₂)]
      rw [sum_eq_single j₁]
      · exact integral_congr_ae (ae_of_all _ fun _ => by ring)
      · intro j₂ _ hj
        rw [(hind_Y.indepFun hj.symm).integral_fun_mul_eq_mul_integral (hY_meas j₁) (hY_meas j₂),
          hY_mean0 j₁, zero_mul]
      · simp
    simp only [hdiag]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun s _ => ?_
    have hvar : ∀ k : Fin (z s), ∫ ω, (Y ⟨s, k⟩ ω) ^ 2 ∂(gwMeasure p) =
        ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure := fun k => by
      have hlaw := hasLaw_gwOffspring p n s k.val
      let g2 : (T → ℕ) → ℝ := fun c => (φc s c) ^ 2
      change ∫ ω, g2 (gwOffspring (n, s, k.val) ω) ∂(gwMeasure p) = ∫ c, g2 c ∂(p s).toMeasure
      rw [← hlaw.map_eq, integral_map (measurable_gwOffspring _).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    simp [hvar]
  -- Step 2: Disintegrate `H z ω = ENNReal.ofReal ((∑_{s,k} φc) ^ 2)`
  let H : (T → ℕ) → GWSpc T → ℝ≥0∞ := fun z ω =>
    ENNReal.ofReal ((∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)) ^ 2)
  have hH_meas : ∀ z, Measurable[gwCurrSigma T n] (H z) := fun z =>
    measurable_comp_at (g := ENNReal.ofReal) ENNReal.measurable_ofReal <|
      measurable_sq_at <|
        Finset.measurable_sum univ fun s _ =>
          Finset.measurable_sum (range (z s)) fun k _ =>
            measurable_comp_at (g := φc s) (f := gwOffspring (n, s, k))
              Measurable.of_discrete (measurable_gwCurrSigma_offspring n s k)
  have hH_lint : ∀ z, ∫⁻ ω', H z ω' ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (z s : ℝ) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure) := fun z => by
    rw [← hdet_sq z]
    have hξ_asm : ∀ s k, AEStronglyMeasurable (fun ω => φc s (gwOffspring (n, s, k) ω)) P :=
      fun s k => (measurable_comp_at (g := φc s) (f := gwOffspring (n, s, k))
        Measurable.of_discrete (measurable_gwOffspring _)).aestronglyMeasurable
    have hξ_sq : ∀ s k, Integrable (fun ω => (φc s (gwOffspring (n, s, k) ω)) ^ 2) P := fun s k => by
      have hlaw := hasLaw_gwOffspring p n s k
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hφc_sq_int s)
    have hint_sum : Integrable (fun ω =>
        (∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)) ^ 2) (gwMeasure p) :=
      integrable_finset_sum_sq univ
        (fun s _ => (range (z s)).aestronglyMeasurable_fun_sum fun k _ => hξ_asm s k)
        (fun s _ => integrable_finset_sum_sq (range (z s))
          (fun k _ => hξ_asm s k) (fun k _ => hξ_sq s k))
    exact (ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hlint_eq := lintegral_gw_disintegrate p z₀ n H hH_meas
  simp_rw [hH_lint] at hlint_eq
  have hlin_int : Integrable (fun ω =>
      ∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure) P :=
    integrable_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _
  have hrhs_eq : ∫⁻ ω, ENNReal.ofReal
      (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure) ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) *
        ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure) := by
    change ∫⁻ ω, ENNReal.ofReal _ ∂P = _
    rw [← ofReal_integral_eq_lintegral_ofReal hlin_int (ae_of_all _ fun ω =>
      sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))]
    rw [integral_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _]
    congr 1
    exact sum_congr rfl fun s _ => integral_mul_const _ _
  rw [hrhs_eq] at hlint_eq
  have hsq_int : Integrable (fun ω => (gwStepSum φc z₀ n ω) ^ 2) P := by
    refine ⟨((measurable_gwStepSum φc z₀ n).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    change ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) < ∞
    rw [hlint_eq]
    exact ENNReal.ofReal_lt_top
  have h1_int : Integrable (gwStepSum φc z₀ n) P :=
    integrable_of_sq_integrable (measurable_gwStepSum φc z₀ n).aestronglyMeasurable hsq_int
  -- Step 3: Conditional expectation is 0 via `condExp_gw_disintegrate`
  have hce : (gwMeasure p)[gwStepSum φc z₀ n | gwFiltration T n] =ᵐ[gwMeasure p] 0 := by
    let Hlin : (T → ℕ) → GWSpc T → ℝ := fun z ω =>
      ∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)
    have hHlin_meas : ∀ z, Measurable[gwCurrSigma T n] (Hlin z) := fun z =>
      Finset.measurable_sum univ fun s _ =>
        Finset.measurable_sum (range (z s)) fun k _ =>
          measurable_comp_at (g := φc s) (f := gwOffspring (n, s, k))
            Measurable.of_discrete (measurable_gwCurrSigma_offspring n s k)
    have hHlin_zero : ∀ z, ∫ ω', Hlin z ω' ∂(gwMeasure p) = 0 := fun z => by
      have hξ_int : ∀ s k, Integrable (fun ω' => φc s (gwOffspring (n, s, k) ω')) (gwMeasure p) :=
        fun s k => by
          have hlaw := hasLaw_gwOffspring p n s k
          have hc : Integrable (φc s) (p s).toMeasure := (hφ_int s).sub (integrable_const _)
          exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
            (measurable_gwOffspring _).aemeasurable).1 (hlaw.map_eq ▸ hc)
      simp only [Hlin]
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun k _ => hξ_int s k]
      refine sum_eq_zero fun s _ => ?_
      rw [integral_finsetSum _ fun k _ => hξ_int s k]
      refine sum_eq_zero fun k _ => ?_
      have hlaw := hasLaw_gwOffspring p n s k
      rw [← integral_map (measurable_gwOffspring _).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hlaw.map_eq]
      simp only [φc]
      rw [integral_sub (hφ_int s) (integrable_const _), integral_const]
      simp
    have hμ_int : Integrable (fun ω => ∫ ω', Hlin (gwZ z₀ n ω) ω' ∂(gwMeasure p)) (gwMeasure p) := by
      simp_rw [hHlin_zero]
      exact integrable_const (0 : ℝ)
    have hdis := condExp_gw_disintegrate p z₀ n Hlin hHlin_meas h1_int hμ_int
    exact hdis.trans (ae_of_all _ fun ω => hHlin_zero (gwZ z₀ n ω))
  -- Step 4: Variance ≤ second moment `E[(φ - μφ)²] ≤ E[φ²]`
  have hsq_val : ∫ ω, (gwStepSum φc z₀ n ω) ^ 2 ∂(gwMeasure p) =
      ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)
    change ENNReal.ofReal _ = ∫⁻ ω, H (gwZ z₀ n ω) ω ∂(gwMeasure p) at h1
    rw [hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
      (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))).1 h1
  refine ⟨h1_int, hsq_int, hce, ?_⟩
  rw [hsq_val]
  refine sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => Nat.cast_nonneg _)
  have hexp_var : ∀ c, (φc s c) ^ 2 = ((φ s c) ^ 2 - 2 * μφ s * φ s c) + (μφ s) ^ 2 :=
    fun _ => by simp only [φc, μφ]; ring
  have hi1 : Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure := hφ2_int s
  have hi2 : Integrable (fun c => 2 * μφ s * φ s c) (p s).toMeasure := (hφ_int s).const_mul _
  have hi12 : Integrable (fun c => (φ s c) ^ 2 - 2 * μφ s * φ s c) (p s).toMeasure := hi1.sub hi2
  have hi3 : Integrable (fun _ : T → ℕ => (μφ s) ^ 2) (p s).toMeasure := integrable_const _
  simp_rw [hexp_var]
  rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have hμ_def : ∫ a, φ s a ∂(p s).toMeasure = μφ s := rfl
  rw [hμ_def]
  nlinarith [sq_nonneg (μφ s)]

/-! #### Martingale-Difference Orthogonality & Almost-Sure Summable Decay Helpers -/

theorem integral_sum_Ico_sq_of_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ → Ω → ℝ}
    (hd_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_sq : ∀ k, Integrable (fun ω => (d k ω) ^ 2) P)
    (hd_int : ∀ k, Integrable (d k) P)
    (hd_ce : ∀ k, P[d k | ℱ k] =ᵐ[P] 0) {n m : ℕ} (hnm : n ≤ m) :
    ∫ ω, (∑ k ∈ Finset.Ico n m, d k ω) ^ 2 ∂P =
      ∑ k ∈ Finset.Ico n m, ∫ ω, (d k ω) ^ 2 ∂P := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    let g : Ω → ℝ := fun ω => ∑ j ∈ Finset.Ico n k, d j ω
    have hg_sm : StronglyMeasurable[ℱ k] g := by
      refine (Finset.measurable_sum (Finset.Ico n k) fun j hj => ?_).stronglyMeasurable
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_Ico.1 hj).2
      exact ((hd_sm j).mono (ℱ.mono hjk)).measurable
    have hg_asm : AEStronglyMeasurable g P := (hg_sm.mono (ℱ.le k)).aestronglyMeasurable
    have hd_asm : AEStronglyMeasurable (d k) P :=
      ((hd_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable
    have hg_sq : Integrable (fun ω => (g ω) ^ 2) P :=
      integrable_finset_sum_sq (Finset.Ico n k)
        (fun j _ => ((hd_sm j).mono (ℱ.le (j + 1))).aestronglyMeasurable)
        (fun j _ => hd_sq j)
    have hgd_int : Integrable (g * d k) P :=
      integrable_mul_of_sq_integrable hg_asm hd_asm hg_sq (hd_sq k)
    have hce_gd : P[g * d k | ℱ k] =ᵐ[P] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hg_sm hgd_int (hd_int k)).trans ?_
      filter_upwards [hd_ce k] with ω hω
      simp [hω]
    have hcross : ∫ ω, g ω * d k ω ∂P = 0 := by
      change ∫ ω, (g * d k) ω ∂P = 0
      rw [← integral_condExp (ℱ.le k), integral_congr_ae hce_gd]
      simp
    have hstep : ∀ ω, (∑ j ∈ Finset.Ico n (k + 1), d j ω) ^ 2 =
        ((g ω) ^ 2 + 2 * (g ω * d k ω)) + (d k ω) ^ 2 := fun ω => by
      rw [Finset.sum_Ico_succ_top hik]
      dsimp only [g]
      ring
    have h2_int : Integrable (fun ω => 2 * (g ω * d k ω)) P := hgd_int.const_mul 2
    have h12_int : Integrable (fun ω => (g ω) ^ 2 + 2 * (g ω * d k ω)) P := hg_sq.add h2_int
    simp_rw [hstep]
    rw [integral_add h12_int (hd_sq k), integral_add hg_sq h2_int,
      integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_Ico_succ_top hik, ← ih]

theorem ae_tendsto_zero_of_summable_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf_int : ∀ n, Integrable (f n) P)
    (hsum : Summable fun n => ∫ ω, f n ω ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (f n ω)
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp (hf_meas n)
  have hlt_top : ∫⁻ ω, (∑' n, g n ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n => (hg_meas n).aemeasurable]
    have heq : ∀ n, ∫⁻ ω, g n ω ∂P = ENNReal.ofReal (∫ ω, f n ω ∂P) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hf_int n) (ae_of_all _ (hf_nn n))).symm
    simp only [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hf_nn n)) hsum]
    exact ENNReal.ofReal_lt_top
  refine (ae_lt_top (Measurable.tsum hg_meas) hlt_top.ne).mono fun ω hω => ?_
  have hnn : Summable (fun n => (f n ω).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hω.ne
  have hsum_ω : Summable (fun n => f n ω) :=
    (NNReal.summable_coe.2 hnn).congr fun n => Real.coe_toNNReal _ (hf_nn n ω)
  exact hsum_ω.tendsto_atTop_zero

/-- Deterministic geometric convolution decay: if `0 ≤ ρ < 1` and `u k ≥ 0`, `u k → 0`, then
`∑ k ∈ range n, ρ ^ (n - 1 - k) * u k → 0` as `n → ∞`. -/
theorem tendsto_geom_conv_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {u : ℕ → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range n, ρ ^ (n - 1 - k) * u k) atTop (𝓝 0) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ((1 - ρ) * (ε / 2)) (mul_pos h1ρ (half_pos hε))
  set B := ∑ k ∈ range N, u k
  have hB0 : 0 ≤ B := sum_nonneg fun k _ => hu0 k
  have hpow0 : Tendsto (fun m : ℕ => B * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul B
  rw [Metric.tendsto_atTop] at hpow0
  obtain ⟨M₀, hM₀⟩ := hpow0 (ε / 2) (half_pos hε)
  refine ⟨N + M₀ + 1, fun n hn => ?_⟩
  have hnn : 0 ≤ ∑ k ∈ range n, ρ ^ (n - 1 - k) * u k :=
    sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0 _) (hu0 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsplit : ∑ k ∈ range n, ρ ^ (n - 1 - k) * u k ≤
      B * ρ ^ (n - N) + ((1 - ρ) * (ε / 2)) * ∑ k ∈ range n, ρ ^ (n - 1 - k) := by
    calc ∑ k ∈ range n, ρ ^ (n - 1 - k) * u k
        ≤ ∑ k ∈ range n, ((if k < N then ρ ^ (n - N) * u k else 0) +
            ρ ^ (n - 1 - k) * ((1 - ρ) * (ε / 2))) := by
          refine sum_le_sum fun k hk => ?_
          by_cases hkN : k < N
          · simp only [hkN, ite_true]
            have hexp_ge : n - N ≤ n - 1 - k := by omega
            have hpow_le : ρ ^ (n - 1 - k) ≤ ρ ^ (n - N) :=
              pow_le_pow_of_le_one hρ0 hρ1.le hexp_ge
            have h1 := mul_le_mul_of_nonneg_right hpow_le (hu0 k)
            have h2 : 0 ≤ ρ ^ (n - 1 - k) * ((1 - ρ) * (ε / 2)) :=
              mul_nonneg (pow_nonneg hρ0 _) (mul_pos h1ρ (half_pos hε)).le
            linarith
          · simp only [hkN, ite_false, zero_add]
            have hle : u k ≤ (1 - ρ) * (ε / 2) := by
              have hd := (hN k (not_lt.1 hkN)).le
              rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 k)] at hd
            exact mul_le_mul_of_nonneg_left hle (pow_nonneg hρ0 _)
      _ = B * ρ ^ (n - N) + ((1 - ρ) * (ε / 2)) * ∑ k ∈ range n, ρ ^ (n - 1 - k) := by
          rw [sum_add_distrib, ← sum_mul, mul_comm (∑ k ∈ range n, ρ ^ (n - 1 - k))]
          congr 1
          rw [← sum_filter]
          have hfilt : (range n).filter (· < N) = range N := by
            ext k; simp only [mem_filter, mem_range]; omega
          rw [hfilt, ← mul_sum, mul_comm]
  have hgeom : ∑ k ∈ range n, ρ ^ (n - 1 - k) ≤ (1 - ρ)⁻¹ := by
    rw [Finset.sum_range_reflect (fun m => ρ ^ m) n, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (range n) fun m _ => pow_nonneg hρ0 m
  have h1_lt : B * ρ ^ (n - N) < ε / 2 := by
    have hm := hM₀ (n - N) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB0 (pow_nonneg hρ0 _))] at hm
  have h2_le : ((1 - ρ) * (ε / 2)) * ∑ k ∈ range n, ρ ^ (n - 1 - k) ≤ ε / 2 := by
    calc ((1 - ρ) * (ε / 2)) * ∑ k ∈ range n, ρ ^ (n - 1 - k)
        ≤ ((1 - ρ) * (ε / 2)) * (1 - ρ)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (mul_pos h1ρ (half_pos hε)).le
      _ = ε / 2 := by field_simp [h1ρ.ne']
  linarith

/-! #### Truncated & Tail Step Increment Estimates at Cutoff `A * r ^ n` -/

/-- Truncated offspring coordinate at generation `n` and cutoff `A`:
`(c t : ℝ)` if `offspringSize c ≤ A * r ^ n`, else `0`. -/
noncomputable def truncFn (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) : ℝ :=
  if offspringSize c ≤ A * r ^ n then (c t : ℝ) else 0

/-- Tail offspring coordinate at generation `n` and cutoff `A`:
`(c t : ℝ)` if `A * r ^ n < offspringSize c`, else `0`. -/
noncomputable def tailFn (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) : ℝ :=
  if A * r ^ n < offspringSize c then (c t : ℝ) else 0

omit [DecidableEq T] in
theorem truncFn_add_tailFn (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) :
    truncFn A r n t c + tailFn A r n t c = (c t : ℝ) := by
  simp only [truncFn, tailFn]
  rcases le_or_gt (offspringSize c) (A * r ^ n) with h | h
  · simp [h, not_lt.2 h]
  · simp [not_le.2 h, h]

omit [DecidableEq T] in
theorem truncFn_nonneg_and_le (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) :
    0 ≤ truncFn A r n t c ∧ truncFn A r n t c ≤ max 0 (A * r ^ n) := by
  refine ⟨by simp only [truncFn]; split_ifs <;> positivity, ?_⟩
  simp only [truncFn]
  split_ifs with h
  · exact ((coord_le_offspringSize c t).trans h).trans (le_max_right _ _)
  · exact le_max_left 0 _

omit [DecidableEq T] in
theorem integrable_and_sq_truncFn (p : T → PMF (T → ℕ)) (A r : ℝ) (n : ℕ) (s t : T) :
    Integrable (truncFn A r n t) (p s).toMeasure ∧
      Integrable (fun c => (truncFn A r n t c) ^ 2) (p s).toMeasure := by
  set B := max 0 (A * r ^ n)
  have hb := truncFn_nonneg_and_le A r n t
  refine ⟨(integrable_const B).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun c => by rw [Real.norm_eq_abs, abs_of_nonneg (hb c).1]; exact (hb c).2),
    (integrable_const (B ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hb c).1 (hb c).2 2)⟩

omit [DecidableEq T] in
theorem integrable_tailFn {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (n : ℕ) (s t : T) :
    Integrable (tailFn A r n t) (p s).toMeasure := by
  refine (hp1 s t).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun c => ?_)
  simp only [tailFn]
  split_ifs <;> simp

omit [DecidableEq T] in
/-- Exact decomposition of scaled step noise `ksDelta (gwZ z₀)` at cutoff `A`:
`ksDelta = truncCentered / r^(n+1) + tailStep / r^(n+1) - tailDrift / r^(n+1)`. -/
theorem ksDelta_gwZ_decomp {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (n : ℕ) (ω : GWSpc T) (t : T) :
    ksDelta (gwZ z₀) (offspringMean p) r n ω t =
      gwStepSum (fun s c => truncFn A r n t c - ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω /
          r ^ (n + 1) +
        gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1) -
        (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1) := by
  have hM_split : ∀ s, offspringMean p s t =
      (∫ c', truncFn A r n t c' ∂(p s).toMeasure) +
        ∫ c', tailFn A r n t c' ∂(p s).toMeasure := fun s => by
    rw [offspringMean, of_apply,
      ← integral_add (integrable_and_sq_truncFn p A r n s t).1 (integrable_tailFn hp1 A r n s t)]
    exact integral_congr_ae (ae_of_all _ fun c => (truncFn_add_tailFn A r n t c).symm)
  have hstep : (gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * offspringMean p s t =
      gwStepSum (fun s c => truncFn A r n t c - ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω +
        gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω -
        ∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure := by
    simp only [gwZ, Nat.cast_sum, gwStepSum, hM_split, mul_add, sum_add_distrib,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hsum_add : ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), (gwOffspring (n, s, k) ω t : ℝ) =
        ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), truncFn A r n t (gwOffspring (n, s, k) ω) +
          ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), tailFn A r n t (gwOffspring (n, s, k) ω) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => (truncFn_add_tailFn A r n t _).symm
    linarith
  rw [ksDelta, hstep, sub_div, add_div]

/-- **Key Estimate 1 (Truncated $L^2$ step variance summable under first moments alone!)**:
for any `0 < A`, `1 < r`, and `HasFirstMoment p`, the scaled centered truncated step increments
have summable $L^2$ norms across all generations `n : ℕ`. -/
theorem summable_truncCentered_div_sq [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp1 : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 0 < A) (z₀ : T → ℕ) (t : T) :
    Summable fun n : ℕ =>
      ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
        ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 ∂(gwMeasure p) := by
  have : Countable (T → ℕ) := inferInstance
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
  set C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  set a : ℕ → ℝ := fun n =>
    ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
      ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 ∂P
  have ha_nn : ∀ n, 0 ≤ a n := fun _ => integral_nonneg fun _ => sq_nonneg _
  -- Bound each `a n` using `condExp_and_sq_gwStepSum_centered` and `E[gwZ n s] ≤ C₀ * r^n`
  have ha_le : ∀ n, a n ≤
      (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
        (p s c).toReal * ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
          (offspringSize c) ^ 2) := fun n => by
    have hstep := condExp_and_sq_gwStepSum_centered hp1
      (fun s => (integrable_and_sq_truncFn p A r n s t).1)
      (fun s => (integrable_and_sq_truncFn p A r n s t).2) z₀ n
    have hdiv_eq : a n = ((r ^ (n + 1)) ^ 2)⁻¹ *
        ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
          ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω) ^ 2 ∂P := by
      dsimp only [a]
      have he : ∀ ω, (gwStepSum (fun s c => truncFn A r n t c -
          ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 =
          ((r ^ (n + 1)) ^ 2)⁻¹ * (gwStepSum (fun s c => truncFn A r n t c -
            ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω) ^ 2 :=
        fun _ => by rw [div_pow, div_eq_inv_mul]
      simp_rw [he]
      exact integral_const_mul _ _
    have hZ_le : ∀ s, ∫ ω, (gwZ z₀ n ω s : ℝ) ∂P ≤ C₀ * r ^ n := fun s =>
      (single_le_sum (f := fun u => ∫ ω, (gwZ z₀ n ω u : ℝ) ∂P)
        (fun _ _ => integral_nonneg fun _ => Nat.cast_nonneg _) (mem_univ s)).trans
        (hgw.sum_integral_Z_le htr n)
    have hφ2_le : ∀ s, ∫ c, (truncFn A r n t c) ^ 2 ∂(p s).toMeasure ≤
        ∑' c : T → ℕ, (p s c).toReal *
          (if offspringSize c ≤ A * r ^ n then (offspringSize c) ^ 2 else 0) := fun s => by
      let g : (T → ℕ) → ℝ := fun c =>
        if offspringSize c ≤ A * r ^ n then (offspringSize c) ^ 2 else 0
      have hg_nn : ∀ c, 0 ≤ g c := fun c => by dsimp only [g]; split_ifs <;> positivity
      have hg_int : Integrable g (p s).toMeasure := by
        refine (integrable_const ((A * r ^ n) ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun c => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn c)]
        dsimp only [g]
        split_ifs with h
        · exact pow_le_pow_left₀ (offspringSize_nonneg c) h 2
        · positivity
      have hpw : ∀ c, (truncFn A r n t c) ^ 2 ≤ g c := fun c => by
        dsimp only [truncFn, g]
        split_ifs with h
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (coord_le_offspringSize c t) 2
        · norm_num
      calc ∫ c, (truncFn A r n t c) ^ 2 ∂(p s).toMeasure
          ≤ ∫ c, g c ∂(p s).toMeasure :=
            integral_mono (integrable_and_sq_truncFn p A r n s t).2 hg_int hpw
        _ = ∑' c, (p s c).toReal * g c :=
            pmf_integral_nonneg_eq_tsum (p s) hg_nn
              ((pmf_integrable_nonneg_iff_summable (p s) hg_nn).1 hg_int)
    have hsum_step : ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c, (truncFn A r n t c) ^ 2 ∂(p s).toMeasure ≤
        (C₀ * r ^ n) * ∑ s : T, ∑' c : T → ℕ,
          (p s c).toReal * (if offspringSize c ≤ A * r ^ n then (offspringSize c) ^ 2 else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => mul_le_mul (hZ_le s) (hφ2_le s)
        (integral_nonneg fun _ => sq_nonneg _)
        (mul_nonneg hC₀_nn (pow_nonneg htr.pos.le n))
    rw [hdiv_eq]
    have hnn_inv : 0 ≤ ((r ^ (n + 1)) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (hstep.2.2.2.trans hsum_step) hnn_inv
    refine h1.trans_eq ?_
    have hr0 : r ≠ 0 := htr.pos.ne'
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0
    have hscale : ((r ^ (n + 1)) ^ 2)⁻¹ * (C₀ * r ^ n) = (C₀ / r ^ 2) * (r⁻¹) ^ n := by
      rw [inv_pow, pow_succ]
      field_simp [hr0, hrn]
      ring
    rw [← mul_assoc, hscale, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun c => ?_
    split_ifs <;> ring
  -- Swap `∑' n` and `∑' c` in `ℝ≥0∞` via `ENNReal.tsum_comm` and apply `tsum_trunc_sq_le`
  set B := (C₀ / r ^ 2) * ((r / (r - 1)) * A) *
    ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c
  have hB_nn : 0 ≤ B := by
    have hr_sub : 0 ≤ r - 1 := (sub_pos.2 hr).le
    refine mul_nonneg (mul_nonneg (div_nonneg hC₀_nn (sq_nonneg r)) (by positivity))
      (sum_nonneg fun s _ => tsum_nonneg fun c =>
        mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
  refine (summable_and_tsum_le_of_ennreal ha_nn hB_nn ?_).1
  calc ∑' n : ℕ, ENNReal.ofReal (a n)
      ≤ ∑' n : ℕ, ENNReal.ofReal ((C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
          (p s c).toReal * ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
            (offspringSize c) ^ 2)) :=
        tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (ha_le n))
    _ = ENNReal.ofReal (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ, ∑' n : ℕ,
          ENNReal.ofReal ((p s c).toReal *
            ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2)) := by
        have hrew : ∀ n : ℕ, ENNReal.ofReal ((C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
            (p s c).toReal * ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
              (offspringSize c) ^ 2)) =
            ENNReal.ofReal (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
              ENNReal.ofReal ((p s c).toReal *
                ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
                  (offspringSize c) ^ 2)) := fun n => by
          have hc_sum : ∀ s : T, Summable fun c : T → ℕ =>
              (p s c).toReal * ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
                (offspringSize c) ^ 2) := fun s => by
            have hb : Summable fun c : T → ℕ => (p s c).toReal * ((r⁻¹) ^ n * (A * r ^ n) ^ 2) :=
              (pmf_integrable_nonneg_iff_summable (p s) (fun _ => by positivity)).1
                (integrable_const _)
            refine Summable.of_nonneg_of_le (fun c => by split_ifs <;> positivity) (fun c => ?_) hb
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with h
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (offspringSize_nonneg c) h 2)
                (pow_nonneg (inv_nonneg.2 htr.pos.le) n)
            · rw [zero_mul]; positivity
          rw [ENNReal.ofReal_mul (div_nonneg hC₀_nn (sq_nonneg r)),
            ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun c =>
              by split_ifs <;> positivity]
          congr 1
          exact sum_congr rfl fun s _ =>
            ENNReal.ofReal_tsum_of_nonneg (fun c => by split_ifs <;> positivity) (hc_sum s)
        simp_rw [hrew]
        rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
        congr 1
        exact sum_congr rfl fun s _ => _root_.tsum_comm
    _ ≤ ENNReal.ofReal B := by
        have hinner : ∀ (s : T) (c : T → ℕ),
            (∑' n : ℕ, ENNReal.ofReal ((p s c).toReal *
              ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2))) ≤
              ENNReal.ofReal (((r / (r - 1)) * A) * ((p s c).toReal * offspringSize c)) := by
          intro s c
          have hgeom := tsum_trunc_sq_le hA hr (offspringSize_nonneg c)
          have hsum_c : Summable fun n : ℕ => (p s c).toReal *
              ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2) :=
            hgeom.1.mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> positivity) hsum_c,
            tsum_mul_left]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (p s c).toReal * ∑' n : ℕ,
                (if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2
              ≤ (p s c).toReal * ((r / (r - 1)) * A * offspringSize c) :=
                mul_le_mul_of_nonneg_left hgeom.2 ENNReal.toReal_nonneg
            _ = ((r / (r - 1)) * A) * ((p s c).toReal * offspringSize c) := by ring
        calc ENNReal.ofReal (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ, ∑' n : ℕ,
              ENNReal.ofReal ((p s c).toReal *
                ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2))
            ≤ ENNReal.ofReal (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
                ENNReal.ofReal (((r / (r - 1)) * A) * ((p s c).toReal * offspringSize c)) :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum fun s _ => tsum_le_tsum (hinner s)) zero_le
          _ = ENNReal.ofReal B := by
              have hr_sub : 0 ≤ r - 1 := (sub_pos.2 hr).le
              have hs_eq : ∀ s : T, (∑' c : T → ℕ,
                  ENNReal.ofReal (((r / (r - 1)) * A) * ((p s c).toReal * offspringSize c))) =
                  ENNReal.ofReal (((r / (r - 1)) * A) *
                    ∑' c : T → ℕ, (p s c).toReal * offspringSize c) := fun s => by
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun c => mul_nonneg (by positivity)
                  (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c)))
                  ((hp1.summable_offspringSize s).mul_left _), tsum_mul_left]
              simp_rw [hs_eq]
              rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (by positivity)
                (tsum_nonneg fun c => mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c)),
                ← ENNReal.ofReal_mul (div_nonneg hC₀_nn (sq_nonneg r)), ← mul_sum]
              congr 1
              dsimp only [B]
              ring

/-- **Key Estimate 2 ($L^1$ tail & drift sums bounded by `llogLDefect p r A`)**:
under `HasLLogLMoment p`, `1 ≤ A`, `1 < r`, both the tail offspring sum and the tail conditional
drift sum are summable over `n : ℕ` with expectation bounded by `(C₀ / r) * llogLDefect p r A`. -/
theorem summable_tail_and_drift_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) / univ.inf' univ_nonempty v
    (∀ n, Integrable (fun ω => gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1))
      (gwMeasure p)) ∧
    (∀ n, Integrable
      (fun ω => (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
      (gwMeasure p)) ∧
    Summable (fun n : ℕ =>
      ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂(gwMeasure p)) ∧
    Summable (fun n : ℕ =>
      ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
        ∂(gwMeasure p)) ∧
    (∑' n : ℕ,
      ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂(gwMeasure p)) ≤
      (C₀ / r) * llogLDefect p r A ∧
    (∑' n : ℕ,
      ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
        ∂(gwMeasure p)) ≤
      (C₀ / r) * llogLDefect p r A := by
  have : Countable (T → ℕ) := inferInstance
  intro C₀
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hL.1 z₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  have htail_nn : ∀ c, 0 ≤ tailFn A r 0 t c := fun c => by simp only [tailFn]; split_ifs <;> positivity
  have hstep_n : ∀ n, Integrable (gwStepSum (fun _ c => tailFn A r n t c) z₀ n) P ∧
      ∫ ω, gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω ∂P =
        ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure :=
    fun n => integral_gwStepSum_nonneg hL.1
      (fun _ c => by simp only [tailFn]; split_ifs <;> positivity)
      (fun s => integrable_tailFn hL.1 A r n s t) z₀ n
  have hint1 : ∀ n, Integrable
      (fun ω => gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) P :=
    fun n => (hstep_n n).1.div_const _
  have hint2 : ∀ n, Integrable
      (fun ω => (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1)) P :=
    fun n => (integrable_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _).div_const _
  -- Both expectations at generation `n` equal `a n`!
  set a : ℕ → ℝ := fun n =>
    (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1)
  have heq1 : ∀ n, ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂P = a n :=
    fun n => by rw [integral_div, (hstep_n n).2]
  have heq2 : ∀ n, ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) *
      ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1)) ∂P = a n := fun n => by
    rw [integral_div, integral_finsetSum _ fun s _ => (hgw.integrable n s).mul_const _]
    congr 1
    exact sum_congr rfl fun s _ => integral_mul_const _ _
  have ha_nn : ∀ n, 0 ≤ a n := fun n =>
    div_nonneg (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg fun c => by simp only [tailFn]; split_ifs <;> positivity))
      (pow_nonneg htr.pos.le _)
  have ha_le : ∀ n, a n ≤ (C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
      (p s c).toReal * offspringSize c * (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := by
    intro n
    have hZ_le : ∀ s, ∫ ω, (gwZ z₀ n ω s : ℝ) ∂P ≤ C₀ * r ^ n := fun s =>
      (single_le_sum (f := fun u => ∫ ω, (gwZ z₀ n ω u : ℝ) ∂P)
        (fun _ _ => integral_nonneg fun _ => Nat.cast_nonneg _) (mem_univ s)).trans
        (hgw.sum_integral_Z_le htr n)
    have htail_le : ∀ s, ∫ c', tailFn A r n t c' ∂(p s).toMeasure ≤
        ∑' c : T → ℕ, (p s c).toReal * offspringSize c *
          (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := fun s => by
      let g : (T → ℕ) → ℝ := fun c =>
        offspringSize c * (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)
      have hg_nn : ∀ c, 0 ≤ g c := fun c =>
        mul_nonneg (offspringSize_nonneg c) (by split_ifs <;> norm_num)
      have hg_int : Integrable g (p s).toMeasure := by
        refine (hL.1.integrable_offspringSize s).mono' Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun c => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn c)]
        dsimp only [g]
        split_ifs <;> simp [offspringSize_nonneg c]
      have hpw : ∀ c, tailFn A r n t c ≤ g c := fun c => by
        dsimp only [tailFn, g]
        split_ifs
        · simpa using coord_le_offspringSize c t
        · norm_num
      calc ∫ c', tailFn A r n t c' ∂(p s).toMeasure
          ≤ ∫ c', g c' ∂(p s).toMeasure :=
            integral_mono (integrable_tailFn hL.1 A r n s t) hg_int hpw
        _ = ∑' c, (p s c).toReal * g c :=
            pmf_integral_nonneg_eq_tsum (p s) hg_nn
              ((pmf_integrable_nonneg_iff_summable (p s) hg_nn).1 hg_int)
        _ = ∑' c, (p s c).toReal * offspringSize c *
              (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) :=
            tsum_congr fun _ => (mul_assoc _ _ _).symm
    have hsum_le : ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure ≤
        (C₀ * r ^ n) * ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c *
          (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => mul_le_mul (hZ_le s) (htail_le s)
        (integral_nonneg fun _ => by simp only [tailFn]; split_ifs <;> positivity)
        (mul_nonneg hC₀_nn (pow_nonneg htr.pos.le n))
    dsimp only [a]
    calc (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1)
        ≤ ((C₀ * r ^ n) * ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c *
            (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) / r ^ (n + 1) :=
          div_le_div_of_nonneg_right hsum_le (pow_nonneg htr.pos.le _)
      _ = (C₀ / r) * ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c *
            (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := by
          have hr0 : r ≠ 0 := htr.pos.ne'
          have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0
          rw [pow_succ]
          field_simp [hr0, hrn]
  have hB_nn : 0 ≤ (C₀ / r) * llogLDefect p r A :=
    mul_nonneg (div_nonneg hC₀_nn htr.pos.le) (llogLDefect_nonneg p r A)
  have ha_tsum : Summable a ∧ (∑' n, a n) ≤ (C₀ / r) * llogLDefect p r A := by
    refine summable_and_tsum_le_of_ennreal ha_nn hB_nn ?_
    calc ∑' n : ℕ, ENNReal.ofReal (a n)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
            (p s c).toReal * offspringSize c *
              (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) :=
          tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (ha_le n))
      _ = ENNReal.ofReal (C₀ / r) * ∑ s : T, ∑' c : T → ℕ, ∑' n : ℕ,
            ENNReal.ofReal ((p s c).toReal * offspringSize c *
              (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) := by
          have hrew : ∀ n : ℕ, ENNReal.ofReal ((C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
              (p s c).toReal * offspringSize c *
                (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) =
              ENNReal.ofReal (C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
                ENNReal.ofReal ((p s c).toReal * offspringSize c *
                  (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) := fun n => by
            have hc_sum : ∀ s : T, Summable fun c : T → ℕ =>
                (p s c).toReal * offspringSize c *
                  (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := fun s =>
              Summable.of_nonneg_of_le
                (fun c => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
                  (by split_ifs <;> norm_num))
                (fun c => by split_ifs <;> simp [mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c)])
                (hL.1.summable_offspringSize s)
            rw [ENNReal.ofReal_mul (div_nonneg hC₀_nn htr.pos.le),
              ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun c =>
                mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
                  (by split_ifs <;> norm_num)]
            congr 1
            exact sum_congr rfl fun s _ =>
              ENNReal.ofReal_tsum_of_nonneg
                (fun c => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
                  (by split_ifs <;> norm_num)) (hc_sum s)
          simp_rw [hrew]
          rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
          congr 1
          exact sum_congr rfl fun s _ => _root_.tsum_comm
      _ = ENNReal.ofReal ((C₀ / r) * llogLDefect p r A) := by
          have hinner : ∀ (s : T) (c : T → ℕ),
              (∑' n : ℕ, ENNReal.ofReal ((p s c).toReal * offspringSize c *
                (if A * r ^ n < offspringSize c then (1 : ℝ) else 0))) =
                ENNReal.ofReal ((p s c).toReal * offspringSize c *
                  tailGenSum A r (offspringSize c)) := fun s c => by
            have hgen := (summable_and_tailGenSum_le (x := offspringSize c) hA hr).1
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
                (by split_ifs <;> norm_num))
              (hgen.mul_left _), tsum_mul_left, tailGenSum]
          simp_rw [hinner]
          have hs_eq : ∀ s : T,
              (∑' c : T → ℕ, ENNReal.ofReal ((p s c).toReal * offspringSize c *
                tailGenSum A r (offspringSize c))) =
                ENNReal.ofReal (∑' c : T → ℕ, (p s c).toReal * offspringSize c *
                  tailGenSum A r (offspringSize c)) := fun s =>
            (ENNReal.ofReal_tsum_of_nonneg
              (fun c => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
                (tailGenSum_nonneg A r _))
              (summable_llogLDefect_term hL hA hr s)).symm
          simp_rw [hs_eq]
          rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun c =>
            mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
              (tailGenSum_nonneg A r _),
            ← ENNReal.ofReal_mul (div_nonneg hC₀_nn htr.pos.le), llogLDefect]
  refine ⟨hint1, hint2, ?_, ?_, ?_, ?_⟩
  · simpa [heq1] using ha_tsum.1
  · simpa [heq2] using ha_tsum.1
  · simpa [heq1] using ha_tsum.2
  · simpa [heq2] using ha_tsum.2

/-! #### Headline $L \log L$ Theorems: $L^1$ Convergence, Mean Conservation, & Kesten–Stigum -/

/-- **$L^1$ convergence of the Perron martingale under `HasLLogLMoment` (`1 < r`)**:
`∫ ω, |W_n ω - W_∞ ω| ∂(gwMeasure p) → 0` as `n → ∞` without any second-moment assumption. -/
theorem tendsto_l1_perronMartingale_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z₀ : T → ℕ) :
    Tendsto (fun n => ∫ ω, |perronMartingale (gwZ z₀) r v n ω -
      perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω| ∂(gwMeasure p))
      atTop (𝓝 0) := by
  set P := gwMeasure p
  set W := perronMartingale (gwZ z₀) r v
  set Wlim := perronLimit (gwZ z₀) (gwFiltration T) P r v
  have hgw := canonical_multitypeGW hL.1 z₀
  set C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  -- Uniform Fatou $L^1$ bound at arbitrary cutoff `A ≥ 1`
  have hl1_bound : ∀ {A : ℝ} (hA : 1 ≤ A),
      ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Summable b ∧
        ∀ n : ℕ, ∫ ω, |W n ω - Wlim ω| ∂P ≤
          Real.sqrt (∑' j : ℕ, b (j + n)) +
            (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
    intro A hA
    have hA_pos : 0 < A := zero_lt_one.trans_le hA
    -- Truncated martingale increment `d k` and tail/drift increment `e k`
    let d_t : T → ℕ → GWSpc T → ℝ := fun t k ω =>
      gwStepSum (fun s c => truncFn A r k t c - ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω /
        r ^ (k + 1)
    let d : ℕ → GWSpc T → ℝ := fun k ω => ∑ t, v t * d_t t k ω
    let e : ℕ → GWSpc T → ℝ := fun k ω =>
      ∑ t, v t * (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) -
        (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1))
    let e_abs : ℕ → GWSpc T → ℝ := fun k ω =>
      ∑ t, v t * (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) +
        (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1))
    have hW_inc : ∀ k ω, W (k + 1) ω - W k ω = d k ω + e k ω := fun k ω => by
      have hrv : ∑ t, (∑ s, (gwZ z₀ k ω s : ℝ) * offspringMean p s t) * v t =
          r * ∑ s, (gwZ z₀ k ω s : ℝ) * v s := by
        simp only [sum_mul]
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        have hs := congrFun htr.mulVec_eq s
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hs
        calc ∑ t, (gwZ z₀ k ω s : ℝ) * offspringMean p s t * v t
            = (gwZ z₀ k ω s : ℝ) * ∑ t, offspringMean p s t * v t := by
                rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ = r * ((gwZ z₀ k ω s : ℝ) * v s) := by rw [hs]; ring
      have hstep_W : W (k + 1) ω - W k ω =
          ∑ t, v t * ksDelta (gwZ z₀) (offspringMean p) r k ω t := by
        have hcomm : ∑ t, v t * ksDelta (gwZ z₀) (offspringMean p) r k ω t =
            ∑ t, ksDelta (gwZ z₀) (offspringMean p) r k ω t * v t :=
          sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcomm]
        simp only [W, ksDelta, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib,
          hrv, perronMartingale]
        rw [sub_div, pow_succ', mul_div_mul_left _ _ htr.pos.ne']
      rw [hstep_W]
      simp only [d, e, d_t, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [ksDelta_gwZ_decomp hL.1 z₀ A r k ω t]
      ring
    -- Martingale-difference properties of `d`
    have hd_t_props : ∀ t k,
        Integrable (d_t t k) P ∧
          Integrable (fun ω => (d_t t k ω) ^ 2) P ∧
          P[d_t t k | gwFiltration T k] =ᵐ[P] 0 := fun t k => by
      have hc := condExp_and_sq_gwStepSum_centered hL.1
        (fun s => (integrable_and_sq_truncFn p A r k s t).1)
        (fun s => (integrable_and_sq_truncFn p A r k s t).2) z₀ k
      have hsq : Integrable (fun ω => (d_t t k ω) ^ 2) P := by
        have : (fun ω => (d_t t k ω) ^ 2) = fun ω =>
            ((r ^ (k + 1)) ^ 2)⁻¹ *
              (gwStepSum (fun s c => truncFn A r k t c -
                ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω) ^ 2 := by
          ext ω; dsimp only [d_t]; rw [div_pow, div_eq_inv_mul]
        rw [this]; exact hc.2.1.const_mul _
      have hce : P[d_t t k | gwFiltration T k] =ᵐ[P] 0 := by
        have hm : d_t t k = (r ^ (k + 1))⁻¹ • gwStepSum (fun s c => truncFn A r k t c -
            ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k := by
          ext ω; simp [d_t, div_eq_inv_mul]
        rw [hm]
        refine (condExp_smul _ _ _).trans (hc.2.2.1.mono fun ω hω => ?_)
        rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
      exact ⟨hc.1.div_const _, hsq, hce⟩
    have hd_sm : ∀ k, StronglyMeasurable[gwFiltration T (k + 1)] (d k) := fun k => by
      refine (Finset.measurable_sum univ fun t _ => ?_).stronglyMeasurable
      exact measurable_comp_at (g := fun x : ℝ => v t * (x / r ^ (k + 1)))
        (f := gwStepSum _ z₀ k)
        ((continuous_const.mul (continuous_id.div_const _)).measurable)
        (measurable_gwStepSum_filt _ z₀ k)
    have hd_int : ∀ k, Integrable (d k) P := fun k =>
      integrable_finsetSum univ fun t _ => (hd_t_props t k).1.const_mul (v t)
    have hd_sq : ∀ k, Integrable (fun ω => (d k ω) ^ 2) P := fun k =>
      integrable_finset_sum_sq univ
        (fun t _ => ((measurable_gwStepSum _ z₀ k).div_const _ |>.const_mul (v t)).aestronglyMeasurable)
        (fun t _ => by
          have : (fun ω => (v t * d_t t k ω) ^ 2) = fun ω => (v t) ^ 2 * (d_t t k ω) ^ 2 := by
            ext ω; ring
          rw [this]; exact (hd_t_props t k).2.1.const_mul _)
    have hd_ce : ∀ k, P[d k | gwFiltration T k] =ᵐ[P] 0 := fun k => by
      have hfn : d k = ∑ t ∈ univ, fun ω => v t * d_t t k ω := by ext ω; simp [d]
      have h1 := condExp_finsetSum (s := univ) (f := fun t ω => v t * d_t t k ω)
        (fun t _ => (hd_t_props t k).1.const_mul (v t)) (gwFiltration T k)
      rw [← hfn] at h1
      have h2 : ∀ t, P[fun ω => v t * d_t t k ω | gwFiltration T k] =ᵐ[P] 0 := fun t => by
        have hm : (fun ω => v t * d_t t k ω) = v t • d_t t k := rfl
        rw [hm]
        exact (condExp_smul (v t) _ _).trans ((hd_t_props t k).2.2.mono fun _ h => by
          rw [Pi.smul_apply, h, Pi.zero_apply, smul_zero])
      filter_upwards [h1, eventually_all.2 h2] with ω hω1 hω2
      rw [hω1]
      simp [hω2]
    -- Summability of `b k = ∫ ω, (d k ω) ^ 2 ∂P`
    let b : ℕ → ℝ := fun k => ∫ ω, (d k ω) ^ 2 ∂P
    have hb_nn : ∀ k, 0 ≤ b k := fun _ => integral_nonneg fun _ => sq_nonneg _
    have hb_sum : Summable b := by
      have hdom : Summable fun k : ℕ =>
          (∑ t, (v t) ^ 2) * ∑ t, ∫ ω, (d_t t k ω) ^ 2 ∂P :=
        (summable_sum fun t _ => summable_truncCentered_div_sq hL.1 htr hr hA_pos z₀ t).mul_left _
      refine Summable.of_nonneg_of_le hb_nn (fun k => ?_) hdom
      have hcs : ∀ ω, (d k ω) ^ 2 ≤ (∑ t, (v t) ^ 2) * ∑ t, (d_t t k ω) ^ 2 := fun ω =>
        sum_mul_sq_le_sq_mul_sq univ v (fun t => d_t t k ω)
      have hint_rhs : Integrable (fun ω => (∑ t, (v t) ^ 2) * ∑ t, (d_t t k ω) ^ 2) P :=
        (integrable_finsetSum univ fun t _ => (hd_t_props t k).2.1).const_mul _
      have hm := integral_mono (hd_sq k) hint_rhs hcs
      rwa [integral_const_mul, integral_finsetSum univ fun t _ => (hd_t_props t k).2.1] at hm
    -- Tail/drift $L^1$ bound
    have he_props := fun t => summable_tail_and_drift_le hL htr hr hA z₀ t
    have he_abs_int : ∀ k, Integrable (e_abs k) P := fun k =>
      integrable_finsetSum univ fun t _ =>
        (((he_props t).1 k).add ((he_props t).2.1 k)).const_mul (v t)
    have he_abs_nn : ∀ k ω, 0 ≤ e_abs k ω := fun k ω =>
      sum_nonneg fun t _ => mul_nonneg (htr.right_pos t).le
        (add_nonneg
          (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
            by simp only [tailFn]; split_ifs <;> positivity) (pow_nonneg htr.pos.le _))
          (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
            (integral_nonneg fun _ => by simp only [tailFn]; split_ifs <;> positivity))
            (pow_nonneg htr.pos.le _)))
    have he_le_abs : ∀ k ω, |e k ω| ≤ e_abs k ω := fun k ω => by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      rw [abs_mul, abs_of_pos (htr.right_pos t)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (htr.right_pos t).le
      · exact le_of_eq (abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          by simp only [tailFn]; split_ifs <;> positivity) (pow_nonneg htr.pos.le _)))
      · exact le_of_eq (abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ =>
          mul_nonneg (Nat.cast_nonneg _)
            (integral_nonneg fun _ => by simp only [tailFn]; split_ifs <;> positivity))
          (pow_nonneg htr.pos.le _)))
    have he_tsum_le : Summable (fun k => ∫ ω, e_abs k ω ∂P) ∧
        (∑' k, ∫ ω, e_abs k ω ∂P) ≤ (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
      have hval : ∀ k, ∫ ω, e_abs k ω ∂P =
          ∑ t, v t * (∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1)) ∂P +
            ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
              ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂P) := fun k => by
        dsimp only [e_abs]
        have hterm_int : ∀ t, Integrable (fun ω =>
            v t * (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) +
              (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1))) P :=
          fun t => (((he_props t).1 k).add ((he_props t).2.1 k)).const_mul (v t)
        rw [integral_finsetSum univ fun t _ => hterm_int t]
        refine sum_congr rfl fun t _ => ?_
        rw [integral_const_mul, integral_add ((he_props t).1 k) ((he_props t).2.1 k)]
      have hsum_e : Summable (fun k => ∫ ω, e_abs k ω ∂P) := by
        simp_rw [hval]
        exact summable_sum fun t _ =>
          (((he_props t).2.2.1.add (he_props t).2.2.2.1).mul_left (v t))
      refine ⟨hsum_e, ?_⟩
      simp_rw [hval]
      rw [Summable.tsum_finsetSum fun t _ =>
        ((he_props t).2.2.1.add (he_props t).2.2.2.1).mul_left (v t)]
      calc ∑ t, ∑' k, v t * (∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1)) ∂P +
              ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
                ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂P)
          = ∑ t, v t * ((∑' k, ∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1)) ∂P) +
              ∑' k, ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
                ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂P) := by
            refine sum_congr rfl fun t _ => ?_
            rw [tsum_mul_left, ((he_props t).2.2.1).tsum_add (he_props t).2.2.2.1]
        _ ≤ ∑ t, v t * ((C₀ / r) * llogLDefect p r A + (C₀ / r) * llogLDefect p r A) :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
              (add_le_add (he_props t).2.2.2.2.1 (he_props t).2.2.2.2.2) (htr.right_pos t).le
        _ = (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
            rw [← sum_mul]; ring
    -- Apply Fatou as `m → ∞` to `|W (m + n) ω - W n ω|`
    refine ⟨b, hb_nn, hb_sum, fun n => ?_⟩
    have hb_shift : Summable (fun j => b (j + n)) := (summable_nat_add_iff n).2 hb_sum
    set B_n := Real.sqrt (∑' j : ℕ, b (j + n)) +
      (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A
    have hBn_nn : 0 ≤ B_n :=
      add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (sum_nonneg fun t _ => (htr.right_pos t).le))
          (div_nonneg hC₀_nn htr.pos.le)) (llogLDefect_nonneg p r A))
    -- Finite-horizon bound for `m : ℕ`
    have hm_le : ∀ m : ℕ, ∫ ω, |W (m + n) ω - W n ω| ∂P ≤ B_n := fun m => by
      have htel : ∀ ω, W (m + n) ω - W n ω =
          (∑ k ∈ Finset.Ico n (m + n), d k ω) + ∑ k ∈ Finset.Ico n (m + n), e k ω := by
        intro ω
        induction m with
        | zero => simp
        | succ m ih =>
          have hmn : n ≤ m + n := Nat.le_add_left n m
          have htop : m + 1 + n = m + n + 1 := by omega
          rw [htop, show W (m + n + 1) ω - W n ω =
            (W (m + n) ω - W n ω) + (W (m + n + 1) ω - W (m + n) ω) by ring,
            ih, hW_inc (m + n) ω, Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn]
          ring
      have hp_le : ∀ ω, |W (m + n) ω - W n ω| ≤
          |∑ k ∈ Finset.Ico n (m + n), d k ω| + ∑ k ∈ Finset.Ico n (m + n), e_abs k ω := by
        intro ω
        rw [htel ω]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => he_le_abs k ω)
      have hint_lhs : Integrable (fun ω => |W (m + n) ω - W n ω|) P :=
        ((hgw.integrable_perronMartingale r v (m + n)).sub
          (hgw.integrable_perronMartingale r v n)).abs
      have hint_d : Integrable (fun ω => |∑ k ∈ Finset.Ico n (m + n), d k ω|) P :=
        (integrable_finsetSum _ fun k _ => hd_int k).abs
      have hint_e : Integrable (fun ω => ∑ k ∈ Finset.Ico n (m + n), e_abs k ω) P :=
        integrable_finsetSum _ fun k _ => he_abs_int k
      have hint_de : Integrable (fun ω =>
          |∑ k ∈ Finset.Ico n (m + n), d k ω| + ∑ k ∈ Finset.Ico n (m + n), e_abs k ω) P :=
        hint_d.add hint_e
      have hint_m := integral_mono hint_lhs hint_de hp_le
      rw [integral_add hint_d hint_e, integral_finsetSum _ fun k _ => he_abs_int k] at hint_m
      -- Bound `∫ |∑ d|` by `Real.sqrt (∑' j, b (j + n))` via Cauchy–Schwarz + orthogonality
      have hd_l1_le : ∫ ω, |∑ k ∈ Finset.Ico n (m + n), d k ω| ∂P ≤
          Real.sqrt (∑' j : ℕ, b (j + n)) := by
        have hd_sum_sq : Integrable (fun ω => (|∑ k ∈ Finset.Ico n (m + n), d k ω|) ^ 2) P := by
          simpa [sq_abs] using integrable_finset_sum_sq (Finset.Ico n (m + n))
            (fun k _ => ((hd_sm k).mono ((gwFiltration T).le (k + 1))).aestronglyMeasurable)
            (fun k _ => hd_sq k)
        have hcs := sq_integral_le_integral_sq hint_d hd_sum_sq
        simp only [sq_abs] at hcs
        rw [integral_sum_Ico_sq_of_condExp_zero hd_sm hd_sq hd_int hd_ce
          (Nat.le_add_left n m)] at hcs
        have hrew : ∑ k ∈ Finset.Ico n (m + n), b k = ∑ j ∈ range m, b (j + n) := by
          rw [Nat.add_comm m n, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact sum_congr rfl fun j _ => congrArg b (Nat.add_comm n j)
        have hle_tsum : ∑ k ∈ Finset.Ico n (m + n), b k ≤ ∑' j : ℕ, b (j + n) := by
          rw [hrew]
          exact hb_shift.sum_le_tsum (range m) fun j _ => hb_nn (j + n)
        exact Real.le_sqrt_of_sq_le (hcs.trans hle_tsum)
      have he_sum_le : ∑ k ∈ Finset.Ico n (m + n), ∫ ω, e_abs k ω ∂P ≤
          (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A :=
        (he_tsum_le.1.sum_le_tsum _ fun k _ => integral_nonneg (he_abs_nn k)).trans he_tsum_le.2
      exact hint_m.trans (add_le_add hd_l1_le he_sum_le)
    -- Pass `m → ∞` by Fatou (`lintegral_liminf_le'`)
    let F : ℕ → GWSpc T → ℝ≥0∞ := fun m ω => ENNReal.ofReal |W (m + n) ω - W n ω|
    have hF_meas : ∀ m, AEMeasurable (F m) P := fun m =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_abs.measurable.comp
          (((hgw.stronglyAdapted_perronMartingale r v (m + n)).mono
            ((gwFiltration T).le _)).measurable.sub
          ((hgw.stronglyAdapted_perronMartingale r v n).mono
            ((gwFiltration T).le n)).measurable)).aemeasurable
    have hF_lim : ∀ᵐ ω ∂P, liminf (fun m => F m ω) atTop = ENNReal.ofReal |W n ω - Wlim ω| := by
      filter_upwards [hgw.ae_tendsto_perronMartingale htr] with ω hω
      have ht : Tendsto (fun m => F m ω) atTop (𝓝 (ENNReal.ofReal |Wlim ω - W n ω|)) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((continuous_abs.tendsto _).comp
            ((hω.comp (tendsto_add_atTop_nat n)).sub tendsto_const_nhds))
      rw [abs_sub_comm] at ht
      exact ht.liminf_eq
    have hF_lint : ∀ m, ∫⁻ ω, F m ω ∂P ≤ ENNReal.ofReal B_n := fun m => by
      have hint_lhs : Integrable (fun ω => |W (m + n) ω - W n ω|) P :=
        ((hgw.integrable_perronMartingale r v (m + n)).sub
          (hgw.integrable_perronMartingale r v n)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hm_le m)
    have hint_diff_abs : Integrable (fun ω => |W n ω - Wlim ω|) P :=
      ((hgw.integrable_perronMartingale r v n).sub (hgw.integrable_perronLimit htr)).abs
    have hfatou : ∫⁻ ω, ENNReal.ofReal |W n ω - Wlim ω| ∂P ≤ ENNReal.ofReal B_n := by
      calc ∫⁻ ω, ENNReal.ofReal |W n ω - Wlim ω| ∂P
          = ∫⁻ ω, liminf (fun m => F m ω) atTop ∂P :=
            lintegral_congr_ae (hF_lim.mono fun _ h => h.symm)
        _ ≤ liminf (fun m => ∫⁻ ω, F m ω ∂P) atTop := lintegral_liminf_le' hF_meas
        _ ≤ ENNReal.ofReal B_n := liminf_le_of_frequently_le' (Frequently.of_forall hF_lint)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff_abs
      (ae_of_all _ fun _ => abs_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hBn_nn).1 hfatou
  -- Conclude `∫ |W n - Wlim| → 0` by choosing `A = K + 1` first, then `n` large
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdef0 : Tendsto (fun m : ℕ =>
      (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_llogLDefect_zero hL hr).const_mul _
  rw [Metric.tendsto_atTop] at hdef0
  obtain ⟨K, hK⟩ := hdef0 (ε / 2) (half_pos hε)
  have hK_lt : (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r ((K : ℝ) + 1) < ε / 2 := by
    have hk := hK K le_rfl
    have hnn : 0 ≤ (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r ((K : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (sum_nonneg fun t _ => (htr.right_pos t).le))
        (div_nonneg hC₀_nn htr.pos.le)) (llogLDefect_nonneg p r _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
  obtain ⟨b, hb_nn, _hb_sum, hb_le⟩ :=
    hl1_bound (A := (K : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have htail_sqrt : Tendsto (fun n : ℕ => Real.sqrt (∑' j : ℕ, b (j + n))) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp (_root_.tendsto_sum_nat_add b)
    rwa [Real.sqrt_zero] at hc
  rw [Metric.tendsto_atTop] at htail_sqrt
  obtain ⟨N, hN⟩ := htail_sqrt (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hn_lt : Real.sqrt (∑' j : ℕ, b (j + n)) < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hint_nn : 0 ≤ ∫ ω, |W n ω - Wlim ω| ∂P := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  linarith [hb_le n]

/-- **Conservation of expectation under `HasLLogLMoment` (`1 < r`)**:
`∫ ω, W_∞ ω ∂(gwMeasure p) = ∑ t, (z₀ t : ℝ) * v t`. -/
theorem integral_perronLimit_eq_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z₀ : T → ℕ) :
    ∫ ω, perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω ∂(gwMeasure p) =
      ∑ t, (z₀ t : ℝ) * v t := by
  set P := gwMeasure p
  set W := perronMartingale (gwZ z₀) r v
  set Wlim := perronLimit (gwZ z₀) (gwFiltration T) P r v
  have hgw := canonical_multitypeGW hL.1 z₀
  have hlim_int := hgw.integrable_perronLimit htr
  have hl1 := tendsto_l1_perronMartingale_llogL hL htr hr z₀
  have hW0 : ∫ ω, W 0 ω ∂P = ∑ t, (z₀ t : ℝ) * v t := by
    have h0 : W 0 = fun _ => ∑ t, (z₀ t : ℝ) * v t := by
      ext ω; simp [W, perronMartingale, gwZ]
    rw [h0]; simp
  have hdiff0 : Tendsto (fun n => |∫ ω, W n ω ∂P - ∫ ω, Wlim ω ∂P|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hl1
    rw [← integral_sub (hgw.integrable_perronMartingale r v n) hlim_int, ← Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ω => W n ω - Wlim ω)
  have hconst : ∀ n, |∫ ω, W n ω ∂P - ∫ ω, Wlim ω ∂P| =
      |(∑ t, (z₀ t : ℝ) * v t) - ∫ ω, Wlim ω ∂P| := fun n => by
    rw [hgw.integral_perronMartingale_eq htr n, hW0]
  have habs0 : |(∑ t, (z₀ t : ℝ) * v t) - ∫ ω, Wlim ω ∂P| = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hconst n).symm) hdiff0
  linarith [abs_eq_zero.1 habs0]

/-- **Strict positivity `P(W_∞ > 0) > 0` under `HasLLogLMoment`** (no second moments needed!):
for any nonzero initial population `z₀ ≠ 0` and `1 < r`, `(gwMeasure p).real {0 < W_∞} > 0`. -/
theorem measureReal_perronLimit_pos_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {z₀ : T → ℕ} (hz₀ : z₀ ≠ 0) :
    0 < (gwMeasure p).real {ω | 0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω} := by
  set P := gwMeasure p
  set Wlim := perronLimit (gwZ z₀) (gwFiltration T) P r v
  have hgw := canonical_multitypeGW hL.1 z₀
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, z₀ t₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hz₀ (funext hall)
  have hmean_pos : 0 < ∫ ω, Wlim ω ∂P := by
    rw [integral_perronLimit_eq_llogL hL htr hr z₀]
    refine sum_pos' (fun t _ => mul_nonneg (Nat.cast_nonneg _) (htr.right_pos t).le)
      ⟨t₀, mem_univ t₀, mul_pos ?_ (htr.right_pos t₀)⟩
    exact_mod_cast Nat.pos_of_ne_zero ht₀
  by_contra hle
  have hreal0 : P.real {ω | 0 < Wlim ω} = 0 := le_antisymm (not_lt.1 hle) measureReal_nonneg
  have hP0 : P {ω | 0 < Wlim ω} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 hreal0 |>.resolve_right (measure_ne_top _ _)
  have hae_le0 : ∀ᵐ ω ∂P, Wlim ω ≤ 0 := by
    rw [ae_iff]
    simpa [not_le] using hP0
  have hae0 : Wlim =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hgw.ae_nonneg_perronLimit htr, hae_le0] with ω h1 h2
    exact le_antisymm h2 h1
  rw [integral_congr_ae hae0] at hmean_pos
  simp at hmean_pos

/-- **Supercritical survival under `HasLLogLMoment` (`1 < r` ⇒ `∀ s, extinctProb p s < 1`)**:
generalizes `extinctProb_lt_one_of_supercritical` by dropping finite second moments. -/
theorem extinctProb_lt_one_of_supercritical_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (s : T) :
    extinctProb p s < 1 := by
  set P := gwMeasure p
  set Z := gwZ (Pi.single s 1)
  have hgw := canonical_multitypeGW hL.1 (Pi.single s 1)
  have hz_ne : (Pi.single s 1 : T → ℕ) ≠ 0 := fun h => by simpa using congrFun h s
  have hpos := measureReal_perronLimit_pos_llogL hL htr hr hz_ne
  set E_ext : Set (GWSpc T) := {ω | ∃ n, Z n ω = 0}
  set E_pos : Set (GWSpc T) := {ω | 0 < perronLimit Z (gwFiltration T) P r v ω}
  have hE_pos_meas : MeasurableSet E_pos :=
    measurableSet_lt measurable_const
      ((gwFiltration T).stronglyMeasurable_limitProcess.mono (iSup_le (gwFiltration T).le)).measurable
  have hae_disj : ∀ᵐ ω ∂P, ¬ (ω ∈ E_ext ∧ ω ∈ E_pos) := by
    filter_upwards [hgw.ae_tendsto_perronMartingale htr] with ω hω ⟨⟨n, hn⟩, hpω⟩
    have hev : ∀ᶠ m in atTop, perronMartingale Z r v m ω = 0 :=
      eventually_atTop.2 ⟨n, fun m hnm => by
        dsimp only [Z] at hn ⊢
        have hm0 : gwZ (Pi.single s 1) m ω = 0 := hgw.zero_absorbing_le hnm hn
        simp [perronMartingale, hm0]⟩
    have hlim0 : perronLimit Z (gwFiltration T) P r v ω = 0 :=
      tendsto_nhds_unique hω (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    linarith [show 0 < perronLimit Z (gwFiltration T) P r v ω from hpω]
  have hinter_zero : P (E_ext ∩ E_pos) = 0 := by
    rwa [ae_iff, show {ω | ¬ ¬ (ω ∈ E_ext ∧ ω ∈ E_pos)} = E_ext ∩ E_pos by ext; simp] at hae_disj
  have hsum_le : P.real E_ext + P.real E_pos ≤ 1 := by
    have hunion : P (E_ext ∪ E_pos) = P E_ext + P E_pos := by
      have := measure_union_add_inter E_ext hE_pos_meas (μ := P)
      rwa [hinter_zero, add_zero] at this
    have hreal := ENNReal.toReal_mono ENNReal.one_ne_top (hunion ▸ (prob_le_one : P (E_ext ∪ E_pos) ≤ 1))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  rw [← gwMeasure_eventually_eq_zero p s]
  linarith

/-- **The $L \log L$ Multitype Kesten–Stigum Theorem (`ae_tendsto_gwZ_perron_llogL`).**
Under `HasLLogLMoment p`, primitive mean matrix `offspringMean p`, and Perron triple `(r, v, w)`
with `1 < r`, for `gwMeasure p`-almost every `ω` and every type `t : T`,
`(gwZ z₀ n ω t : ℝ) / r ^ n → W_∞ ω * w t` as `n → ∞`. -/
theorem ae_tendsto_gwZ_perron_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p), ∀ t : T, Tendsto (fun n => (gwZ z₀ n ω t : ℝ) / r ^ n) atTop
      (𝓝 (perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω * w t)) := by
  set P := gwMeasure p
  set M := offspringMean p
  have hgw := canonical_multitypeGW hL.1 z₀
  -- Step 1: Almost-sure vanishing of `ksDelta (gwZ z₀) M r k ω u` via cutoff `A = 1`
  have hae_delta : ∀ u : T,
      ∀ᵐ ω ∂P, Tendsto (fun k => |ksDelta (gwZ z₀) M r k ω u|) atTop (𝓝 0) := fun u => by
    -- Truncated centered part (`L²`-summable at `A = 1`)
    let f1 : ℕ → GWSpc T → ℝ := fun k ω =>
      (gwStepSum (fun s c => truncFn 1 r k u c -
        ∫ c', truncFn 1 r k u c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) ^ 2
    have hf1_meas : ∀ k, Measurable (f1 k) := fun k =>
      ((measurable_gwStepSum _ z₀ k).div_const _).pow_const 2
    have hf1_int : ∀ k, Integrable (f1 k) P := fun k => by
      have hc := condExp_and_sq_gwStepSum_centered hL.1
        (fun s => (integrable_and_sq_truncFn p 1 r k s u).1)
        (fun s => (integrable_and_sq_truncFn p 1 r k s u).2) z₀ k
      have : f1 k = fun ω => ((r ^ (k + 1)) ^ 2)⁻¹ *
          (gwStepSum (fun s c => truncFn 1 r k u c -
            ∫ c', truncFn 1 r k u c' ∂(p s).toMeasure) z₀ k ω) ^ 2 := by
        ext ω; dsimp only [f1]; rw [div_pow, div_eq_inv_mul]
      rw [this]; exact hc.2.1.const_mul _
    have hae1 := ae_tendsto_zero_of_summable_integral_nonneg hf1_meas
      (fun _ _ => sq_nonneg _) hf1_int
      (summable_truncCentered_div_sq hL.1 htr hr zero_lt_one z₀ u)
    -- Tail step & tail drift parts (`L¹`-summable at `A = 1`)
    have htd := summable_tail_and_drift_le hL htr hr le_rfl z₀ u
    let f2 : ℕ → GWSpc T → ℝ := fun k ω =>
      gwStepSum (fun _ c => tailFn 1 r k u c) z₀ k ω / r ^ (k + 1)
    let f3 : ℕ → GWSpc T → ℝ := fun k ω =>
      (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn 1 r k u c' ∂(p s).toMeasure) / r ^ (k + 1)
    have hf2_meas : ∀ k, Measurable (f2 k) := fun k => (measurable_gwStepSum _ z₀ k).div_const _
    have hf3_meas : ∀ k, Measurable (f3 k) := fun k =>
      (Finset.measurable_sum univ fun s _ => (hgw.measurable_Z_real k s).mul_const _).div_const _
    have hf2_nn : ∀ k ω, 0 ≤ f2 k ω := fun k ω =>
      div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        by simp only [tailFn]; split_ifs <;> positivity) (pow_nonneg htr.pos.le _)
    have hf3_nn : ∀ k ω, 0 ≤ f3 k ω := fun k ω =>
      div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun _ => by simp only [tailFn]; split_ifs <;> positivity))
        (pow_nonneg htr.pos.le _)
    have hae2 := ae_tendsto_zero_of_summable_integral_nonneg hf2_meas hf2_nn htd.1 htd.2.2.1
    have hae3 := ae_tendsto_zero_of_summable_integral_nonneg hf3_meas hf3_nn htd.2.1 htd.2.2.2.1
    filter_upwards [hae1, hae2, hae3] with ω hω1 hω2 hω3
    have hω1_abs : Tendsto (fun k =>
        |gwStepSum (fun s c => truncFn 1 r k u c -
          ∫ c', truncFn 1 r k u c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)|) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hω1
      rw [Real.sqrt_zero] at hc
      exact hc.congr fun k => Real.sqrt_sq_eq_abs _
    have htop := (hω1_abs.add hω2).add hω3
    simp only [add_zero] at htop
    refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) htop
    rw [ksDelta_gwZ_decomp hL.1 z₀ 1 r k ω u]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact le_of_eq (abs_of_nonneg (hf2_nn k ω))
    · exact le_of_eq (abs_of_nonneg (hf3_nn k ω))
  -- Step 2: Plug `|ksDelta k| → 0` into `ksRemainder_duhamel` + `tendsto_geom_conv_zero`
  obtain ⟨CB, θ, hθ0, hθr, hBpow⟩ := hM.exists_sub_vecMulVec_pow_le htr
  set ρ := θ / r
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 htr.pos.le
  have hρ1 : ρ < 1 := (div_lt_one htr.pos).2 hθr
  have hB_scaled : ∀ m s u, |(r ^ m)⁻¹ * ((M - r • vecMulVec v w) ^ m) s u| ≤ CB * ρ ^ m := by
    intro m s u
    rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos htr.pos m)), inv_mul_eq_div]
    calc |((M - r • vecMulVec v w) ^ m) s u| / r ^ m
        ≤ (CB * θ ^ m) / r ^ m :=
          div_le_div_of_nonneg_right (hBpow m s u) (pow_pos htr.pos m).le
      _ = CB * ρ ^ m := by rw [mul_div_assoc, ← div_pow]
  set K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
  let V₀ : GWSpc T → ℝ := fun ω => ∑ s, |ksRemainder (gwZ z₀) r v w 0 ω s|
  let U : ℕ → GWSpc T → ℝ := fun k ω => ∑ s, |ksProjDelta (gwZ z₀) M r v w k ω s|
  have hU_le : ∀ k ω, U k ω ≤ K_proj * ∑ u, |ksDelta (gwZ z₀) M r k ω u| := by
    intro k ω
    have h1 : ∀ s, |ksProjDelta (gwZ z₀) M r v w k ω s| ≤
        |ksDelta (gwZ z₀) M r k ω s| +
          w s * (univ.sup' univ_nonempty v * ∑ u, |ksDelta (gwZ z₀) M r k ω u|) := by
      intro s
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (htr.left_pos s), mul_comm _ (w s)]
      refine mul_le_mul_of_nonneg_left ?_ (htr.left_pos s).le
      simp only [dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [abs_mul, abs_of_pos (htr.right_pos u), mul_comm]
      exact mul_le_mul_of_nonneg_right (le_sup' v (mem_univ u)) (abs_nonneg _)
    calc U k ω ≤ ∑ s, (|ksDelta (gwZ z₀) M r k ω s| +
            w s * (univ.sup' univ_nonempty v * ∑ u, |ksDelta (gwZ z₀) M r k ω u|)) :=
          sum_le_sum fun s _ => h1 s
      _ = K_proj * ∑ u, |ksDelta (gwZ z₀) M r k ω u| := by
          rw [sum_add_distrib, ← sum_mul]; simp only [K_proj]; ring
  have hR_le : ∀ n ω t, |ksRemainder (gwZ z₀) r v w n ω t| ≤
      CB * ρ ^ n * V₀ ω + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω := by
    intro n ω t
    have hduh := congrFun (ksRemainder_duhamel (gwZ z₀) htr n ω) t
    rw [hduh, Pi.add_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      calc |(r ^ n)⁻¹ * (ksRemainder (gwZ z₀) r v w 0 ω s * ((M - r • vecMulVec v w) ^ n) s t)|
          = |(r ^ n)⁻¹ * ((M - r • vecMulVec v w) ^ n) s t| * |ksRemainder (gwZ z₀) r v w 0 ω s| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ (CB * ρ ^ n) * |ksRemainder (gwZ z₀) r v w 0 ω s| :=
            mul_le_mul_of_nonneg_right (hB_scaled n s t) (abs_nonneg _)
    · rw [Finset.sum_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← mul_assoc, mul_sum]
      refine sum_le_sum fun s _ => ?_
      calc |(r ^ (n - 1 - k))⁻¹ * (ksProjDelta (gwZ z₀) M r v w k ω s *
              ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t)|
          = |(r ^ (n - 1 - k))⁻¹ * ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t| *
              |ksProjDelta (gwZ z₀) M r v w k ω s| := by
              rw [← abs_mul]; congr 1; ring
        _ ≤ (CB * ρ ^ (n - 1 - k)) * |ksProjDelta (gwZ z₀) M r v w k ω s| :=
            mul_le_mul_of_nonneg_right (hB_scaled _ s t) (abs_nonneg _)
  filter_upwards [hgw.ae_tendsto_perronMartingale htr, ae_all_iff.2 hae_delta] with ω hWω hΔω t
  have hU0 : Tendsto (fun k => U k ω) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun k => K_proj * ∑ u, |ksDelta (gwZ z₀) M r k ω u|) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum univ fun u _ => hΔω u).const_mul K_proj
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (fun k => hU_le k ω) hsum0
  have hR0 : Tendsto (fun n => ksRemainder (gwZ z₀) r v w n ω t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => CB * ρ ^ n * V₀ ω) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (V₀ ω)).const_mul CB
    have h2 : Tendsto (fun n => CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) atTop (𝓝 0) := by
      simpa using (tendsto_geom_conv_zero hρ0 hρ1
        (fun k => sum_nonneg fun _ _ => abs_nonneg _) hU0).const_mul CB
    have habs0 : Tendsto (fun n => |ksRemainder (gwZ z₀) r v w n ω t|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun n => hR_le n ω t) (by simpa using h1.add h2)
    exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs0)
  have hsum := (hWω.mul_const (w t)).add hR0
  rw [add_zero] at hsum
  exact hsum.congr fun n => by simp [ksRemainder]

/-- **Almost-sure sample-path proportions under `HasLLogLMoment` on `{0 < W_∞}`**:
for `gwMeasure p`-almost every `ω` with `0 < W_∞ ω`,
`(gwZ z₀ n ω t : ℝ) / ∑ s, gwZ z₀ n ω s → w t / ∑ s, w s`! -/
theorem ae_tendsto_gwZ_proportions_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω →
      ∀ t : T, Tendsto (fun n => (gwZ z₀ n ω t : ℝ) / ∑ s, (gwZ z₀ n ω s : ℝ)) atTop
        (𝓝 (w t / ∑ s, w s)) := by
  have hks := ae_tendsto_gwZ_perron_llogL hL hM htr hr z₀
  have hW_pos : 0 < ∑ s, w s := sum_pos (fun s _ => htr.left_pos s) univ_nonempty
  filter_upwards [hks] with ω hω hpos t
  have hden : Tendsto (fun n => ∑ s, (gwZ z₀ n ω s : ℝ) / r ^ n) atTop
      (𝓝 (∑ s, perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω * w s)) :=
    tendsto_finsetSum _ fun s _ => hω s
  rw [← mul_sum] at hden
  have hdiv := (hω t).div hden (mul_pos hpos hW_pos).ne'
  rw [mul_div_mul_left _ _ hpos.ne'] at hdiv
  refine hdiv.congr fun n => ?_
  simp only [Pi.div_apply, ← sum_div]
  exact div_div_div_cancel_right₀ (pow_ne_zero n htr.pos.ne') _ _

end LLogLKestenStigum

/-! ### Section 6: Concrete Non-Vacuity & Sharpness Witnesses -/

namespace GaltonWatsonExample

/-- Two-point offspring PMF assigning weight `1/2` to `c₁` and `1/2` to `c₂` (`c₁ ≠ c₂`). -/
noncomputable def twoPointPMF {α : Type*} [DecidableEq α] (c₁ c₂ : α) (hne : c₁ ≠ c₂) : PMF α :=
  PMF.ofFinset (fun c => if c = c₁ then (1 / 2 : ℝ≥0∞) else if c = c₂ then 1 / 2 else 0)
    {c₁, c₂}
    (by
      rw [Finset.sum_pair hne]
      simp only [ite_true, Ne.symm hne, ite_false]
      exact ENNReal.add_halves 1)
    (fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hc.1, hc.2])

theorem twoPointPMF_apply_first {α : Type*} [DecidableEq α] (c₁ c₂ : α) (hne : c₁ ≠ c₂) :
    twoPointPMF c₁ c₂ hne c₁ = 1 / 2 := by
  simp [twoPointPMF]

theorem twoPointPMF_apply_second {α : Type*} [DecidableEq α] (c₁ c₂ : α) (hne : c₁ ≠ c₂) :
    twoPointPMF c₁ c₂ hne c₂ = 1 / 2 := by
  simp [twoPointPMF, Ne.symm hne]

theorem integrable_pmf_of_support_subset_finset {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (s : Finset α) (h0 : ∀ a ∉ s, p a = 0) (f : α → ℝ) :
    Integrable f p.toMeasure := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_countable']
  simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := s) fun a ha => by rw [h0 a ha, mul_zero]]
  refine ENNReal.sum_lt_top.2 fun a _ => ENNReal.mul_lt_top ?_ ?_
  · simp [← ofReal_norm, ENNReal.ofReal_lt_top]
  · exact lt_of_le_of_lt (le_tsum p a) (p.tsum_coe.trans_lt ENNReal.one_lt_top)

theorem integrable_twoPointPMF {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] (c₁ c₂ : α) (hne : c₁ ≠ c₂) (f : α → ℝ) :
    Integrable f (twoPointPMF c₁ c₂ hne).toMeasure :=
  integrable_pmf_of_support_subset_finset _ {c₁, c₂}
    (fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [twoPointPMF, ha.1, ha.2]) f

theorem integral_twoPointPMF {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] (c₁ c₂ : α) (hne : c₁ ≠ c₂) (f : α → ℝ) :
    ∫ a, f a ∂(twoPointPMF c₁ c₂ hne).toMeasure = (f c₁ + f c₂) / 2 := by
  rw [(twoPointPMF c₁ c₂ hne).integral_eq_tsum f (integrable_twoPointPMF c₁ c₂ hne f),
    tsum_eq_sum (s := {c₁, c₂})]
  · rw [Finset.sum_pair hne, twoPointPMF_apply_first, twoPointPMF_apply_second]
    norm_num [ENNReal.toReal_inv]
    ring
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [twoPointPMF, ha.1, ha.2]

/-- Supercritical two-type branching law:
* Type `0` produces `(3, 1)` w.p. `1/2` and `(0, 0)` w.p. `1/2`;
* Type `1` produces `(1, 3)` w.p. `1/2` and `(0, 0)` w.p. `1/2`.
Both types have positive 1-step extinction probability `1/2` and mean matrix `!![3/2, 1/2; 1/2, 3/2]`
with Perron root `r = 2 > 1`, right Perron vector `![1, 1]`, left Perron vector `![1/2, 1/2]`. -/
noncomputable def supercriticalLaw : Fin 2 → PMF (Fin 2 → ℕ)
  | 0 => twoPointPMF ![3, 1] 0 (fun h => by simpa using congrFun h 0)
  | 1 => twoPointPMF ![1, 3] 0 (fun h => by simpa using congrFun h 0)

theorem hasSecondMoment_supercriticalLaw : HasSecondMoment supercriticalLaw := by
  intro s t
  fin_cases s <;> dsimp only [supercriticalLaw] <;> exact integrable_twoPointPMF _ _ _ _

theorem offspringMean_supercriticalLaw :
    offspringMean supercriticalLaw = !![3 / 2, 1 / 2; 1 / 2, 3 / 2] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [offspringMean, supercriticalLaw, integral_twoPointPMF]

theorem isPrimitive_supercriticalLaw : (offspringMean supercriticalLaw).IsPrimitive := by
  rw [offspringMean_supercriticalLaw]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num,
    1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

theorem isPerronTriple_supercriticalLaw :
    (offspringMean supercriticalLaw).IsPerronTriple 2 ![1, 1] ![1 / 2, 1 / 2] := by
  rw [offspringMean_supercriticalLaw]
  refine ⟨two_pos, fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num,
    ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- **Unconditional non-vacuity witness for supercritical multitype Galton–Watson & Kesten–Stigum**:
`supercriticalLaw` has nontrivial extinction/survival (`1/2 ≤ extinctProb s < 1` for every seed
type `s`), `P(W_∞ > 0) > 0`, and almost-sure convergence of random sample-path proportions to
`1/2` on `{W_∞ > 0}`! -/
theorem supercritical_kesten_stigum_witness :
    (∀ s : Fin 2, 1 / 2 ≤ extinctProb supercriticalLaw s ∧
      extinctProb supercriticalLaw s < 1) ∧
    (0 < (gwMeasure supercriticalLaw).real
      {ω | 0 < perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
        (gwMeasure supercriticalLaw) 2 ![1, 1] ω}) ∧
    (∀ᵐ ω ∂(gwMeasure supercriticalLaw),
      0 < perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
        (gwMeasure supercriticalLaw) 2 ![1, 1] ω →
      ∀ t : Fin 2,
        Tendsto (fun n => (gwZ (Pi.single 0 1) n ω t : ℝ) /
          ∑ s, (gwZ (Pi.single 0 1) n ω s : ℝ)) atTop (𝓝 (1 / 2))) := by
  have hp2 := hasSecondMoment_supercriticalLaw
  have htr := isPerronTriple_supercriticalLaw
  have hprim := isPrimitive_supercriticalLaw
  have hB := canonical_boundedVarianceGW hp2 (Pi.single (0 : Fin 2) 1)
  refine ⟨fun s => ⟨?_, extinctProb_lt_one_of_supercritical hp2 htr one_lt_two s⟩, ?_, ?_⟩
  · have h1 : extinctSeq supercriticalLaw 1 s = 1 / 2 := by
      rw [extinctSeq_succ, extinctSeq_zero]
      dsimp only
      rw [pgf_zero_apply]
      fin_cases s <;>
        simp [supercriticalLaw, twoPointPMF_apply_second, ENNReal.toReal_inv]
    rw [← h1]
    exact le_ciSup ⟨1, Set.forall_mem_range.2 fun n =>
      (extinctSeq_mem_unitCube supercriticalLaw n).2 s⟩ 1
  · have hW0 : 0 < ∫ ω, perronMartingale (gwZ (Pi.single (0 : Fin 2) 1)) 2 ![1, 1] 0 ω
        ∂(gwMeasure supercriticalLaw) := by
      have : perronMartingale (gwZ (Pi.single (0 : Fin 2) 1)) 2 ![1, 1] 0 = fun _ => 1 := by
        ext ω; simp [perronMartingale, gwZ, Fin.sum_univ_two]
      rw [this]; simp
    have hpz := hB.measureReal_perronLimit_pos_ge htr one_lt_two hW0
    exact hpz.1.trans_le hpz.2
  · refine (hB.ae_tendsto_proportions_on_pos hprim htr one_lt_two).mono fun ω hω hpos t => ?_
    have hw_eq : (![1 / 2, 1 / 2] : Fin 2 → ℝ) t / ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s =
        1 / 2 := by
      fin_cases t <;> simp [Fin.sum_univ_two] <;> norm_num
    exact hw_eq ▸ hω hpos t

/-- Symmetric positive subcritical law on `Fin 2`: both types put mass `1/4` on `![1, 1]` and
`3/4` on `0`, giving primitive mean matrix `!![1/4, 1/4; 1/4, 1/4]` with Perron root `r = 1/2 < 1`.
-/
noncomputable def subcriticalPMF : PMF (Fin 2 → ℕ) :=
  PMF.ofFinset (fun c => if c = ![1, 1] then (1 / 4 : ℝ≥0∞) else if c = 0 then 3 / 4 else 0)
    {![1, 1], 0}
    (by
      have hne : (![1, 1] : Fin 2 → ℕ) ≠ 0 := fun h => by simpa using congrFun h 0
      rw [Finset.sum_pair hne]
      simp only [ite_true, Ne.symm hne, ite_false]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (1 + 3 : ℝ≥0∞) = 4 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    (fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [hc.1, hc.2])

noncomputable def subcriticalLaw : Fin 2 → PMF (Fin 2 → ℕ) := fun _ => subcriticalPMF

theorem hasFirstMoment_subcriticalLaw : HasFirstMoment subcriticalLaw := fun _ t =>
  integrable_pmf_of_support_subset_finset subcriticalPMF {![1, 1], 0}
    (fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [subcriticalPMF, hc.1, hc.2])
    (fun c => (c t : ℝ))

theorem isPerronTriple_subcriticalLaw :
    (offspringMean subcriticalLaw).IsPerronTriple (1 / 2) ![1, 1] ![1 / 2, 1 / 2] := by
  have hM : offspringMean subcriticalLaw = !![1 / 4, 1 / 4; 1 / 4, 1 / 4] := by
    have hne : (![1, 1] : Fin 2 → ℕ) ≠ 0 := fun h => by simpa using congrFun h 0
    have hval : ∀ t : Fin 2, ∫ c, (c t : ℝ) ∂subcriticalPMF.toMeasure = 1 / 4 := fun t => by
      rw [subcriticalPMF.integral_eq_tsum _ (hasFirstMoment_subcriticalLaw 0 t),
        tsum_eq_sum (s := {![1, 1], 0})]
      · rw [Finset.sum_pair hne]
        fin_cases t <;>
          simp [subcriticalPMF, Ne.symm hne, ENNReal.toReal_div]
      · intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [subcriticalPMF, hc.1, hc.2]
    ext s t
    fin_cases s <;> fin_cases t <;> simp [offspringMean, subcriticalLaw, hval]
  rw [hM]
  refine ⟨by norm_num, fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num,
    ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- **Unconditional sharpness witness (`r = 1/2 < 1`)**: for `subcriticalLaw`, `W_n` is a
martingale with `E[W_n] = 1` for every `n`, yet `extinctProb = 1` and `W_∞ = 0` almost surely
(`E[W_∞] = 0 ≠ 1`), demonstrating the failure of uniform integrability when `r < 1`. -/
theorem subcritical_martingale_collapse_witness :
    extinctProb subcriticalLaw = (fun _ => 1) ∧
    Martingale (perronMartingale (gwZ (Pi.single 0 1)) (1 / 2) ![1, 1])
      (gwFiltration (Fin 2)) (gwMeasure subcriticalLaw) ∧
    (∀ n, ∫ ω, perronMartingale (gwZ (Pi.single 0 1)) (1 / 2) ![1, 1] n ω
      ∂(gwMeasure subcriticalLaw) = 1) ∧
    perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
      (gwMeasure subcriticalLaw) (1 / 2) ![1, 1] =ᵐ[gwMeasure subcriticalLaw] 0 := by
  have hp1 := hasFirstMoment_subcriticalLaw
  have htr := isPerronTriple_subcriticalLaw
  have hgw := canonical_multitypeGW hp1 (Pi.single (0 : Fin 2) 1)
  have hW0 : ∫ ω, perronMartingale (gwZ (Pi.single (0 : Fin 2) 1)) (1 / 2) ![1, 1] 0 ω
      ∂(gwMeasure subcriticalLaw) = 1 := by
    have : perronMartingale (gwZ (Pi.single (0 : Fin 2) 1)) (1 / 2) ![1, 1] 0 = fun _ => 1 := by
      ext ω; simp [perronMartingale, gwZ, Fin.sum_univ_two]
    rw [this]; simp
  exact ⟨extinctProb_eq_one_of_perronRoot_lt_one hp1 htr (by norm_num),
    hgw.martingale_perronMartingale htr,
    fun n => (hgw.integral_perronMartingale_eq htr n).trans hW0,
    (hgw.perronLimit_ae_eq_zero_of_lt_one htr (by norm_num)).1⟩

/-! #### Concrete Infinite-Variance $L \log L$ Witness (`HasLLogLMoment ∧ ¬ HasSecondMoment`) -/

/-- Dyadic-polynomial heavy-tail offspring count `(m + 1)^4 * 2^(m + 1)`. -/
def heavyCount (m : ℕ) : ℕ :=
  (m + 1) ^ 4 * 2 ^ (m + 1)

theorem two_le_heavyCount (m : ℕ) : 2 ≤ heavyCount m := by
  have h1 : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow 4 (m + 1) (Nat.succ_pos m)
  have h2 : 2 ≤ 2 ^ (m + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m)
  calc 2 = 1 * 2 := rfl
    _ ≤ (m + 1) ^ 4 * 2 ^ (m + 1) := Nat.mul_le_mul h1 h2

/-- Symmetric two-type heavy-tail offspring vector `![heavyCount m, heavyCount m]`. -/
def heavyVec (m : ℕ) : Fin 2 → ℕ :=
  ![heavyCount m, heavyCount m]

/-- Unnormalized heavy-tail weight `1 / (heavyCount m * (m + 1)^3)`. -/
noncomputable def heavyWeight (m : ℕ) : ℝ :=
  1 / ((heavyCount m : ℝ) * ((m : ℝ) + 1) ^ 3)

theorem heavyWeight_nonneg (m : ℕ) : 0 ≤ heavyWeight m := by
  unfold heavyWeight
  positivity

theorem summable_heavyWeight : Summable heavyWeight := by
  have hgeom : Summable fun m : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le heavyWeight_nonneg (fun m => ?_) hgeom
  have hm1 : 1 ≤ ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm4 : 1 ≤ ((m : ℝ) + 1) ^ 4 := one_le_pow₀ hm1
  have hm3 : 1 ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ hm1
  have hden_ge : (2 : ℝ) ^ (m + 1) ≤ (heavyCount m : ℝ) * ((m : ℝ) + 1) ^ 3 := by
    have hc : (heavyCount m : ℝ) = ((m : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (m + 1) := by
      simp [heavyCount]
    rw [hc]
    calc (2 : ℝ) ^ (m + 1)
        = 1 * (2 : ℝ) ^ (m + 1) * 1 := by ring
      _ ≤ ((m : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (m + 1) * ((m : ℝ) + 1) ^ 3 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hm4 (by positivity)) hm3
            zero_le_one (by positivity)
  calc heavyWeight m
      ≤ 1 / (2 : ℝ) ^ (m + 1) := one_div_le_one_div_of_le (by positivity) hden_ge
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
        rw [← pow_succ', div_pow, one_pow]

noncomputable def heavyNorm : ℝ :=
  ∑' m : ℕ, heavyWeight m

theorem heavyNorm_pos : 0 < heavyNorm := by
  have h0 : 0 < heavyWeight 0 := by
    unfold heavyWeight heavyCount
    norm_num
  exact h0.trans_le (Summable.le_tsum summable_heavyWeight 0 fun m _ => heavyWeight_nonneg m)

/-- Countable heavy-tail index PMF on `ℕ` with weights `heavyWeight m / heavyNorm`. -/
noncomputable def heavyIndexPMF : PMF ℕ :=
  ⟨fun m => ENNReal.ofReal (heavyWeight m / heavyNorm), by
    have hsum_real : Summable fun m : ℕ => heavyWeight m / heavyNorm :=
      summable_heavyWeight.div_const heavyNorm
    rw [CompleteLattice.summable.hasSum_iff,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m => div_nonneg (heavyWeight_nonneg m) heavyNorm_pos.le)
        hsum_real, tsum_div_const, ← heavyNorm, div_self heavyNorm_pos.ne', ENNReal.ofReal_one]⟩

theorem heavyIndexPMF_toReal (m : ℕ) :
    (heavyIndexPMF m).toReal = heavyWeight m / heavyNorm :=
  ENNReal.toReal_ofReal (div_nonneg (heavyWeight_nonneg m) heavyNorm_pos.le)

/-- Symmetric two-type heavy-tailed offspring law on `Fin 2`. -/
noncomputable def heavyLaw : Fin 2 → PMF (Fin 2 → ℕ) :=
  fun _ => heavyIndexPMF.map heavyVec

/-- Integrability of any nonnegative function under `(heavyLaw s).toMeasure` reduces to a series
over `m : ℕ`. -/
theorem integrable_heavyLaw_nonneg_iff (s : Fin 2) {g : (Fin 2 → ℕ) → ℝ} (hg : ∀ c, 0 ≤ g c) :
    Integrable g (heavyLaw s).toMeasure ↔
      Summable fun m : ℕ => (heavyWeight m / heavyNorm) * g (heavyVec m) := by
  have hmap : (heavyLaw s).toMeasure = Measure.map heavyVec heavyIndexPMF.toMeasure :=
    (PMF.toMeasure_map heavyVec heavyIndexPMF (Measurable.of_discrete : Measurable heavyVec)).symm
  rw [hmap, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (Measurable.of_discrete : Measurable heavyVec).aemeasurable,
    pmf_integrable_nonneg_iff_summable heavyIndexPMF (f := g ∘ heavyVec)
      (fun m => hg (heavyVec m))]
  exact summable_congr fun m => by rw [heavyIndexPMF_toReal]; rfl

theorem hasFirstMoment_heavyLaw : HasFirstMoment heavyLaw := by
  intro s t
  rw [integrable_heavyLaw_nonneg_iff s (fun _ => Nat.cast_nonneg _)]
  have hp3 : Summable fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 3) :=
    (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
  refine (hp3.mul_left heavyNorm⁻¹).congr fun m => ?_
  have hc_val : (heavyVec m t : ℝ) = (heavyCount m : ℝ) := by
    fin_cases t <;> simp [heavyVec]
  have hc_pos : (heavyCount m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by linarith [two_le_heavyCount m])).ne'
  have hm_pos : ((m : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  rw [hc_val, Nat.cast_add_one]
  unfold heavyWeight
  field_simp [hc_pos, hm_pos, heavyNorm_pos.ne']

theorem hasLLogLMoment_heavyLaw : HasLLogLMoment heavyLaw := by
  refine ⟨hasFirstMoment_heavyLaw, fun s => ?_⟩
  let g : (Fin 2 → ℕ) → ℝ := fun c => offspringSize c * Real.log (max 1 (offspringSize c))
  have hg_nn : ∀ c, 0 ≤ g c := fun c =>
    mul_nonneg (offspringSize_nonneg c) (Real.log_nonneg (le_max_left 1 _))
  have hiff := (pmf_integrable_nonneg_iff_summable (heavyLaw s) hg_nn).symm
  have hsum_equiv : (Summable fun c : Fin 2 → ℕ =>
      (heavyLaw s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c))) ↔
      Integrable g (heavyLaw s).toMeasure := by
    rw [← hiff]
    exact summable_congr fun c => by dsimp only [g]; exact mul_assoc _ _ _
  rw [hsum_equiv, integrable_heavyLaw_nonneg_iff s hg_nn]
  have hp2 : Summable fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))
  have hdom : Summable fun m : ℕ =>
      (12 * Real.log 2 / heavyNorm) * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) :=
    hp2.mul_left _
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (div_nonneg (heavyWeight_nonneg m) heavyNorm_pos.le) (hg_nn _))
    (fun m => ?_) hdom
  have hsize : offspringSize (heavyVec m) = 2 * (heavyCount m : ℝ) := by
    simp [offspringSize, heavyVec, Fin.sum_univ_two, two_mul]
  have hc_ge2 : (2 : ℝ) ≤ (heavyCount m : ℝ) := by exact_mod_cast two_le_heavyCount m
  have hsize_ge1 : 1 ≤ offspringSize (heavyVec m) := by linarith
  -- Bound `2 * heavyCount m ≤ 2 ^ (6 * (m + 1))` using `m + 1 ≤ 2 ^ (m + 1)`
  have hpow_nat : 2 * heavyCount m ≤ 2 ^ (6 * (m + 1)) := by
    have hlt : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
    have h4 : (m + 1) ^ 4 ≤ (2 ^ (m + 1)) ^ 4 := Nat.pow_le_pow_left hlt 4
    calc 2 * heavyCount m
        = 2 ^ 1 * (m + 1) ^ 4 * 2 ^ (m + 1) := by simp [heavyCount, mul_assoc]
      _ ≤ 2 ^ 1 * (2 ^ (m + 1)) ^ 4 * 2 ^ (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
      _ = 2 ^ (1 + (m + 1) * 4 + (m + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (6 * (m + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_real : offspringSize (heavyVec m) ≤ (2 : ℝ) ^ (6 * (m + 1)) := by
    rw [hsize]; exact_mod_cast hpow_nat
  have hlog_le : Real.log (max 1 (offspringSize (heavyVec m))) ≤
      6 * ((m : ℝ) + 1) * Real.log 2 := by
    rw [max_eq_right hsize_ge1]
    have h1 := (Real.log_le_log_iff (by linarith) (by positivity)).2 hpow_real
    rw [Real.log_pow] at h1
    exact h1.trans_eq (by push_cast; ring)
  dsimp only [g]
  calc (heavyWeight m / heavyNorm) *
        (offspringSize (heavyVec m) * Real.log (max 1 (offspringSize (heavyVec m))))
      ≤ (heavyWeight m / heavyNorm) *
          ((2 * (heavyCount m : ℝ)) * (6 * ((m : ℝ) + 1) * Real.log 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (heavyWeight_nonneg m) heavyNorm_pos.le)
        nth_rw 1 [hsize]
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (12 * Real.log 2 / heavyNorm) * (1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
        have hc_pos : (heavyCount m : ℝ) ≠ 0 := by linarith
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.cast_add_one]
        unfold heavyWeight
        field_simp [hc_pos, hm1_ne, heavyNorm_pos.ne']
        ring

/-- **Infinite second moments (`¬ HasSecondMoment heavyLaw`)**: each step's quadratic series term is
at least `2 / heavyNorm > 0` for EVERY `m : ℕ`, so `HasSecondMoment heavyLaw` is provably false! -/
theorem not_hasSecondMoment_heavyLaw : ¬ HasSecondMoment heavyLaw := by
  intro h2
  have hsum := (integrable_heavyLaw_nonneg_iff 0 (fun _ => sq_nonneg _)).1 (h2 0 0)
  have ht0 := hsum.tendsto_atTop_zero
  have hge : ∀ m : ℕ, 2 / heavyNorm ≤ (heavyWeight m / heavyNorm) * (heavyVec m 0 : ℝ) ^ 2 := by
    intro m
    have hc_eq : (heavyVec m 0 : ℝ) = ((m : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (m + 1) := by
      simp [heavyVec, heavyCount]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hval : (heavyWeight m / heavyNorm) * (heavyVec m 0 : ℝ) ^ 2 =
        (((m : ℝ) + 1) * (2 : ℝ) ^ (m + 1)) / heavyNorm := by
      unfold heavyWeight
      rw [show (heavyCount m : ℝ) = ((m : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (m + 1) by simp [heavyCount],
        hc_eq]
      field_simp [hm1_ne, h2m_ne, heavyNorm_pos.ne']
    rw [hval]
    refine div_le_div_of_nonneg_right ?_ heavyNorm_pos.le
    have hm1 : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have hnat : (2 : ℕ) ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos m)
      exact_mod_cast hnat
    nlinarith
  have hle0 : 2 / heavyNorm ≤ 0 := ge_of_tendsto' ht0 hge
  linarith [div_pos two_pos heavyNorm_pos]

/-- Explicit Perron root `r_heavy = 2 * E[c 0] ≥ 4 > 1` of `offspringMean heavyLaw`. -/
noncomputable def heavyPerronRoot : ℝ :=
  2 * ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure

theorem one_lt_heavyPerronRoot : 1 < heavyPerronRoot := by
  have h2 : (2 : ℝ) ≤ ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure := by
    have hmap : (heavyLaw 0).toMeasure = Measure.map heavyVec heavyIndexPMF.toMeasure :=
      (PMF.toMeasure_map heavyVec heavyIndexPMF (Measurable.of_discrete : Measurable heavyVec)).symm
    have hint_nat : Integrable (fun m : ℕ => (heavyCount m : ℝ)) heavyIndexPMF.toMeasure := by
      have h := hasFirstMoment_heavyLaw 0 0
      rw [hmap, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (Measurable.of_discrete : Measurable heavyVec).aemeasurable] at h
      exact h
    have heq : ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure =
        ∫ m, (heavyCount m : ℝ) ∂heavyIndexPMF.toMeasure := by
      rw [hmap, integral_map (Measurable.of_discrete : Measurable heavyVec).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      rfl
    rw [heq]
    calc (2 : ℝ) = ∫ _m, (2 : ℝ) ∂heavyIndexPMF.toMeasure := by simp
      _ ≤ ∫ m, (heavyCount m : ℝ) ∂heavyIndexPMF.toMeasure :=
          integral_mono (integrable_const (2 : ℝ)) hint_nat fun m => by
            exact_mod_cast two_le_heavyCount m
  unfold heavyPerronRoot
  linarith

theorem isPrimitive_and_perron_heavyLaw :
    (offspringMean heavyLaw).IsPrimitive ∧
      (offspringMean heavyLaw).IsPerronTriple heavyPerronRoot ![1, 1] ![1 / 2, 1 / 2] := by
  set μ := ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure
  have hμ_pos : 0 < μ := by
    have := one_lt_heavyPerronRoot
    unfold heavyPerronRoot at this
    linarith
  have hM : offspringMean heavyLaw = !![μ, μ; μ, μ] := by
    have h10 : ∫ c, (c 1 : ℝ) ∂(PMF.map heavyVec heavyIndexPMF).toMeasure =
        ∫ c, (c 0 : ℝ) ∂(PMF.map heavyVec heavyIndexPMF).toMeasure := by
      have hmap : (PMF.map heavyVec heavyIndexPMF).toMeasure =
          Measure.map heavyVec heavyIndexPMF.toMeasure :=
        (PMF.toMeasure_map heavyVec heavyIndexPMF
          (Measurable.of_discrete : Measurable heavyVec)).symm
      rw [hmap, integral_map (Measurable.of_discrete : Measurable heavyVec).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
        integral_map (Measurable.of_discrete : Measurable heavyVec).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    ext s t
    fin_cases s <;> fin_cases t <;> simp [offspringMean, heavyLaw, μ, h10]
  rw [hM]
  refine ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [hμ_pos.le],
    1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp [hμ_pos]⟩,
    ⟨one_lt_heavyPerronRoot.trans' zero_lt_one,
      fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, heavyPerronRoot, μ] <;> ring
  · ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, heavyPerronRoot, μ] <;> ring
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- **Unconditional Infinite-Variance $L \log L$ Kesten–Stigum Witness**:
`heavyLaw` satisfies `HasLLogLMoment` yet has **infinite second moments** (`¬ HasSecondMoment`),
so `BoundedVarianceGW` fails to apply, while our $L \log L$ theorems establish $L^1$ martingale
convergence, conservation of expectation (`∫ W_∞ = 1`), `P(W_∞ > 0) > 0`, `extinctProb < 1`, and
almost-sure convergence of random sample-path proportions to `1 / 2` on `{0 < W_∞}`! -/
theorem llogL_infinite_variance_witness :
    HasLLogLMoment heavyLaw ∧
    ¬ HasSecondMoment heavyLaw ∧
    1 < heavyPerronRoot ∧
    (∀ s : Fin 2, extinctProb heavyLaw s < 1) ∧
    (∫ ω, perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
      (gwMeasure heavyLaw) heavyPerronRoot ![1, 1] ω ∂(gwMeasure heavyLaw) = 1) ∧
    (0 < (gwMeasure heavyLaw).real
      {ω | 0 < perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
        (gwMeasure heavyLaw) heavyPerronRoot ![1, 1] ω}) ∧
    (∀ᵐ ω ∂(gwMeasure heavyLaw),
      0 < perronLimit (gwZ (Pi.single 0 1)) (gwFiltration (Fin 2))
        (gwMeasure heavyLaw) heavyPerronRoot ![1, 1] ω →
      ∀ t : Fin 2,
        Tendsto (fun n => (gwZ (Pi.single 0 1) n ω t : ℝ) /
          ∑ s, (gwZ (Pi.single 0 1) n ω s : ℝ)) atTop (𝓝 (1 / 2))) := by
  have hL := hasLLogLMoment_heavyLaw
  have hnot2 := not_hasSecondMoment_heavyLaw
  have hr := one_lt_heavyPerronRoot
  obtain ⟨hprim, htr⟩ := isPrimitive_and_perron_heavyLaw
  have hz_ne : (Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hmean1 : ∫ ω, perronLimit (gwZ (Pi.single (0 : Fin 2) 1)) (gwFiltration (Fin 2))
      (gwMeasure heavyLaw) heavyPerronRoot ![1, 1] ω ∂(gwMeasure heavyLaw) = 1 := by
    rw [integral_perronLimit_eq_llogL hL htr hr (Pi.single 0 1)]
    simp [Fin.sum_univ_two]
  refine ⟨hL, hnot2, hr, fun s => extinctProb_lt_one_of_supercritical_llogL hL htr hr s,
    hmean1, measureReal_perronLimit_pos_llogL hL htr hr hz_ne, ?_⟩
  refine (ae_tendsto_gwZ_proportions_llogL hL hprim htr hr (Pi.single 0 1)).mono fun ω hω hpos t => ?_
  have hw_eq : (![1 / 2, 1 / 2] : Fin 2 → ℝ) t / ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s =
      1 / 2 := by
    fin_cases t <;> simp [Fin.sum_univ_two] <;> norm_num
  exact hw_eq ▸ hω hpos t

end GaltonWatsonExample

end SOA.Selection

#print axioms SOA.Selection.pgf_extinctProb_eq
#print axioms SOA.Selection.extinctProb_le_of_fixedPoint
#print axioms SOA.Selection.gwMeasure_single_eq_extinctSeq
#print axioms SOA.Selection.gwMeasure_eventually_eq_zero
#print axioms SOA.Selection.canonical_multitypeGW
#print axioms SOA.Selection.canonical_boundedVarianceGW
#print axioms SOA.Selection.MultitypeGW.integral_Z_eq_vecMul
#print axioms SOA.Selection.MultitypeGW.integral_Z_eq_genR
#print axioms SOA.Selection.extinctProb_eq_one_of_perronRoot_lt_one
#print axioms SOA.Selection.extinctProb_lt_one_of_supercritical
#print axioms SOA.Selection.extinctProb_lt_one_of_supercritical_llogL
#print axioms SOA.Selection.MultitypeGW.martingale_perronMartingale
#print axioms SOA.Selection.MultitypeGW.ae_tendsto_perronMartingale
#print axioms SOA.Selection.BoundedVarianceGW.tendsto_l2_perronMartingale
#print axioms SOA.Selection.BoundedVarianceGW.integral_perronLimit_eq
#print axioms SOA.Selection.BoundedVarianceGW.measureReal_perronLimit_pos_ge
#print axioms SOA.Selection.BoundedVarianceGW.ae_tendsto_galtonWatson_perron
#print axioms SOA.Selection.BoundedVarianceGW.ae_tendsto_proportions_on_pos
#print axioms SOA.Selection.tendsto_l1_perronMartingale_llogL
#print axioms SOA.Selection.integral_perronLimit_eq_llogL
#print axioms SOA.Selection.measureReal_perronLimit_pos_llogL
#print axioms SOA.Selection.ae_tendsto_gwZ_perron_llogL
#print axioms SOA.Selection.ae_tendsto_gwZ_proportions_llogL
#print axioms SOA.Selection.GaltonWatsonExample.supercritical_kesten_stigum_witness
#print axioms SOA.Selection.GaltonWatsonExample.subcritical_martingale_collapse_witness
#print axioms SOA.Selection.GaltonWatsonExample.llogL_infinite_variance_witness

