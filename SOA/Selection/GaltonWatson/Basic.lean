import SOA.LinearAlgebra.PerronFrobenius
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option autoImplicit false

/-!
# Multitype Galton–Watson Processes: PGF, Canonical Construction, and Mean Evolution

Foundational layer of the stochastic multitype Galton–Watson formalization:

* `L2Helpers`: measurability, $L^2$ integrability, Cauchy–Schwarz, and Paley–Zygmund helpers.
* **Section 1 (`PGF`)**: multitype probability generating function `pgf`, monotone extinction
  iterates `extinctSeq`, and minimal extinction fixed point `extinctProb`.
* **Section 2 (`CanonicalConstruction`)**: canonical branching probability space `GWSpc T` on
  `Measure.infinitePi`, filtration `gwFiltration`, process `gwZ`, exact PGF identity
  `gwMeasure_single_eq_extinctSeq`, and extinction probability `gwMeasure_eventually_eq_zero`.
* **Section 3 (`MultitypeGW`, `CanonicalInstances`)**: general filtered `MultitypeGW` and
  `BoundedVarianceGW` interfaces, canonical instances `canonical_multitypeGW` and
  `canonical_boundedVarianceGW`, unconditional mean evolution `integral_Z_eq_vecMul` /
  and subcritical almost-sure extinction
  `extinctProb_eq_one_of_perronRoot_lt_one`.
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
@[simp] theorem zero_mem_unitCube : (0 : T → ℝ) ∈ UnitCube T :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one⟩

omit [Fintype T] [DecidableEq T] in
@[simp] theorem one_mem_unitCube : (1 : T → ℝ) ∈ UnitCube T :=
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
@[simp] theorem pgf_one_apply (p : T → PMF (T → ℕ)) (s : T) : pgf p s 1 = 1 :=
  congrFun (pgf_one p) s

omit [DecidableEq T] in
@[simp] theorem pgf_zero_apply (p : T → PMF (T → ℕ)) (s : T) :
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
@[simp] theorem extinctSeq_zero (p : T → PMF (T → ℕ)) : extinctSeq p 0 = 0 := rfl

omit [DecidableEq T] in
@[simp] theorem extinctSeq_succ (p : T → PMF (T → ℕ)) (n : ℕ) :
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
  exact le_ciSup_of_le (hbdd s) 0 (by simp)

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
@[simp] theorem gwZ_zero (z₀ : T → ℕ) (ω : GWSpc T) : gwZ z₀ 0 ω = z₀ := rfl

omit [DecidableEq T] in
@[simp] theorem gwZ_succ (z₀ : T → ℕ) (n : ℕ) (ω : GWSpc T) (t : T) :
    gwZ z₀ (n + 1) ω t = ∑ s, ∑ k ∈ range (gwZ z₀ n ω s), gwOffspring (n, s, k) ω t := rfl

omit [DecidableEq T] in
theorem gwZ_eq_zero_mono (z₀ : T → ℕ) {n : ℕ} {ω : GWSpc T} (h0 : gwZ z₀ n ω = 0) :
    gwZ z₀ (n + 1) ω = 0 := by
  funext t
  simp [h0]

theorem measurable_sum_range {Ω M : Type*} {m : MeasurableSpace Ω}
    [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {N : Ω → ℕ} (hN : Measurable[m] N) {f : ℕ → Ω → M} (hf : ∀ k, Measurable[m] (f k)) :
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
    exact Finset.measurable_sum univ fun s _ => measurable_sum_range (ih' s) (hξ s)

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
  | zero => simp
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
      simp [H]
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
      ext ω; simp [H]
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

/-! #### General Step Sums on `GWSpc T` -/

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
  exact measurable_sum_range hN hξ

omit [DecidableEq T] in
theorem measurable_gwStepSum (φ : T → (T → ℕ) → ℝ) (z₀ : T → ℕ) (n : ℕ) :
    Measurable (gwStepSum φ z₀ n) :=
  (measurable_gwStepSum_filt φ z₀ n).mono ((gwFiltration T).le (n + 1)) le_rfl

omit [DecidableEq T] in
private theorem lintegral_gwStepSum_nonneg {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_nn : ∀ s c, 0 ≤ φ s c)
    (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure) (z₀ : T → ℕ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (gwStepSum φ z₀ n ω) ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c, φ s c ∂(p s).toMeasure) := by
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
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
  exact hlint_eq.trans hrhs_eq

omit [DecidableEq T] in
/-- Integrability of a nonnegative `gwStepSum` via `lintegral_gw_disintegrate`. -/
theorem integrable_gwStepSum_nonneg {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_nn : ∀ s c, 0 ≤ φ s c)
    (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure) (z₀ : T → ℕ) (n : ℕ) :
    Integrable (gwStepSum φ z₀ n) (gwMeasure p) := by
  have hstep_nn : ∀ ω, 0 ≤ gwStepSum φ z₀ n ω := fun _ =>
    sum_nonneg fun s _ => sum_nonneg fun _ _ => hφ_nn s _
  refine ⟨(measurable_gwStepSum φ z₀ n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hstep_nn),
    lintegral_gwStepSum_nonneg hp1 hφ_nn hφ_int z₀ n]
  exact ENNReal.ofReal_lt_top

omit [DecidableEq T] in
/-- Expectation of a nonnegative `gwStepSum` via `lintegral_gw_disintegrate`. -/
theorem integral_gwStepSum_nonneg {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_nn : ∀ s c, 0 ≤ φ s c)
    (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure) (z₀ : T → ℕ) (n : ℕ) :
    ∫ ω, gwStepSum φ z₀ n ω ∂(gwMeasure p) =
      ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) * ∫ c, φ s c ∂(p s).toMeasure := by
  have hstep_nn : ∀ ω, 0 ≤ gwStepSum φ z₀ n ω := fun _ =>
    sum_nonneg fun s _ => sum_nonneg fun _ _ => hφ_nn s _
  have h1 := ofReal_integral_eq_lintegral_ofReal
    (integrable_gwStepSum_nonneg hp1 hφ_nn hφ_int z₀ n) (ae_of_all _ hstep_nn)
  rw [lintegral_gwStepSum_nonneg hp1 hφ_nn hφ_int z₀ n] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hstep_nn)
    (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (hφ_nn s)))).1 h1

omit [DecidableEq T] in
/-- Fixed-population variance identity for centered i.i.d. offspring sums on `GWSpc T`. -/
theorem integral_gwStepSum_centered_det_sq {p : T → PMF (T → ℕ)}
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (n : ℕ) (z : T → ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    ∫ ω, (∑ s, ∑ k ∈ range (z s), φc s (gwOffspring (n, s, k) ω)) ^ 2 ∂(gwMeasure p) =
      ∑ s, (z s : ℝ) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure := by
  classical
  intro φc
  set P := gwMeasure p
  have hφc_sq_int : ∀ s, Integrable (fun c => (φc s c) ^ 2) (p s).toMeasure := fun s =>
    integrable_sub_sq Measurable.of_discrete.aestronglyMeasurable aestronglyMeasurable_const
      (hφ2_int s) (integrable_const _)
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

omit [DecidableEq T] in
/-- Conditional expectation of a centered offspring step sum given `gwFiltration T n` is `0`. -/
theorem condExp_gwStepSum_centered_eq_zero {p : T → PMF (T → ℕ)}
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ)
    (h1_int : Integrable (gwStepSum (fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure) z₀ n)
      (gwMeasure p)) :
    (gwMeasure p)[gwStepSum (fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure) z₀ n |
      gwFiltration T n] =ᵐ[gwMeasure p] 0 := by
  let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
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

omit [DecidableEq T] in
theorem lintegral_sq_gwStepSum_centered {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    ∫⁻ ω, ENNReal.ofReal ((gwStepSum φc z₀ n ω) ^ 2) ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure) := by
  intro φc
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
  have hφc_sq_int : ∀ s, Integrable (fun c => (φc s c) ^ 2) (p s).toMeasure := fun s =>
    integrable_sub_sq Measurable.of_discrete.aestronglyMeasurable aestronglyMeasurable_const
      (hφ2_int s) (integrable_const _)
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
    rw [← integral_gwStepSum_centered_det_sq hφ_int hφ2_int n z]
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
  exact hlint_eq.trans hrhs_eq

omit [DecidableEq T] in
/-- Square-integrability of a centered `gwStepSum`. -/
theorem integrable_sq_gwStepSum_centered {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    Integrable (fun ω => (gwStepSum φc z₀ n ω) ^ 2) (gwMeasure p) := by
  intro φc
  refine ⟨((measurable_gwStepSum φc z₀ n).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _),
    lintegral_sq_gwStepSum_centered hp1 hφ_int hφ2_int z₀ n]
  exact ENNReal.ofReal_lt_top

omit [DecidableEq T] in
/-- $L^1$ integrability of a centered `gwStepSum`. -/
theorem integrable_gwStepSum_centered {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    Integrable (gwStepSum φc z₀ n) (gwMeasure p) :=
  integrable_of_sq_integrable (measurable_gwStepSum _ z₀ n).aestronglyMeasurable
    (integrable_sq_gwStepSum_centered hp1 hφ_int hφ2_int z₀ n)

omit [DecidableEq T] in
/-- $L^2$ second-moment upper bound for a centered `gwStepSum`. -/
theorem integral_sq_gwStepSum_centered_le {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {φ : T → (T → ℕ) → ℝ} (hφ_int : ∀ s, Integrable (φ s) (p s).toMeasure)
    (hφ2_int : ∀ s, Integrable (fun c => (φ s c) ^ 2) (p s).toMeasure)
    (z₀ : T → ℕ) (n : ℕ) :
    let φc : T → (T → ℕ) → ℝ := fun s c => φ s c - ∫ c', φ s c' ∂(p s).toMeasure
    ∫ ω, (gwStepSum φc z₀ n ω) ^ 2 ∂(gwMeasure p) ≤
      ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c, (φ s c) ^ 2 ∂(p s).toMeasure := by
  intro φc
  set P := gwMeasure p
  set μφ : T → ℝ := fun s => ∫ c', φ s c' ∂(p s).toMeasure
  have hsq_val : ∫ ω, (gwStepSum φc z₀ n ω) ^ 2 ∂(gwMeasure p) =
      ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) * ∫ c, (φc s c) ^ 2 ∂(p s).toMeasure := by
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (integrable_sq_gwStepSum_centered hp1 hφ_int hφ2_int z₀ n) (ae_of_all _ fun _ => sq_nonneg _)
    rw [lintegral_sq_gwStepSum_centered hp1 hφ_int hφ2_int z₀ n] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
      (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))).1 h1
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

omit [DecidableEq T] in
private theorem lintegral_canonical_step_diff_sq {p : T → PMF (T → ℕ)} (hp2 : HasSecondMoment p)
    (z₀ : T → ℕ) (n : ℕ) (t : T) :
    ∫⁻ ω, ENNReal.ofReal (((gwZ z₀ (n + 1) ω t : ℝ) -
        ∑ s, (gwZ z₀ n ω s : ℝ) * offspringMean p s t) ^ 2) ∂(gwMeasure p) =
      ENNReal.ofReal (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c, ((c t : ℝ) - offspringMean p s t) ^ 2 ∂(p s).toMeasure) := by
  simpa only [gwStepSum, gwZ_succ, Nat.cast_sum, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, offspringMean, of_apply] using
    lintegral_sq_gwStepSum_centered hp2.hasFirstMoment (φ := fun _ c => (c t : ℝ))
      (fun s => hp2.hasFirstMoment s t) (fun s => hp2 s t) z₀ n

omit [DecidableEq T] in
/-- Per-step $L^2$ integrability for centered increments of `gwZ` under `HasSecondMoment p`. -/
theorem integrable_canonical_step_diff_sq {p : T → PMF (T → ℕ)} (hp2 : HasSecondMoment p)
    (z₀ : T → ℕ) (n : ℕ) (t : T) :
    Integrable
      (fun ω => ((gwZ z₀ (n + 1) ω t : ℝ) -
        ∑ s, (gwZ z₀ n ω s : ℝ) * offspringMean p s t) ^ 2) (gwMeasure p) := by
  have hgw := canonical_multitypeGW hp2.hasFirstMoment z₀
  have hZr_meas : ∀ k u, Measurable (fun ω => (gwZ z₀ k ω u : ℝ)) := fun k u =>
    measurable_comp_at (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
      ((hgw.adapted k u).mono ((gwFiltration T).le k) le_rfl)
  refine ⟨(((hZr_meas (n + 1) t).sub
      (Finset.measurable_sum univ fun s _ => (hZr_meas n s).mul_const _)).pow_const 2)
      |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _),
    lintegral_canonical_step_diff_sq hp2 z₀ n t]
  exact ENNReal.ofReal_lt_top

omit [DecidableEq T] in
/-- Per-step variance bound for centered increments of `gwZ` under `HasSecondMoment p`. -/
theorem integral_canonical_step_diff_sq_le {p : T → PMF (T → ℕ)} (hp2 : HasSecondMoment p)
    (z₀ : T → ℕ) (n : ℕ) (t : T) :
    ∫ ω, ((gwZ z₀ (n + 1) ω t : ℝ) -
        ∑ s, (gwZ z₀ n ω s : ℝ) * offspringMean p s t) ^ 2 ∂(gwMeasure p) ≤
      offspringVarBound p * ∑ s, ∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p) := by
  set P := gwMeasure p
  set M := offspringMean p
  have hval : ∫ ω, ((gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * M s t) ^ 2 ∂P =
      ∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) *
        ∫ c, ((c t : ℝ) - M s t) ^ 2 ∂(p s).toMeasure := by
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (integrable_canonical_step_diff_sq hp2 z₀ n t) (ae_of_all _ fun _ => sq_nonneg _)
    rw [lintegral_canonical_step_diff_sq hp2 z₀ n t] at h1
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
        (integrable_canonical_step_diff_sq hp2 z₀ n t) hlin_sq
      simpa [M, sub_add_cancel] using hadd
  exact
    { toMultitypeGW := hgw
      σSq_nonneg := offspringVarBound_nonneg p
      sq_integrable := hsq_all
      step_sq_le := integral_canonical_step_diff_sq_le hp2 z₀ }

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

end SOA.Selection
