import SOA.Selection.GaltonWatson.Basic
import Mathlib.Probability.Martingale.Convergence

set_option autoImplicit false

/-!
# The Perron Martingale and the $L^2$ Multitype Kesten–Stigum Theorem

Section 4 of the multitype Galton–Watson formalization:

* `perronMartingale`, `perronLimit`, `MultitypeGW.martingale_perronMartingale`, and
  `MultitypeGW.ae_tendsto_perronMartingale`: nonnegative Perron martingale and almost-sure limit
  for any `MultitypeGW` process.
* `BoundedVarianceGW.tendsto_l2_perronMartingale`, `BoundedVarianceGW.integral_perronLimit_eq`,
  `BoundedVarianceGW.measureReal_perronLimit_pos_ge`: $L^2$ convergence, conservation of mean, and
  Paley–Zygmund survival lower bound.
* `BoundedVarianceGW.ae_tendsto_galtonWatson_perron`,
  `BoundedVarianceGW.ae_tendsto_proportions_on_pos`: almost-sure $L^2$ Kesten–Stigum theorem and
  sample-path type proportions on `{0 < W_∞}`.
* `extinctProb_lt_one_of_supercritical`: strictly positive supercritical survival probability from
  every seed type under finite second moments.
-/

open Finset Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace SOA.Selection

variable {T : Type*} [Fintype T] [DecidableEq T]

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

private theorem lintegral_perronMartingale_sub_limit_sq_le [Nonempty T]
    (hB : BoundedVarianceGW T Z ℱ P M σSq) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (hr : 1 < r) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2) ∂P ≤
      ENNReal.ofReal (∑' j : ℕ, ∫ ω,
        (perronMartingale Z r v (j + n + 1) ω - perronMartingale Z r v (j + n) ω) ^ 2 ∂P) := by
  set W := perronMartingale Z r v
  set Wlim := perronLimit Z ℱ P r v
  set a : ℕ → ℝ := fun k => ∫ ω, (W (k + 1) ω - W k ω) ^ 2 ∂P
  have ha_nn : ∀ k, 0 ≤ a k := fun k => integral_nonneg fun _ => sq_nonneg _
  have ha_sum : Summable a := hB.summable_increment_sq htr hr
  have ha_shift : Summable (fun j => a (j + n)) := (summable_nat_add_iff n).2 ha_sum
  have hW_ae := hB.ae_tendsto_perronMartingale htr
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
  calc ∫⁻ ω, ENNReal.ofReal ((W n ω - Wlim ω) ^ 2) ∂P
      = ∫⁻ ω, liminf (fun m => F m ω) atTop ∂P :=
        lintegral_congr_ae (hF_lim.mono fun _ h => h.symm)
    _ ≤ liminf (fun m => ∫⁻ ω, F m ω ∂P) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (∑' j, a (j + n)) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hF_lint)

/-- Square-integrability of `W_n - W_∞` under `1 < r`. -/
theorem sq_integrable_perronMartingale_sub_limit [Nonempty T]
    (hB : BoundedVarianceGW T Z ℱ P M σSq) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (hr : 1 < r) (n : ℕ) :
    Integrable (fun ω => (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2) P := by
  have hWlim_meas : AEStronglyMeasurable (perronLimit Z ℱ P r v) P :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable
  have hdiff_meas :
      AEStronglyMeasurable
        (fun ω => (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2) P :=
    ((((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).aestronglyMeasurable).sub
      hWlim_meas).pow 2
  refine ⟨hdiff_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  exact lt_of_le_of_lt (hB.lintegral_perronMartingale_sub_limit_sq_le htr hr n) ENNReal.ofReal_lt_top

/-- Fatou $L^2$ tail bound for `W_n - W_∞` under `1 < r`. -/
theorem integral_perronMartingale_sub_limit_sq_le [Nonempty T]
    (hB : BoundedVarianceGW T Z ℱ P M σSq) {r : ℝ} {v w : T → ℝ}
    (htr : M.IsPerronTriple r v w) (hr : 1 < r) (n : ℕ) :
    ∫ ω, (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2 ∂P ≤
      ∑' j : ℕ, ∫ ω,
        (perronMartingale Z r v (j + n + 1) ω - perronMartingale Z r v (j + n) ω) ^ 2 ∂P := by
  have hfatou := hB.lintegral_perronMartingale_sub_limit_sq_le htr hr n
  rw [← ofReal_integral_eq_lintegral_ofReal (hB.sq_integrable_perronMartingale_sub_limit htr hr n)
    (ae_of_all _ fun _ => sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).1
    hfatou

/-- **`W_∞` is square-integrable** when `1 < r`. -/
theorem sq_integrable_perronLimit [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    Integrable (fun ω => (perronLimit Z ℱ P r v ω) ^ 2) P := by
  have h0 := hB.sq_integrable_perronMartingale_sub_limit htr hr 0
  have hWlim_meas : AEStronglyMeasurable (perronLimit Z ℱ P r v) P :=
    (ℱ.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).aestronglyMeasurable
  have hW0_meas : AEStronglyMeasurable (perronMartingale Z r v 0) P :=
    ((hB.stronglyAdapted_perronMartingale r v 0).mono (ℱ.le 0)).aestronglyMeasurable
  have hsub := integrable_sub_sq hW0_meas
    (hW0_meas.sub hWlim_meas) (hB.sq_integrable_perronMartingale r v 0) h0
  simpa [sub_sub_cancel] using hsub

/-- **$L^2$ convergence of the Perron martingale (`1 < r`)**:
`∫ ω, (W n ω - W_∞ ω)² ∂P → 0` as `n → ∞`. -/
theorem tendsto_l2_perronMartingale [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    Tendsto (fun n => ∫ ω, (perronMartingale Z r v n ω - perronLimit Z ℱ P r v ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have htail := _root_.tendsto_sum_nat_add fun k =>
    ∫ ω, (perronMartingale Z r v (k + 1) ω - perronMartingale Z r v k ω) ^ 2 ∂P
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => hB.integral_perronMartingale_sub_limit_sq_le htr hr n) htail

/-- **Expectation preservation (`E[W_∞] = E[W_0]`)** under `1 < r` and bounded variance. -/
theorem integral_perronLimit_eq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    ∫ ω, perronLimit Z ℱ P r v ω ∂P = ∫ ω, perronMartingale Z r v 0 ω ∂P := by
  set W := perronMartingale Z r v
  set Wlim := perronLimit Z ℱ P r v
  have hlim_int := hB.integrable_perronLimit htr
  have hsq_tend := hB.tendsto_l2_perronMartingale htr hr
  have hdiff_zero : Tendsto (fun n => (∫ ω, W n ω ∂P - ∫ ω, Wlim ω ∂P) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hsq_tend
    rw [← integral_sub (hB.integrable_perronMartingale r v n) hlim_int]
    exact sq_integral_le_integral_sq
      ((hB.integrable_perronMartingale r v n).sub hlim_int)
      (hB.sq_integrable_perronMartingale_sub_limit htr hr n)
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
  have hsq_lim := hB.sq_integrable_perronLimit htr hr
  have hint_lim := hB.integrable_perronLimit htr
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

omit [DecidableEq T] in
/-- Pointwise $\ell^1$ bound on the projected step noise `ksProjDelta` in terms of `ksDelta`. -/
theorem ksProjDelta_abs_sum_le [Nonempty T] {Ω : Type*} (Z : ℕ → Ω → T → ℕ)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (k : ℕ) (ω : Ω) :
    ∑ s, |ksProjDelta Z M r v w k ω s| ≤
      (1 + (∑ s, w s) * univ.sup' univ_nonempty v) * ∑ s, |ksDelta Z M r k ω s| := by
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
  calc ∑ s, |ksProjDelta Z M r v w k ω s|
      ≤ ∑ s, (|ksDelta Z M r k ω s| +
          w s * (univ.sup' univ_nonempty v * ∑ u, |ksDelta Z M r k ω u|)) :=
        sum_le_sum fun s _ => h1 s
    _ = (1 + (∑ s, w s) * univ.sup' univ_nonempty v) * ∑ s, |ksDelta Z M r k ω s| := by
        rw [sum_add_distrib, ← sum_mul]; ring

/-- Pointwise Duhamel contraction bound on `|ksRemainder Z r v w n ω t|` from an entrywise bound
`|((M - r • vecMulVec v w) ^ m) s u| ≤ CB * θ ^ m`. -/
theorem ksRemainder_abs_le {Ω : Type*} (Z : ℕ → Ω → T → ℕ)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w)
    {CB θ : ℝ} (hBpow : ∀ m s u, |((M - r • vecMulVec v w) ^ m) s u| ≤ CB * θ ^ m)
    (n : ℕ) (ω : Ω) (t : T) :
    |ksRemainder Z r v w n ω t| ≤
      CB * (θ / r) ^ n * (∑ s, |ksRemainder Z r v w 0 ω s|) +
        CB * ∑ k ∈ range n, (θ / r) ^ (n - 1 - k) * (∑ s, |ksProjDelta Z M r v w k ω s|) := by
  have hB_scaled : ∀ m s u,
      |(r ^ m)⁻¹ * ((M - r • vecMulVec v w) ^ m) s u| ≤ CB * (θ / r) ^ m := by
    intro m s u
    rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos htr.pos m)), inv_mul_eq_div]
    calc |((M - r • vecMulVec v w) ^ m) s u| / r ^ m
        ≤ (CB * θ ^ m) / r ^ m :=
          div_le_div_of_nonneg_right (hBpow m s u) (pow_pos htr.pos m).le
      _ = CB * (θ / r) ^ m := by rw [mul_div_assoc, ← div_pow]
  have hduh := congrFun (ksRemainder_duhamel Z htr n ω) t
  rw [hduh, Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun s _ => ?_
    calc |(r ^ n)⁻¹ * (ksRemainder Z r v w 0 ω s * ((M - r • vecMulVec v w) ^ n) s t)|
        = |(r ^ n)⁻¹ * ((M - r • vecMulVec v w) ^ n) s t| * |ksRemainder Z r v w 0 ω s| := by
            rw [← abs_mul]; congr 1; ring
      _ ≤ (CB * (θ / r) ^ n) * |ksRemainder Z r v w 0 ω s| :=
          mul_le_mul_of_nonneg_right (hB_scaled n s t) (abs_nonneg _)
  · rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun s _ => ?_
    calc |(r ^ (n - 1 - k))⁻¹ * (ksProjDelta Z M r v w k ω s *
            ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t)|
        = |(r ^ (n - 1 - k))⁻¹ * ((M - r • vecMulVec v w) ^ (n - 1 - k)) s t| *
            |ksProjDelta Z M r v w k ω s| := by
            rw [← abs_mul]; congr 1; ring
      _ ≤ (CB * (θ / r) ^ (n - 1 - k)) * |ksProjDelta Z M r v w k ω s| :=
          mul_le_mul_of_nonneg_right (hB_scaled _ s t) (abs_nonneg _)
      _ = CB * ((θ / r) ^ (n - 1 - k) * |ksProjDelta Z M r v w k ω s|) := by ring

/-- Pointwise quadratic Duhamel bound on `(ksRemainder Z r v w n ω t) ^ 2` via weighted
Cauchy–Schwarz. -/
theorem ksRemainder_sq_le {Ω : Type*} (Z : ℕ → Ω → T → ℕ)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w)
    {CB θ : ℝ} (hθ0 : 0 ≤ θ) (hθr : θ < r)
    (hBpow : ∀ m s u, |((M - r • vecMulVec v w) ^ m) s u| ≤ CB * θ ^ m)
    (n : ℕ) (ω : Ω) (t : T) :
    (ksRemainder Z r v w n ω t) ^ 2 ≤
      2 * CB ^ 2 * ((θ / r) ^ 2) ^ n * (∑ s, |ksRemainder Z r v w 0 ω s|) ^ 2 +
        (2 * CB ^ 2 * (1 / (1 - θ / r))) *
          ∑ k ∈ range n, (θ / r) ^ (n - 1 - k) * (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2 := by
  set ρ := θ / r
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 htr.pos.le
  have hρ1 : ρ < 1 := (div_lt_one htr.pos).2 hθr
  set V₀ := ∑ s, |ksRemainder Z r v w 0 ω s|
  let U : ℕ → ℝ := fun k => ∑ s, |ksProjDelta Z M r v w k ω s|
  have hS_ρ : ∑ k ∈ range n, ρ ^ (n - 1 - k) ≤ 1 / (1 - ρ) := by
    rw [Finset.sum_range_reflect (fun m => ρ ^ m) n, one_div, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (range n) fun m _ => pow_nonneg hρ0 m
  have habs := ksRemainder_abs_le Z htr hBpow n ω t
  have hsq1 : (ksRemainder Z r v w n ω t) ^ 2 ≤
      (CB * ρ ^ n * V₀ + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 := by
    rw [← sq_abs (ksRemainder Z r v w n ω t)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (CB * ρ ^ n * V₀ + CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 ≤
      2 * (CB * ρ ^ n * V₀) ^ 2 + 2 * (CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 := by
    nlinarith [sq_nonneg (CB * ρ ^ n * V₀ - CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k)]
  have hcs := sq_sum_mul_le (range n) (x := U) (fun k _ => pow_nonneg hρ0 (n - 1 - k))
  have hcs' : (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 ≤
      (1 / (1 - ρ)) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hS_ρ
      (sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)))
  calc (ksRemainder Z r v w n ω t) ^ 2
      ≤ 2 * (CB * ρ ^ n * V₀) ^ 2 + 2 * CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 := by
          linarith [show (CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 =
            CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 by ring]
    _ ≤ 2 * CB ^ 2 * (ρ ^ 2) ^ n * V₀ ^ 2 +
          (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k) ^ 2 := by
          have h1 : 2 * (CB * ρ ^ n * V₀) ^ 2 = 2 * CB ^ 2 * (ρ ^ 2) ^ n * V₀ ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul']; ring
          have h2 : 2 * CB ^ 2 * (∑ k ∈ range n, ρ ^ (n - 1 - k) * U k) ^ 2 ≤
              (2 * CB ^ 2 * (1 / (1 - ρ))) * ∑ k ∈ range n, ρ ^ (n - 1 - k) * (U k) ^ 2 := by
            rw [mul_assoc (2 * CB ^ 2)]
            exact mul_le_mul_of_nonneg_left hcs' (by positivity)
          linarith

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem measurable_ksRemainder (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (r : ℝ) (v w : T → ℝ) (n : ℕ) (s : T) :
    Measurable (fun ω => ksRemainder Z r v w n ω s) :=
  ((hB.measurable_Z_real n s).div_const _).sub
    (((hB.stronglyAdapted_perronMartingale r v n).mono (ℱ.le n)).measurable.mul_const _)

omit [DecidableEq T] [IsProbabilityMeasure P] in
theorem integrable_ksRemainder_sq (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (r : ℝ) (v w : T → ℝ) (n : ℕ) (s : T) :
    Integrable (fun ω => (ksRemainder Z r v w n ω s) ^ 2) P :=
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

omit [DecidableEq T] [IsProbabilityMeasure P] in
private theorem integrable_ksDelta_sq (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (r : ℝ) (k : ℕ) (s : T) :
    Integrable (fun ω => (ksDelta Z M r k ω s) ^ 2) P := by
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
  rw [this]
  exact hnum.const_mul _

omit [DecidableEq T] in
private theorem ksProjDelta_abs_sum_sq_le [Nonempty T] {Ω : Type*} (Z : ℕ → Ω → T → ℕ)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (k : ℕ) (ω : Ω) :
    let K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
    (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2 ≤
      (K_proj ^ 2 * (Fintype.card T : ℝ)) * ∑ s, (ksDelta Z M r k ω s) ^ 2 := by
  intro K_proj
  have hnn : 0 ≤ ∑ s, |ksProjDelta Z M r v w k ω s| := sum_nonneg fun _ _ => abs_nonneg _
  have hsq1 : (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2 ≤
      K_proj ^ 2 * (∑ s, |ksDelta Z M r k ω s|) ^ 2 := by
    have := pow_le_pow_left₀ hnn (ksProjDelta_abs_sum_le Z htr k ω) 2
    rwa [mul_pow] at this
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1 : ℝ))
    (fun s => |ksDelta Z M r k ω s|)
  simp only [one_mul, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  calc (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2
      ≤ K_proj ^ 2 * ((Fintype.card T : ℝ) * ∑ s, (ksDelta Z M r k ω s) ^ 2) :=
        hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    _ = _ := by ring

omit [DecidableEq T] [IsProbabilityMeasure P] in
/-- $L^2$ integrability for the $\ell^1$-norm of `ksProjDelta`. -/
theorem integrable_ksProjDelta_abs_sum_sq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (k : ℕ) :
    Integrable (fun ω => (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2) P := by
  set K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
  have hDelta_meas : ∀ s, Measurable (fun ω => ksDelta Z M r k ω s) := fun s =>
    (((hB.measurable_Z_real (k + 1) s).sub
      (Finset.measurable_sum univ fun u _ => (hB.measurable_Z_real k u).mul_const _)).div_const _)
  have hU_meas : Measurable (fun ω => ∑ s, |ksProjDelta Z M r v w k ω s|) :=
    Finset.measurable_sum univ fun s _ =>
      continuous_abs.measurable.comp
        ((hDelta_meas s).sub
          ((Finset.measurable_sum univ fun u _ => (hDelta_meas u).mul_const (v u)).mul_const
            (w s)))
  have hrhs_int : Integrable (fun ω =>
      (K_proj ^ 2 * (Fintype.card T : ℝ)) * ∑ s, (ksDelta Z M r k ω s) ^ 2) P :=
    (integrable_finsetSum _ fun s _ => hB.integrable_ksDelta_sq r k s).const_mul _
  exact hrhs_int.mono' (hU_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact ksProjDelta_abs_sum_sq_le Z htr k ω)

/-- Geometric $L^2$ decay `O(r^{-k})` for the $\ell^1$-norm of `ksProjDelta`. -/
theorem integral_ksProjDelta_abs_sum_sq_le [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (k : ℕ) :
    let K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
    ∫ ω, (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2 ∂P ≤
      (K_proj ^ 2 * (Fintype.card T : ℝ) ^ 2 * σSq *
        (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
        (r⁻¹) ^ k := by
  intro K_proj
  have hrhs_int : Integrable (fun ω =>
      (K_proj ^ 2 * (Fintype.card T : ℝ)) * ∑ s, (ksDelta Z M r k ω s) ^ 2) P :=
    (integrable_finsetSum _ fun s _ => hB.integrable_ksDelta_sq r k s).const_mul _
  have hint_le := integral_mono (hB.integrable_ksProjDelta_abs_sum_sq htr k) hrhs_int
    (fun ω => ksProjDelta_abs_sum_sq_le Z htr k ω)
  rw [integral_const_mul, integral_finsetSum _ fun s _ => hB.integrable_ksDelta_sq r k s] at hint_le
  have hstep_s : ∀ s, ∫ ω, (ksDelta Z M r k ω s) ^ 2 ∂P ≤
      (σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2 := fun s => by
    have he : ∀ ω, (ksDelta Z M r k ω s) ^ 2 =
        ((r ^ (k + 1)) ^ 2)⁻¹ * ((Z (k + 1) ω s : ℝ) - ∑ u, (Z k ω u : ℝ) * M u s) ^ 2 :=
      fun _ => by rw [ksDelta, div_pow, div_eq_inv_mul]
    simp_rw [he]
    rw [integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hB.step_sq_le k s) (inv_nonneg.2 (sq_nonneg _))
  have hsum_s : ∑ s : T, ∫ ω, (ksDelta Z M r k ω s) ^ 2 ∂P ≤
      (Fintype.card T : ℝ) * ((σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2) := by
    simpa using sum_le_card_nsmul univ _ _ fun s _ => hstep_s s
  have hr0 : r ≠ 0 := htr.pos.ne'
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0
  calc ∫ ω, (∑ s, |ksProjDelta Z M r v w k ω s|) ^ 2 ∂P
      ≤ (K_proj ^ 2 * (Fintype.card T : ℝ)) *
          ((Fintype.card T : ℝ) * ((σSq * ∑ u, ∫ ω, (Z k ω u : ℝ) ∂P) / (r ^ (k + 1)) ^ 2)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left hsum_s (by positivity))
    _ ≤ (K_proj ^ 2 * (Fintype.card T : ℝ)) *
          ((Fintype.card T : ℝ) *
            ((σSq * ((((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) *
              r ^ k)) / (r ^ (k + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB.sum_integral_Z_le htr k) hB.σSq_nonneg) (sq_nonneg _))
          (Nat.cast_nonneg _)) (by positivity)
    _ = (K_proj ^ 2 * (Fintype.card T : ℝ) ^ 2 * σSq *
          (((fun s => ∫ ω, (Z 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v) / r ^ 2) *
          (r⁻¹) ^ k := by
        rw [inv_pow, pow_succ]
        field_simp [hr0, hrk]
        ring

/-- **$L^2$ summability of the Kesten–Stigum remainder**:
`∑' n, E[(R n ω t)²] < ∞` when `M` is primitive and `1 < r`. -/
theorem summable_ksRemainder_sq [Nonempty T] (hB : BoundedVarianceGW T Z ℱ P M σSq)
    (hM : M.IsPrimitive) {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (t : T) :
    Summable fun n : ℕ => ∫ ω, (ksRemainder Z r v w n ω t) ^ 2 ∂P := by
  obtain ⟨CB, θ, hθ0, hθr, hBpow⟩ := hM.exists_sub_vecMulVec_pow_le htr
  set ρ := θ / r
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 htr.pos.le
  have hρ1 : ρ < 1 := (div_lt_one htr.pos).2 hθr
  let V₀ : Ω → ℝ := fun ω => ∑ s, |ksRemainder Z r v w 0 ω s|
  let U : ℕ → Ω → ℝ := fun k ω => ∑ s, |ksProjDelta Z M r v w k ω s|
  have hV₀_sq_int : Integrable (fun ω => (V₀ ω) ^ 2) P :=
    integrable_finset_sum_sq univ
      (fun s _ => (continuous_abs.measurable.comp (hB.measurable_ksRemainder r v w 0 s)).aestronglyMeasurable)
      (fun s _ => by simpa [sq_abs] using hB.integrable_ksRemainder_sq r v w 0 s)
  have hU_sq_int : ∀ k, Integrable (fun ω => (U k ω) ^ 2) P :=
    fun k => hB.integrable_ksProjDelta_abs_sum_sq htr k
  set K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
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
      ((integrable_finsetSum _ fun k _ => (hU_sq_int k).const_mul _).const_mul _)
  have hint_R := integral_mono (hB.integrable_ksRemainder_sq r v w n t) hrhs_n
    (fun ω => ksRemainder_sq_le Z htr hθ0 hθr hBpow n ω t)
  rw [integral_add (hV₀_sq_int.const_mul _)
    ((integrable_finsetSum _ fun k _ => (hU_sq_int k).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => (hU_sq_int k).const_mul _] at hint_R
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
            sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hB.integral_ksProjDelta_abs_sum_sq_le htr k)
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
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((ksRemainder Z r v w n ω t) ^ 2)
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp ((hB.measurable_ksRemainder r v w n t).pow_const 2)
  have htsum_lt_top : ∫⁻ ω, (∑' n, f n ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n => (hf_meas n).aemeasurable]
    have hlint_eq : ∀ n, ∫⁻ ω, f n ω ∂P =
        ENNReal.ofReal (∫ ω, (ksRemainder Z r v w n ω t) ^ 2 ∂P) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hB.integrable_ksRemainder_sq r v w n t)
        (ae_of_all _ fun _ => sq_nonneg _)).symm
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

end SOA.Selection
