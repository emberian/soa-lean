import SOA.Selection.GaltonWatson.KestenStigumL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

/-!
# The Weak-Moment $L \log L$ Multitype Kesten–Stigum Theorem and Concrete Witnesses

Sections 5–6 of the multitype Galton–Watson formalization:

* **Section 5 (`LLogLKestenStigum`)**: level-dependent offspring truncation at `A * r ^ n` on
  `GWSpc T`, proving $L^1$ convergence `tendsto_l1_perronMartingale_llogL`, conservation of mean
  `integral_perronLimit_eq_llogL`, strictly positive supercritical survival
  `extinctProb_lt_one_of_supercritical_llogL`, and almost-sure Kesten–Stigum convergence
  `ae_tendsto_gwZ_perron_llogL` / `ae_tendsto_gwZ_proportions_llogL` under `HasLLogLMoment` without
  second moments.
* **Section 6 (`GaltonWatsonExample`)**: concrete non-vacuity and sharpness witnesses, including
  `supercritical_kesten_stigum_witness`, `subcritical_martingale_collapse_witness`, and the
  infinite-variance witness `llogL_infinite_variance_witness`
  (`HasLLogLMoment ∧ ¬ HasSecondMoment`).
-/

open Finset Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace SOA.Selection

variable {T : Type*} [Fintype T] [DecidableEq T]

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

theorem summable_of_ennreal_tsum_le {β : Type*} {a : β → ℝ} {B : ℝ}
    (ha : ∀ b, 0 ≤ a b) (hle : (∑' b, ENNReal.ofReal (a b)) ≤ ENNReal.ofReal B) :
    Summable a := by
  have hne_top : (∑' b, ENNReal.ofReal (a b)) ≠ ∞ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hnn : Summable (fun b => (a b).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne_top
  exact (NNReal.summable_coe.2 hnn).congr fun b => Real.coe_toNNReal _ (ha b)

theorem tsum_le_of_ennreal_tsum_le {β : Type*} {a : β → ℝ} {B : ℝ}
    (ha : ∀ b, 0 ≤ a b) (hB : 0 ≤ B)
    (hle : (∑' b, ENNReal.ofReal (a b)) ≤ ENNReal.ofReal B) :
    (∑' b, a b) ≤ B := by
  rw [← ENNReal.ofReal_tsum_of_nonneg ha (summable_of_ennreal_tsum_le ha hle)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hle

theorem summable_trunc_sq {A r x : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ => (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hrinv0 hrinv1).mul_right (x ^ 2))
  split_ifs
  · exact le_rfl
  · rw [zero_mul]; positivity

/-- **Truncated $L^2$ geometric sum estimate (first moments alone!)**:
for `0 < A`, `1 < r`, and `0 ≤ x`,
`∑' n : ℕ, (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2 ≤ (r / (r - 1)) * A * x`. -/
theorem tsum_trunc_sq_le {A r x : ℝ} (hA : 0 < A) (hr : 1 < r) (hx : 0 ≤ x) :
    (∑' n : ℕ, (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2) ≤
      (r / (r - 1)) * A * x := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_sub : 0 < r - 1 := sub_pos.2 hr
  have hrinv0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hrinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let f : ℕ → ℝ := fun n => (if x ≤ A * r ^ n then (r⁻¹) ^ n else 0) * x ^ 2
  have hsum : Summable f := summable_trunc_sq hr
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

private theorem tailGen_indicator_eq_zero_of_notMem_range {A r x : ℝ} (hA : 1 ≤ A) (hr : 1 < r)
    (hx1 : 1 < x) {n : ℕ} (hn : n ∉ range (Nat.floor (Real.log x / Real.log r) + 1)) :
    (if A * r ^ n < x then (1 : ℝ) else 0) = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hxp : 0 < x := zero_lt_one.trans hx1
  set N := Nat.floor (Real.log x / Real.log r) + 1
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

theorem summable_tailGen_indicator {A r x : ℝ} (hA : 1 ≤ A) (hr : 1 < r) :
    Summable (fun n : ℕ => if A * r ^ n < x then (1 : ℝ) else 0) := by
  by_cases hx1 : x ≤ 1
  · refine summable_zero.congr fun n => ?_
    have hge : 1 ≤ A * r ^ n := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hr.le)
    simp [not_lt.2 (hx1.trans hge)]
  · exact summable_of_ne_finset_zero fun _ hn =>
      tailGen_indicator_eq_zero_of_notMem_range hA hr (not_le.1 hx1) hn

/-- **$L \log L$ generation-count bound**: for `1 ≤ A` and `1 < r`,
`tailGenSum A r x ≤ Real.log (max 1 x) / Real.log r + 1`. -/
theorem tailGenSum_le {A r x : ℝ} (hA : 1 ≤ A) (hr : 1 < r) :
    tailGenSum A r x ≤ Real.log (max 1 x) / Real.log r + 1 := by
  have hlogr : 0 < Real.log r := Real.log_pos hr
  by_cases hx1 : x ≤ 1
  · rw [tailGenSum_eq_zero_of_le (zero_le_one.trans hA) hr.le (hx1.trans hA)]
    have hlog_nn : 0 ≤ Real.log (max 1 x) := Real.log_nonneg (le_max_left 1 x)
    positivity
  · push Not at hx1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    set N := Nat.floor (Real.log x / Real.log r) + 1
    have hsupp : ∀ n ∉ range N, (if A * r ^ n < x then (1 : ℝ) else 0) = 0 :=
      fun _ hn => tailGen_indicator_eq_zero_of_notMem_range hA hr hx1 hn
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
  have hle := tailGenSum_le (x := offspringSize c) hA hr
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
      have hle := tailGenSum_le (A := (m : ℝ) + 1) (x := offspringSize c)
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) hr
      calc (p s c).toReal * offspringSize c * tailGenSum ((m : ℝ) + 1) r (offspringSize c)
          ≤ (p s c).toReal * offspringSize c *
              (Real.log (max 1 (offspringSize c)) / Real.log r + 1) :=
            mul_le_mul_of_nonneg_left hle
              (mul_nonneg ENNReal.toReal_nonneg (offspringSize_nonneg c))
        _ = bound c := by dsimp only [bound]; ring
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  simpa [llogLDefect] using tendsto_finsetSum univ fun s _ => hs_tend s

/-! #### General Step Sums & Level-Dependent Offspring Truncation on `GWSpc T` -/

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
private theorem lintegral_sq_gwStepSum_centered {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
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
theorem truncFn_nonneg (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) :
    0 ≤ truncFn A r n t c := by
  simp only [truncFn]; split_ifs <;> positivity

omit [DecidableEq T] in
theorem truncFn_le (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) :
    truncFn A r n t c ≤ max 0 (A * r ^ n) := by
  simp only [truncFn]
  split_ifs with h
  · exact ((coord_le_offspringSize c t).trans h).trans (le_max_right _ _)
  · exact le_max_left 0 _

omit [DecidableEq T] in
theorem tailFn_nonneg (A r : ℝ) (n : ℕ) (t : T) (c : T → ℕ) :
    0 ≤ tailFn A r n t c := by
  simp only [tailFn]; split_ifs <;> positivity

omit [DecidableEq T] in
theorem integrable_truncFn (p : T → PMF (T → ℕ)) (A r : ℝ) (n : ℕ) (s t : T) :
    Integrable (truncFn A r n t) (p s).toMeasure :=
  (integrable_const (max 0 (A * r ^ n))).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncFn_nonneg A r n t c)]
      exact truncFn_le A r n t c)

omit [DecidableEq T] in
theorem integrable_sq_truncFn (p : T → PMF (T → ℕ)) (A r : ℝ) (n : ℕ) (s t : T) :
    Integrable (fun c => (truncFn A r n t c) ^ 2) (p s).toMeasure :=
  (integrable_const ((max 0 (A * r ^ n)) ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (truncFn_nonneg A r n t c) (truncFn_le A r n t c) 2)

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
      ← integral_add (integrable_truncFn p A r n s t) (integrable_tailFn hp1 A r n s t)]
    exact integral_congr_ae (ae_of_all _ fun c => (truncFn_add_tailFn A r n t c).symm)
  have hstep : (gwZ z₀ (n + 1) ω t : ℝ) - ∑ s, (gwZ z₀ n ω s : ℝ) * offspringMean p s t =
      gwStepSum (fun s c => truncFn A r n t c - ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω +
        gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω -
        ∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure := by
    simp only [gwZ_succ, Nat.cast_sum, gwStepSum, hM_split, mul_add, sum_add_distrib,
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

/-- Per-generation $L^2$ upper bound on the scaled centered truncated step increment at cutoff
`A * r ^ n`. -/
theorem integral_truncCentered_div_sq_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp1 : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (A : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) /
      univ.inf' univ_nonempty v
    ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
        ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 ∂(gwMeasure p) ≤
      (C₀ / r ^ 2) * ∑ s : T, ∑' c : T → ℕ,
        (p s c).toReal * ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) *
          (offspringSize c) ^ 2) := by
  have : Countable (T → ℕ) := inferInstance
  intro C₀
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  have hstep := integral_sq_gwStepSum_centered_le hp1
    (fun s => integrable_truncFn p A r n s t)
    (fun s => integrable_sq_truncFn p A r n s t) z₀ n
  have hdiv_eq : ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
        ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 ∂P =
      ((r ^ (n + 1)) ^ 2)⁻¹ *
        ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
          ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω) ^ 2 ∂P := by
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
          integral_mono (integrable_sq_truncFn p A r n s t) hg_int hpw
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
  have h1 := mul_le_mul_of_nonneg_left (hstep.trans hsum_step)
    (inv_nonneg.2 (sq_nonneg (r ^ (n + 1))))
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
  set C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  set a : ℕ → ℝ := fun n =>
    ∫ ω, (gwStepSum (fun s c => truncFn A r n t c -
      ∫ c', truncFn A r n t c' ∂(p s).toMeasure) z₀ n ω / r ^ (n + 1)) ^ 2 ∂P
  have ha_nn : ∀ n, 0 ≤ a n := fun _ => integral_nonneg fun _ => sq_nonneg _
  have ha_le := fun n => integral_truncCentered_div_sq_le hp1 htr A z₀ t n
  set B := (C₀ / r ^ 2) * ((r / (r - 1)) * A) *
    ∑ s : T, ∑' c : T → ℕ, (p s c).toReal * offspringSize c
  refine summable_of_ennreal_tsum_le ha_nn (B := B) ?_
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
          have hsum_c : Summable fun n : ℕ => (p s c).toReal *
              ((if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2) :=
            (summable_trunc_sq (A := A) (x := offspringSize c) hr).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> positivity) hsum_c,
            tsum_mul_left]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (p s c).toReal * ∑' n : ℕ,
                (if offspringSize c ≤ A * r ^ n then (r⁻¹) ^ n else 0) * (offspringSize c) ^ 2
              ≤ (p s c).toReal * ((r / (r - 1)) * A * offspringSize c) :=
                mul_le_mul_of_nonneg_left (tsum_trunc_sq_le hA hr (offspringSize_nonneg c))
                  ENNReal.toReal_nonneg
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

/-- Per-generation $L^1$ upper bound on the scaled tail expectation at cutoff `A * r ^ n`. -/
theorem tail_drift_expectation_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp1 : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (A : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) /
      univ.inf' univ_nonempty v
    (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1) ≤
      (C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
        (p s c).toReal * offspringSize c *
          (if A * r ^ n < offspringSize c then (1 : ℝ) else 0) := by
  have : Countable (T → ℕ) := inferInstance
  intro C₀
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hp1 z₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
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
      refine (hp1.integrable_offspringSize s).mono' Measurable.of_discrete.aestronglyMeasurable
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
          integral_mono (integrable_tailFn hp1 A r n s t) hg_int hpw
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
      (integral_nonneg (tailFn_nonneg A r n t))
      (mul_nonneg hC₀_nn (pow_nonneg htr.pos.le n))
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

/-! #### Key Estimate 2: Atomic $L^1$ Tail & Tail-Drift Bounds via `llogLDefect` -/

omit [DecidableEq T] in
theorem integrable_tail_gwStepSum {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    Integrable (fun ω => gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1))
      (gwMeasure p) :=
  (integrable_gwStepSum_nonneg hp1 (fun _ => tailFn_nonneg A r n t)
    (fun s => integrable_tailFn hp1 A r n s t) z₀ n).div_const _

omit [DecidableEq T] in
theorem integrable_tail_drift {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    Integrable
      (fun ω => (∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
      (gwMeasure p) :=
  (integrable_finsetSum _ fun s _ =>
    ((canonical_multitypeGW hp1 z₀).integrable n s).mul_const _).div_const _

omit [DecidableEq T] in
private theorem integral_tail_gwStepSum_eq {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂(gwMeasure p) =
      (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1) := by
  rw [integral_div, integral_gwStepSum_nonneg hp1 (fun _ => tailFn_nonneg A r n t)
    (fun s => integrable_tailFn hp1 A r n s t) z₀ n]

omit [DecidableEq T] in
private theorem integral_tail_drift_eq {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (n : ℕ) :
    ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
        ∂(gwMeasure p) =
      (∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1) := by
  rw [integral_div, integral_finsetSum _ fun s _ =>
    ((canonical_multitypeGW hp1 z₀).integrable n s).mul_const _]
  congr 1
  exact sum_congr rfl fun s _ => integral_mul_const _ _

private theorem ennreal_tsum_tail_drift_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) / univ.inf' univ_nonempty v
    (∑' n : ℕ, ENNReal.ofReal ((∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂(gwMeasure p)) *
        ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))) ≤
      ENNReal.ofReal ((C₀ / r) * llogLDefect p r A) := by
  have : Countable (T → ℕ) := inferInstance
  intro C₀
  set P := gwMeasure p
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  calc ∑' n : ℕ, ENNReal.ofReal ((∑ s, (∫ ω, (gwZ z₀ n ω s : ℝ) ∂P) *
          ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
      ≤ ∑' n : ℕ, ENNReal.ofReal ((C₀ / r) * ∑ s : T, ∑' c : T → ℕ,
          (p s c).toReal * offspringSize c *
            (if A * r ^ n < offspringSize c then (1 : ℝ) else 0)) :=
        tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (tail_drift_expectation_le hL.1 htr A z₀ t n)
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
          have hgen := summable_tailGen_indicator (x := offspringSize c) hA hr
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

theorem summable_integral_tail_gwStepSum [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    Summable (fun n : ℕ =>
      ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂(gwMeasure p)) := by
  simp_rw [integral_tail_gwStepSum_eq hL.1 A r z₀ t]
  exact summable_of_ennreal_tsum_le
    (fun n => div_nonneg (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (tailFn_nonneg A r n t))) (pow_nonneg htr.pos.le _))
    (ennreal_tsum_tail_drift_le hL htr hr hA z₀ t)

theorem tsum_integral_tail_gwStepSum_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) / univ.inf' univ_nonempty v
    (∑' n : ℕ,
      ∫ ω, (gwStepSum (fun _ c => tailFn A r n t c) z₀ n ω / r ^ (n + 1)) ∂(gwMeasure p)) ≤
      (C₀ / r) * llogLDefect p r A := by
  intro C₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  simp_rw [integral_tail_gwStepSum_eq hL.1 A r z₀ t]
  exact tsum_le_of_ennreal_tsum_le
    (fun n => div_nonneg (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (tailFn_nonneg A r n t))) (pow_nonneg htr.pos.le _))
    (mul_nonneg (div_nonneg hC₀_nn htr.pos.le) (llogLDefect_nonneg p r A))
    (ennreal_tsum_tail_drift_le hL htr hr hA z₀ t)

theorem summable_integral_tail_drift [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    Summable (fun n : ℕ =>
      ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
        ∂(gwMeasure p)) := by
  simp_rw [integral_tail_drift_eq hL.1 A r z₀ t]
  exact summable_of_ennreal_tsum_le
    (fun n => div_nonneg (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (tailFn_nonneg A r n t))) (pow_nonneg htr.pos.le _))
    (ennreal_tsum_tail_drift_le hL htr hr hA z₀ t)

theorem tsum_integral_tail_drift_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) (t : T) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) / univ.inf' univ_nonempty v
    (∑' n : ℕ,
      ∫ ω, ((∑ s, (gwZ z₀ n ω s : ℝ) * ∫ c', tailFn A r n t c' ∂(p s).toMeasure) / r ^ (n + 1))
        ∂(gwMeasure p)) ≤
      (C₀ / r) * llogLDefect p r A := by
  intro C₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  simp_rw [integral_tail_drift_eq hL.1 A r z₀ t]
  exact tsum_le_of_ennreal_tsum_le
    (fun n => div_nonneg (sum_nonneg fun s _ => mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (integral_nonneg (tailFn_nonneg A r n t))) (pow_nonneg htr.pos.le _))
    (mul_nonneg (div_nonneg hC₀_nn htr.pos.le) (llogLDefect_nonneg p r A))
    (ennreal_tsum_tail_drift_le hL htr hr hA z₀ t)

/-! #### Headline $L \log L$ Theorems: $L^1$ Convergence, Mean Conservation, & Kesten–Stigum -/

/-- Centered truncated Perron martingale increment at generation `k` and cutoff `A * r ^ k`. -/
noncomputable def truncPerronInc (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ)
    (k : ℕ) (ω : GWSpc T) : ℝ :=
  ∑ t, v t * (gwStepSum (fun s c => truncFn A r k t c -
    ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1))

/-- Tail minus conditional tail-drift error of the Perron martingale increment at generation `k`. -/
noncomputable def tailPerronErr (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ)
    (k : ℕ) (ω : GWSpc T) : ℝ :=
  ∑ t, v t * (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) -
    (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1))

/-- Nonnegative $L^1$ majorant of `tailPerronErr` at generation `k`. -/
noncomputable def tailPerronAbsErr (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ)
    (k : ℕ) (ω : GWSpc T) : ℝ :=
  ∑ t, v t * (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) +
    (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1))

omit [DecidableEq T] in
/-- Exact decomposition of a Perron martingale increment into `truncPerronInc + tailPerronErr`. -/
theorem perronMartingale_succ_sub_eq_trunc_add_tail {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w)
    (z₀ : T → ℕ) (A : ℝ) (k : ℕ) (ω : GWSpc T) :
    perronMartingale (gwZ z₀) r v (k + 1) ω - perronMartingale (gwZ z₀) r v k ω =
      truncPerronInc p z₀ A r v k ω + tailPerronErr p z₀ A r v k ω := by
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
  have hstep_W : perronMartingale (gwZ z₀) r v (k + 1) ω - perronMartingale (gwZ z₀) r v k ω =
      ∑ t, v t * ksDelta (gwZ z₀) (offspringMean p) r k ω t := by
    have hcomm : ∑ t, v t * ksDelta (gwZ z₀) (offspringMean p) r k ω t =
        ∑ t, ksDelta (gwZ z₀) (offspringMean p) r k ω t * v t :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    simp only [ksDelta, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib,
      hrv, perronMartingale]
    rw [sub_div, pow_succ', mul_div_mul_left _ _ htr.pos.ne']
  rw [hstep_W]
  simp only [truncPerronInc, tailPerronErr, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [ksDelta_gwZ_decomp hp1 z₀ A r k ω t]
  ring

omit [DecidableEq T] in
private theorem integrable_truncCoord_div {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (k : ℕ) :
    Integrable
      (fun ω => gwStepSum (fun s c => truncFn A r k t c -
        ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) (gwMeasure p) :=
  (integrable_gwStepSum_centered hp1
    (fun s => integrable_truncFn p A r k s t)
    (fun s => integrable_sq_truncFn p A r k s t) z₀ k).div_const _

omit [DecidableEq T] in
private theorem integrable_sq_truncCoord_div {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (k : ℕ) :
    Integrable
      (fun ω => (gwStepSum (fun s c => truncFn A r k t c -
        ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) ^ 2) (gwMeasure p) := by
  have heq : (fun ω => (gwStepSum (fun s c => truncFn A r k t c -
      ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) ^ 2) =
      fun ω => ((r ^ (k + 1)) ^ 2)⁻¹ *
        (gwStepSum (fun s c => truncFn A r k t c -
          ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω) ^ 2 := by
    ext ω; rw [div_pow, div_eq_inv_mul]
  rw [heq]
  exact (integrable_sq_gwStepSum_centered hp1
    (fun s => integrable_truncFn p A r k s t)
    (fun s => integrable_sq_truncFn p A r k s t) z₀ k).const_mul _

omit [DecidableEq T] in
private theorem condExp_truncCoord_div_eq_zero {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (A r : ℝ) (z₀ : T → ℕ) (t : T) (k : ℕ) :
    (gwMeasure p)[fun ω => gwStepSum (fun s c => truncFn A r k t c -
        ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1) |
      gwFiltration T k] =ᵐ[gwMeasure p] 0 := by
  have hm : (fun ω => gwStepSum (fun s c => truncFn A r k t c -
        ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) =
      (r ^ (k + 1))⁻¹ • gwStepSum (fun s c => truncFn A r k t c -
        ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k := by
    ext ω; simp [div_eq_inv_mul]
  rw [hm]
  have hce := condExp_gwStepSum_centered_eq_zero (fun s => integrable_truncFn p A r k s t) z₀ k
    (integrable_gwStepSum_centered hp1
      (fun s => integrable_truncFn p A r k s t)
      (fun s => integrable_sq_truncFn p A r k s t) z₀ k)
  refine (condExp_smul _ _ _).trans (hce.mono fun ω hω => ?_)
  rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]

omit [DecidableEq T] in
/-- Strong measurability of `truncPerronInc` at filtration level `k + 1`. -/
theorem stronglyMeasurable_truncPerronInc (p : T → PMF (T → ℕ)) (z₀ : T → ℕ) (A r : ℝ)
    (v : T → ℝ) (k : ℕ) :
    StronglyMeasurable[gwFiltration T (k + 1)] (truncPerronInc p z₀ A r v k) := by
  refine (Finset.measurable_sum univ fun t _ => ?_).stronglyMeasurable
  exact measurable_comp_at (g := fun x : ℝ => v t * (x / r ^ (k + 1)))
    (f := gwStepSum _ z₀ k)
    ((continuous_const.mul (continuous_id.div_const _)).measurable)
    (measurable_gwStepSum_filt _ z₀ k)

omit [DecidableEq T] in
/-- $L^1$ integrability of `truncPerronInc`. -/
theorem integrable_truncPerronInc {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ) (k : ℕ) :
    Integrable (truncPerronInc p z₀ A r v k) (gwMeasure p) :=
  integrable_finsetSum univ fun t _ =>
    (integrable_truncCoord_div hp1 A r z₀ t k).const_mul (v t)

omit [DecidableEq T] in
/-- Square-integrability of `truncPerronInc`. -/
theorem integrable_sq_truncPerronInc {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ) (k : ℕ) :
    Integrable (fun ω => (truncPerronInc p z₀ A r v k ω) ^ 2) (gwMeasure p) :=
  integrable_finset_sum_sq univ
    (fun t _ => ((measurable_gwStepSum _ z₀ k).div_const _ |>.const_mul (v t)).aestronglyMeasurable)
    (fun t _ => by
      have : (fun ω => (v t * (gwStepSum (fun s c => truncFn A r k t c -
          ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1))) ^ 2) =
          fun ω => (v t) ^ 2 * (gwStepSum (fun s c => truncFn A r k t c -
            ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) ^ 2 := by
        ext ω; ring
      rw [this]
      exact (integrable_sq_truncCoord_div hp1 A r z₀ t k).const_mul _)

omit [DecidableEq T] in
/-- Martingale-difference property `E[truncPerronInc k | ℱ_k] = 0`. -/
theorem condExp_truncPerronInc_eq_zero {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ) (k : ℕ) :
    (gwMeasure p)[truncPerronInc p z₀ A r v k | gwFiltration T k] =ᵐ[gwMeasure p] 0 := by
  let d_t : T → GWSpc T → ℝ := fun t ω =>
    gwStepSum (fun s c => truncFn A r k t c - ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω /
      r ^ (k + 1)
  have hfn : truncPerronInc p z₀ A r v k = ∑ t ∈ univ, fun ω => v t * d_t t ω := by
    ext ω; simp [truncPerronInc, d_t]
  have h1 := condExp_finsetSum (s := univ) (f := fun t ω => v t * d_t t ω)
    (fun t _ => (integrable_truncCoord_div hp1 A r z₀ t k).const_mul (v t)) (gwFiltration T k)
  rw [← hfn] at h1
  have h2 : ∀ t, (gwMeasure p)[fun ω => v t * d_t t ω | gwFiltration T k] =ᵐ[gwMeasure p] 0 :=
    fun t => by
      have hm : (fun ω => v t * d_t t ω) = v t • d_t t := rfl
      rw [hm]
      exact (condExp_smul (v t) _ _).trans
        ((condExp_truncCoord_div_eq_zero hp1 A r z₀ t k).mono fun _ h => by
          rw [Pi.smul_apply, h, Pi.zero_apply, smul_zero])
  filter_upwards [h1, eventually_all.2 h2] with ω hω1 hω2
  rw [hω1]
  simp [hω2]

/-- $L^2$ summability of `truncPerronInc` across all generations under first moments alone. -/
theorem summable_integral_sq_truncPerronInc [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp1 : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 0 < A) (z₀ : T → ℕ) :
    Summable (fun k : ℕ => ∫ ω, (truncPerronInc p z₀ A r v k ω) ^ 2 ∂(gwMeasure p)) := by
  set P := gwMeasure p
  let d_t : T → ℕ → GWSpc T → ℝ := fun t k ω =>
    gwStepSum (fun s c => truncFn A r k t c - ∫ c', truncFn A r k t c' ∂(p s).toMeasure) z₀ k ω /
      r ^ (k + 1)
  have hdom : Summable fun k : ℕ => (∑ t, (v t) ^ 2) * ∑ t, ∫ ω, (d_t t k ω) ^ 2 ∂P :=
    (summable_sum fun t _ => summable_truncCentered_div_sq hp1 htr hr hA z₀ t).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hdom
  have hcs : ∀ ω, (truncPerronInc p z₀ A r v k ω) ^ 2 ≤
      (∑ t, (v t) ^ 2) * ∑ t, (d_t t k ω) ^ 2 := fun ω =>
    sum_mul_sq_le_sq_mul_sq univ v (fun t => d_t t k ω)
  have hint_rhs : Integrable (fun ω => (∑ t, (v t) ^ 2) * ∑ t, (d_t t k ω) ^ 2) P :=
    (integrable_finsetSum univ fun t _ => integrable_sq_truncCoord_div hp1 A r z₀ t k).const_mul _
  have hm := integral_mono (integrable_sq_truncPerronInc hp1 z₀ A r v k) hint_rhs hcs
  rwa [integral_const_mul,
    integral_finsetSum univ fun t _ => integrable_sq_truncCoord_div hp1 A r z₀ t k] at hm

omit [DecidableEq T] in
/-- Nonnegativity of `tailPerronAbsErr`. -/
theorem tailPerronAbsErr_nonneg (p : T → PMF (T → ℕ)) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (z₀ : T → ℕ) (A : ℝ) (k : ℕ) (ω : GWSpc T) :
    0 ≤ tailPerronAbsErr p z₀ A r v k ω :=
  sum_nonneg fun t _ => mul_nonneg (htr.right_pos t).le
    (add_nonneg
      (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => tailFn_nonneg A r k t _)
        (pow_nonneg htr.pos.le _))
      (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg (tailFn_nonneg A r k t)))
        (pow_nonneg htr.pos.le _)))

omit [DecidableEq T] in
/-- Pointwise domination `|tailPerronErr| ≤ tailPerronAbsErr`. -/
theorem abs_tailPerronErr_le (p : T → PMF (T → ℕ)) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (z₀ : T → ℕ) (A : ℝ) (k : ℕ) (ω : GWSpc T) :
    |tailPerronErr p z₀ A r v k ω| ≤ tailPerronAbsErr p z₀ A r v k ω := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_of_pos (htr.right_pos t)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (htr.right_pos t).le
  · exact le_of_eq (abs_of_nonneg (div_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => tailFn_nonneg A r k t _)
      (pow_nonneg htr.pos.le _)))
  · exact le_of_eq (abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (tailFn_nonneg A r k t)))
      (pow_nonneg htr.pos.le _)))

omit [DecidableEq T] in
/-- $L^1$ integrability of `tailPerronAbsErr`. -/
theorem integrable_tailPerronAbsErr {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ) (k : ℕ) :
    Integrable (tailPerronAbsErr p z₀ A r v k) (gwMeasure p) :=
  integrable_finsetSum univ fun t _ =>
    ((integrable_tail_gwStepSum hp1 A r z₀ t k).add
      (integrable_tail_drift hp1 A r z₀ t k)).const_mul (v t)

omit [DecidableEq T] in
private theorem integral_tailPerronAbsErr_eq {p : T → PMF (T → ℕ)} (hp1 : HasFirstMoment p)
    (z₀ : T → ℕ) (A r : ℝ) (v : T → ℝ) (k : ℕ) :
    ∫ ω, tailPerronAbsErr p z₀ A r v k ω ∂(gwMeasure p) =
      ∑ t, v t * (∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1))
          ∂(gwMeasure p) +
        ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
          ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂(gwMeasure p)) := by
  have hterm_int : ∀ t, Integrable (fun ω => v t *
      (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1) +
        (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)))
      (gwMeasure p) := fun t =>
    ((integrable_tail_gwStepSum hp1 A r z₀ t k).add
      (integrable_tail_drift hp1 A r z₀ t k)).const_mul (v t)
  dsimp only [tailPerronAbsErr]
  rw [integral_finsetSum univ fun t _ => hterm_int t]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_const_mul,
    integral_add (integrable_tail_gwStepSum hp1 A r z₀ t k)
      (integrable_tail_drift hp1 A r z₀ t k)]

/-- Summability of the expected `tailPerronAbsErr` series under `HasLLogLMoment p`. -/
theorem summable_integral_tailPerronAbsErr [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) :
    Summable (fun k => ∫ ω, tailPerronAbsErr p z₀ A r v k ω ∂(gwMeasure p)) := by
  simp_rw [integral_tailPerronAbsErr_eq hL.1 z₀ A r v]
  exact summable_sum fun t _ =>
    ((summable_integral_tail_gwStepSum hL htr hr hA z₀ t).add
      (summable_integral_tail_drift hL htr hr hA z₀ t)).mul_left (v t)

/-- Total expectation upper bound for `tailPerronAbsErr` in terms of `llogLDefect`. -/
theorem tsum_integral_tailPerronAbsErr_le [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) /
      univ.inf' univ_nonempty v
    (∑' k, ∫ ω, tailPerronAbsErr p z₀ A r v k ω ∂(gwMeasure p)) ≤
      (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
  intro C₀
  simp_rw [integral_tailPerronAbsErr_eq hL.1 z₀ A r v]
  set P := gwMeasure p
  rw [Summable.tsum_finsetSum fun t _ =>
    ((summable_integral_tail_gwStepSum hL htr hr hA z₀ t).add
      (summable_integral_tail_drift hL htr hr hA z₀ t)).mul_left (v t)]
  calc ∑ t, ∑' k, v t * (∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1)) ∂P +
          ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
            ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂P)
      = ∑ t, v t * ((∑' k, ∫ ω, (gwStepSum (fun _ c => tailFn A r k t c) z₀ k ω / r ^ (k + 1)) ∂P) +
          ∑' k, ∫ ω, ((∑ s, (gwZ z₀ k ω s : ℝ) *
            ∫ c', tailFn A r k t c' ∂(p s).toMeasure) / r ^ (k + 1)) ∂P) := by
        refine sum_congr rfl fun t _ => ?_
        rw [tsum_mul_left,
          (summable_integral_tail_gwStepSum hL htr hr hA z₀ t).tsum_add
            (summable_integral_tail_drift hL htr hr hA z₀ t)]
    _ ≤ ∑ t, v t * ((C₀ / r) * llogLDefect p r A + (C₀ / r) * llogLDefect p r A) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (add_le_add (tsum_integral_tail_gwStepSum_le hL htr hr hA z₀ t)
            (tsum_integral_tail_drift_le hL htr hr hA z₀ t)) (htr.right_pos t).le
    _ = (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
        rw [← sum_mul]; ring

/-- Uniform Fatou $L^1$ bound on `∫ |W_n - W_∞|` at any truncation cutoff `A ≥ 1`. -/
theorem integral_abs_perronMartingale_sub_limit_le_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {A : ℝ} (hA : 1 ≤ A) (z₀ : T → ℕ) :
    let C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂(gwMeasure p)) ⬝ᵥ v) /
      univ.inf' univ_nonempty v
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Summable b ∧
      ∀ n : ℕ, ∫ ω, |perronMartingale (gwZ z₀) r v n ω -
        perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω| ∂(gwMeasure p) ≤
        Real.sqrt (∑' j : ℕ, b (j + n)) +
          (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A := by
  intro C₀
  set P := gwMeasure p
  set W := perronMartingale (gwZ z₀) r v
  set Wlim := perronLimit (gwZ z₀) (gwFiltration T) P r v
  have hgw := canonical_multitypeGW hL.1 z₀
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
  set d := truncPerronInc p z₀ A r v
  set e := tailPerronErr p z₀ A r v
  set e_abs := tailPerronAbsErr p z₀ A r v
  have hd_sm := stronglyMeasurable_truncPerronInc p z₀ A r v
  have hd_int := integrable_truncPerronInc hL.1 z₀ A r v
  have hd_sq := integrable_sq_truncPerronInc hL.1 z₀ A r v
  have hd_ce := condExp_truncPerronInc_eq_zero hL.1 z₀ A r v
  have hb_sum := summable_integral_sq_truncPerronInc hL.1 htr hr (zero_lt_one.trans_le hA) z₀
  have he_abs_int := integrable_tailPerronAbsErr hL.1 z₀ A r v
  have he_abs_nn := tailPerronAbsErr_nonneg p htr z₀ A
  have he_le_abs := abs_tailPerronErr_le p htr z₀ A
  have he_sum := summable_integral_tailPerronAbsErr hL htr hr hA z₀
  have he_tsum_le := tsum_integral_tailPerronAbsErr_le hL htr hr hA z₀
  let b : ℕ → ℝ := fun k => ∫ ω, (d k ω) ^ 2 ∂P
  have hb_nn : ∀ k, 0 ≤ b k := fun _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨b, hb_nn, hb_sum, fun n => ?_⟩
  have hb_shift : Summable (fun j => b (j + n)) := (summable_nat_add_iff n).2 hb_sum
  set B_n := Real.sqrt (∑' j : ℕ, b (j + n)) + (2 * (∑ t, v t) * (C₀ / r)) * llogLDefect p r A
  have hBn_nn : 0 ≤ B_n :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (sum_nonneg fun t _ => (htr.right_pos t).le))
        (div_nonneg hC₀_nn htr.pos.le)) (llogLDefect_nonneg p r A))
  have hm_le : ∀ m : ℕ, ∫ ω, |W (m + n) ω - W n ω| ∂P ≤ B_n := fun m => by
    have htel : ∀ ω, W (m + n) ω - W n ω =
        (∑ k ∈ Finset.Ico n (m + n), d k ω) + ∑ k ∈ Finset.Ico n (m + n), e k ω := fun ω => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hmn : n ≤ m + n := Nat.le_add_left n m
        have htop : m + 1 + n = m + n + 1 := by omega
        rw [htop, show W (m + n + 1) ω - W n ω =
          (W (m + n) ω - W n ω) + (W (m + n + 1) ω - W (m + n) ω) by ring,
          ih, perronMartingale_succ_sub_eq_trunc_add_tail hL.1 htr z₀ A (m + n) ω,
          Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn]
        ring
    have hp_le : ∀ ω, |W (m + n) ω - W n ω| ≤
        |∑ k ∈ Finset.Ico n (m + n), d k ω| + ∑ k ∈ Finset.Ico n (m + n), e_abs k ω := fun ω => by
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
      (he_sum.sum_le_tsum _ fun k _ => integral_nonneg (he_abs_nn k)).trans he_tsum_le
    exact hint_m.trans (add_le_add hd_l1_le he_sum_le)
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
  set C₀ := ((fun s => ∫ ω, (gwZ z₀ 0 ω s : ℝ) ∂P) ⬝ᵥ v) / univ.inf' univ_nonempty v
  have hvmin : 0 < univ.inf' univ_nonempty v := (lt_inf'_iff _).2 fun u _ => htr.right_pos u
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (sum_nonneg fun s _ =>
      mul_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (htr.right_pos s).le) hvmin.le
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
  obtain ⟨b, _hb_nn, _hb_sum, hb_le⟩ :=
    integral_abs_perronMartingale_sub_limit_le_llogL hL htr hr
      (A := (K : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) K]) z₀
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
      ext ω; simp [W, perronMartingale]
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

/-- Almost-sure vanishing of the scaled step noise `ksDelta (gwZ z₀)` under `HasLLogLMoment`
(`1 < r`), via level-dependent truncation at cutoff `A = 1`. -/
theorem ae_tendsto_ksDelta_gwZ_zero [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z₀ : T → ℕ) (u : T) :
    ∀ᵐ ω ∂(gwMeasure p),
      Tendsto (fun k => |ksDelta (gwZ z₀) (offspringMean p) r k ω u|) atTop (𝓝 0) := by
  set P := gwMeasure p
  have hgw := canonical_multitypeGW hL.1 z₀
  let f1 : ℕ → GWSpc T → ℝ := fun k ω =>
    (gwStepSum (fun s c => truncFn 1 r k u c -
      ∫ c', truncFn 1 r k u c' ∂(p s).toMeasure) z₀ k ω / r ^ (k + 1)) ^ 2
  have hf1_meas : ∀ k, Measurable (f1 k) := fun k =>
    ((measurable_gwStepSum _ z₀ k).div_const _).pow_const 2
  have hf1_int : ∀ k, Integrable (f1 k) P := fun k =>
    integrable_sq_truncCoord_div hL.1 1 r z₀ u k
  have hae1 := ae_tendsto_zero_of_summable_integral_nonneg hf1_meas
    (fun _ _ => sq_nonneg _) hf1_int
    (summable_truncCentered_div_sq hL.1 htr hr zero_lt_one z₀ u)
  let f2 : ℕ → GWSpc T → ℝ := fun k ω =>
    gwStepSum (fun _ c => tailFn 1 r k u c) z₀ k ω / r ^ (k + 1)
  let f3 : ℕ → GWSpc T → ℝ := fun k ω =>
    (∑ s, (gwZ z₀ k ω s : ℝ) * ∫ c', tailFn 1 r k u c' ∂(p s).toMeasure) / r ^ (k + 1)
  have hf2_meas : ∀ k, Measurable (f2 k) := fun k => (measurable_gwStepSum _ z₀ k).div_const _
  have hf3_meas : ∀ k, Measurable (f3 k) := fun k =>
    (Finset.measurable_sum univ fun s _ => (hgw.measurable_Z_real k s).mul_const _).div_const _
  have hf2_nn : ∀ k ω, 0 ≤ f2 k ω := fun k ω =>
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => tailFn_nonneg 1 r k u _)
      (pow_nonneg htr.pos.le _)
  have hf3_nn : ∀ k ω, 0 ≤ f3 k ω := fun k ω =>
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg (tailFn_nonneg 1 r k u)))
      (pow_nonneg htr.pos.le _)
  have hae2 := ae_tendsto_zero_of_summable_integral_nonneg hf2_meas hf2_nn
    (integrable_tail_gwStepSum hL.1 1 r z₀ u)
    (summable_integral_tail_gwStepSum hL htr hr le_rfl z₀ u)
  have hae3 := ae_tendsto_zero_of_summable_integral_nonneg hf3_meas hf3_nn
    (integrable_tail_drift hL.1 1 r z₀ u)
    (summable_integral_tail_drift hL htr hr le_rfl z₀ u)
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
  obtain ⟨CB, θ, hθ0, hθr, hBpow⟩ := hM.exists_sub_vecMulVec_pow_le htr
  set ρ := θ / r
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 htr.pos.le
  have hρ1 : ρ < 1 := (div_lt_one htr.pos).2 hθr
  set K_proj := 1 + (∑ s, w s) * univ.sup' univ_nonempty v
  let V₀ : GWSpc T → ℝ := fun ω => ∑ s, |ksRemainder (gwZ z₀) r v w 0 ω s|
  let U : ℕ → GWSpc T → ℝ := fun k ω => ∑ s, |ksProjDelta (gwZ z₀) M r v w k ω s|
  filter_upwards [hgw.ae_tendsto_perronMartingale htr,
    ae_all_iff.2 (ae_tendsto_ksDelta_gwZ_zero hL htr hr z₀)] with ω hWω hΔω t
  have hU0 : Tendsto (fun k => U k ω) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun k => K_proj * ∑ u, |ksDelta (gwZ z₀) M r k ω u|) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum univ fun u _ => hΔω u).const_mul K_proj
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun k => ksProjDelta_abs_sum_le (gwZ z₀) htr k ω) hsum0
  have hR0 : Tendsto (fun n => ksRemainder (gwZ z₀) r v w n ω t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => CB * ρ ^ n * V₀ ω) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (V₀ ω)).const_mul CB
    have h2 : Tendsto (fun n => CB * ∑ k ∈ range n, ρ ^ (n - 1 - k) * U k ω) atTop (𝓝 0) := by
      simpa using (tendsto_geom_conv_zero hρ0 hρ1
        (fun k => sum_nonneg fun _ _ => abs_nonneg _) hU0).const_mul CB
    have habs0 : Tendsto (fun n => |ksRemainder (gwZ z₀) r v w n ω t|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _)
        (fun n => ksRemainder_abs_le (gwZ z₀) htr hBpow n ω t) (by simpa using h1.add h2)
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
        ext ω; simp [perronMartingale, Fin.sum_univ_two]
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
      ext ω; simp [perronMartingale, Fin.sum_univ_two]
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

@[simp] theorem heavyVec_apply (m : ℕ) (t : Fin 2) : heavyVec m t = heavyCount m := by
  fin_cases t <;> rfl

/-- Unnormalized heavy-tail weight `1 / (heavyCount m * (m + 1)^3)`. -/
noncomputable def heavyWeight (m : ℕ) : ℝ :=
  1 / ((heavyCount m : ℝ) * ((m : ℝ) + 1) ^ 3)

theorem heavyWeight_nonneg (m : ℕ) : 0 ≤ heavyWeight m := by
  unfold heavyWeight
  positivity

@[simp] theorem heavyWeight_zero : heavyWeight 0 = 1 / 2 := by
  unfold heavyWeight heavyCount
  norm_num

@[simp] theorem heavyWeight_mul_heavyCount (m : ℕ) :
    heavyWeight m * (heavyCount m : ℝ) = 1 / ((m : ℝ) + 1) ^ 3 := by
  have hc_pos : (heavyCount m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by linarith [two_le_heavyCount m])).ne'
  have hm_pos : ((m : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  unfold heavyWeight
  field_simp [hc_pos, hm_pos]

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
  have h0 : 0 < heavyWeight 0 := by rw [heavyWeight_zero]; norm_num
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
  rw [heavyVec_apply, Nat.cast_add_one, div_mul_eq_mul_div, heavyWeight_mul_heavyCount,
    div_eq_inv_mul]
  ring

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
    simp [offspringSize, two_mul]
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
      simp [heavyCount]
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

theorem offspringMean_heavyLaw :
    let μ := ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure
    offspringMean heavyLaw = !![μ, μ; μ, μ] := by
  intro μ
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

theorem isPrimitive_heavyLaw : (offspringMean heavyLaw).IsPrimitive := by
  have hμ_pos : 0 < ∫ c, (c 0 : ℝ) ∂(heavyLaw 0).toMeasure := by
    have := one_lt_heavyPerronRoot
    unfold heavyPerronRoot at this
    linarith
  rw [offspringMean_heavyLaw]
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [hμ_pos.le],
    1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp [hμ_pos]⟩

theorem isPerronTriple_heavyLaw :
    (offspringMean heavyLaw).IsPerronTriple heavyPerronRoot ![1, 1] ![1 / 2, 1 / 2] := by
  rw [offspringMean_heavyLaw]
  refine ⟨one_lt_heavyPerronRoot.trans' zero_lt_one,
    fun i => by fin_cases i <;> norm_num,
    fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, heavyPerronRoot] <;> ring
  · ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, heavyPerronRoot] <;> ring
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- Compatibility pair for downstream `SOA.Selection.TimelessDAG` callers. -/
theorem isPrimitive_and_perron_heavyLaw :
    (offspringMean heavyLaw).IsPrimitive ∧
      (offspringMean heavyLaw).IsPerronTriple heavyPerronRoot ![1, 1] ![1 / 2, 1 / 2] :=
  ⟨isPrimitive_heavyLaw, isPerronTriple_heavyLaw⟩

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
  have hprim := isPrimitive_heavyLaw
  have htr := isPerronTriple_heavyLaw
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
