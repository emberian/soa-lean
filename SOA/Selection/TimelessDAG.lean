import SOA.Selection.GaltonWatson
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# Timeless causal trees, the youngness paradox, and non-commuting `(n, ε)` metastability

In Smolin's cosmological natural selection (CNS) and eternal-inflation measure proposals, there is
no external meta-clock: the ensemble of universes forms a causal branching tree indexed by
generation `n`, while observers within each universe also carry an internal proper age `a`.
Two distinct measure-theoretic and dynamical tensions arise when self-locating across the tree:

1. **Timeless self-location & the discounted / supercritical dichotomy.**
   Weighting generation `n < K` by `γ ^ n` gives the cumulative timeless type law
   `timelessLaw M m₀ K γ t = (∑ n < K, γ ^ n * (m₀ ᵥ* M ^ n) t) / (∑ s, ∑ n < K, γ ^ n * (m₀ ᵥ* M ^ n) s)`:
   * **Discounted regime (`0 ≤ γ`, `γ * r < 1`)**: the Neumann series `∑' n, (γ • M) ^ n` converges
     entrywise to the resolvent `(1 - γ • M)⁻¹` (`inv_one_sub_smul_eq_resolvent`), `timelessLaw`
     converges to `resolventLaw M m₀ γ` (`tendsto_timelessLaw_discounted`), and this limit is
     **injective** on the simplex of initial distributions `m₀` (`resolventLaw_injective`): the
     ensemble permanently remembers the root state.
   * **Supercritical cutoff regime (`1 < γ * r`, including undiscounted `γ = 1, r > 1`)**: the
     boundary generations near `K` dominate (`tendsto_geom_weighted_avg`), and `timelessLaw`
     converges to the left Perron equilibrium `w / ∑ w` independently of `m₀`
     (`tendsto_timelessLaw_supercritical`, `tendsto_timelessLaw_undiscounted`), formalising
     Smolin's (1992, §2) cumulative distribution `A(p)`.

2. **The eternal-inflation youngness paradox (`tendsto_youngness_age_ratio`,
   `tendsto_cutoffAgeLaw`).**
   When a horizon cutoff `K` retains observer-moments at total depth `n + a < K` (universes born
   at step `n < K - a` have reached internal age `a`), supercritical branching (`r > 1`) penalises
   every unit of internal age `a` by the exact exponential factor `r ^ (-a)` relative to
   single-universe age proportions. Even when observers populate ages `0, …, A - 1` uniformly
   inside every universe, age-`a` observers are exponentially suppressed by `≤ r ^ (-a)` in the
   `K → ∞` cutoff ensemble (`youngness_uniform_age_le`).

3. **Non-commuting `(n → ∞, ε → 0⁺)` metastability in CNS (`metastable_limits_noncommuting`).**
   `SOA.Selection.CosmologicalSelectionLimit` proves that taking `n → ∞` first and `ε → 0⁺` second
   concentrates the type law on **global** fitness maxima (`lim_{ε → 0⁺} lim_{n → ∞} law(n, ε)`).
   Here we prove the complementary fixed-horizon small-mutation limit: for every fixed cosmic
   generation `n`, taking `ε → 0⁺` traps the population inside its initial zero-mutation basin
   (`tendsto_law_genR_basin_trapped`) and at its initial local peak `s_loc`
   (`tendsto_law_genR_eps_zero_single`), so
   `lim_{n → ∞} lim_{ε → 0⁺} law(n, ε)(s_loc) = 1 ≠ 0 = lim_{ε → 0⁺} lim_{n → ∞} law(n, ε)(s_loc)`.
   `Example.line_metastable_limits_ne` instantiates this unconditionally on the three-type
   fitness-valley landscape `![2, 1, 3]`, while `commuting_limits_at_global_max` shows sharpness:
   starting at the unique global maximum restores commutativity (`1 = 1`).

4. **Sample-path stochastic timeless equilibrium & sample-path youngness paradox.**
   Lifting deterministic mean vectors `m₀ ᵥ* M ^ n` to **random multitype Galton–Watson trees**
   `Z n ω` (under either `BoundedVarianceGW` or weak-moment `HasLLogLMoment`), almost surely on
   the survival event `{0 < W_∞ ω}`:
   * `ae_tendsto_samplePath_timelessLaw`, `ae_tendsto_samplePath_timelessLaw_llogL`: the random
     cumulative observer fraction across generations `n < K` converges to `w t / ∑ s, w s`
     whenever `1 < γ * r` (`W_∞ ω` cancels between numerator and denominator).
   * `ae_tendsto_samplePath_youngness_ratio`, `ae_tendsto_samplePath_youngness_ratio_llogL`,
     `ae_tendsto_samplePath_type_youngness_ratio_llogL`, `ae_tendsto_samplePath_cutoffAgeLaw`,
     `ae_tendsto_samplePath_cutoffAgeLaw_llogL`: the random sample-path observer age ratios and
     age laws across `n + a < K` converge almost surely to their `r ^ (-a)`-tilted limits.

## References

* L. Smolin, *Did the universe evolve?*, Classical and Quantum Gravity 9 (1992) 173–191, §2
  (cumulative ensemble distribution `A(p)` up to generation `N`).
* A. H. Guth, *Eternal inflation and its implications*, J. Phys. A 40 (2007) 6811–6826,
  arXiv:hep-th/0702178 (proper-time cutoff and the youngness paradox).
* A. Linde, V. Vanchurin, S. Winitzki, *Stationary measure in the multiverse*, Phys. Rev. D 79
  (2009) 083534 (exponential youngness bias from volume/branching growth).
-/

open Finset Filter Topology Matrix

namespace SOA.Selection

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### Cumulative timeless populations and laws -/

/-- Cumulative `γ`-discounted population vector up to generation cutoff `K`:
`∑ n ∈ range K, γ ^ n * (m₀ ᵥ* M ^ n) t`. -/
def timelessCumul (M : Matrix T T ℝ) (m₀ : T → ℝ) (K : ℕ) (γ : ℝ) (t : T) : ℝ :=
  ∑ n ∈ range K, γ ^ n * (m₀ ᵥ* M ^ n) t

/-- Normalised `γ`-discounted timeless type law across all generations `n < K`. -/
noncomputable def timelessLaw (M : Matrix T T ℝ) (m₀ : T → ℝ) (K : ℕ) (γ : ℝ) (t : T) : ℝ :=
  timelessCumul M m₀ K γ t / ∑ s, timelessCumul M m₀ K γ s

/-- For `M = meanMatrix N Q`, `timelessLaw` is literally the cumulative generation-weighted law of
`CosmologicalSelection.genR`. -/
theorem timelessLaw_meanMatrix_eq (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (K : ℕ) (γ : ℝ)
    (t : T) :
    timelessLaw (meanMatrix N Q) m₀ K γ t =
      (∑ n ∈ range K, γ ^ n * genR N Q m₀ n t) /
        ∑ s, ∑ n ∈ range K, γ ^ n * genR N Q m₀ n s := by
  simp only [timelessLaw, timelessCumul, ← genR_eq_vecMul]

/-! ### Regime I: Convergent discounted regime (`γ * r < 1`) and resolvent root memory -/

section Discounted

variable {M : Matrix T T ℝ} {r : ℝ} {v w m₀ : T → ℝ}

/-- Entrywise upper bound on `M ^ n` from a Perron right eigenvector `v > 0`:
`(M ^ n) i j ≤ (v i / v j) * r ^ n`. -/
theorem pow_apply_le_of_isPerronTriple (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    (n : ℕ) (i j : T) :
    (M ^ n) i j ≤ (v i / v j) * r ^ n := by
  have hvj : 0 < v j := h.right_pos j
  rw [div_mul_eq_mul_div, le_div_iff₀ hvj]
  have hpow := congrFun (pow_mulVec_eq_of_mulVec_eq h.mulVec_eq n) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hpow
  rw [mul_comm (v i), ← hpow]
  exact single_le_sum (fun k _ => mul_nonneg (pow_apply_nonneg hM0 n i k) (h.right_pos k).le)
    (mem_univ j)

/-- When `0 ≤ γ` and `γ * r < 1`, the Neumann series `∑' n, γ ^ n * (M ^ n) i j` is summable for
every pair `(i, j)`. -/
theorem summable_pow_entry_of_lt_one (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) (i j : T) :
    Summable fun n : ℕ => γ ^ n * (M ^ n) i j := by
  have hgeom : Summable fun n : ℕ => (v i / v j) * (γ * r) ^ n :=
    (summable_geometric_of_lt_one (mul_nonneg hγ0 h.pos.le) hγr).mul_left (v i / v j)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hγ0 n)
    (pow_apply_nonneg hM0 n i j)) (fun n => ?_) hgeom
  calc γ ^ n * (M ^ n) i j
      ≤ γ ^ n * ((v i / v j) * r ^ n) :=
        mul_le_mul_of_nonneg_left (pow_apply_le_of_isPerronTriple hM0 h n i j) (pow_nonneg hγ0 n)
    _ = (v i / v j) * (γ * r) ^ n := by rw [mul_pow]; ring

/-- The Neumann resolvent matrix `∑' n, (γ • M) ^ n`. -/
noncomputable def resolvent (M : Matrix T T ℝ) (γ : ℝ) : Matrix T T ℝ :=
  of fun i j => ∑' n : ℕ, γ ^ n * (M ^ n) i j

/-- Partial Neumann series `∑ n ∈ range K, (γ • M) ^ n`. -/
def partialResolvent (M : Matrix T T ℝ) (γ : ℝ) (K : ℕ) : Matrix T T ℝ :=
  ∑ n ∈ range K, (γ • M) ^ n

theorem partialResolvent_apply (M : Matrix T T ℝ) (γ : ℝ) (K : ℕ) (i j : T) :
    partialResolvent M γ K i j = ∑ n ∈ range K, γ ^ n * (M ^ n) i j := by
  simp [partialResolvent, Matrix.sum_apply, smul_pow]

theorem one_sub_mul_sum_pow (A : Matrix T T ℝ) (K : ℕ) :
    (1 - A) * (∑ n ∈ range K, A ^ n) = 1 - A ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

theorem sum_pow_mul_one_sub (A : Matrix T T ℝ) (K : ℕ) :
    (∑ n ∈ range K, A ^ n) * (1 - A) = 1 - A ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

theorem tendsto_partialResolvent (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) :
    Tendsto (partialResolvent M γ) atTop (𝓝 (resolvent M γ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [partialResolvent_apply, resolvent, of_apply]
  exact (summable_pow_entry_of_lt_one hM0 h hγ0 hγr i j).hasSum.tendsto_sum_nat

theorem tendsto_smul_pow_zero (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) :
    Tendsto (fun K : ℕ => (γ • M) ^ K) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have htop : Tendsto (fun K : ℕ => (v i / v j) * (γ * r) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hγ0 h.pos.le) hγr).const_mul
      (v i / v j)
  refine squeeze_zero (fun K => ?_) (fun K => ?_) htop
  · simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg hγ0 K) (pow_apply_nonneg hM0 K i j)
  · simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    calc γ ^ K * (M ^ K) i j
        ≤ γ ^ K * ((v i / v j) * r ^ K) :=
          mul_le_mul_of_nonneg_left (pow_apply_le_of_isPerronTriple hM0 h K i j) (pow_nonneg hγ0 K)
      _ = (v i / v j) * (γ * r) ^ K := by rw [mul_pow]; ring

/-- `(1 - γ • M) * resolvent M γ = 1` when `0 ≤ γ` and `γ * r < 1`. -/
theorem one_sub_smul_mul_resolvent (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) :
    (1 - γ • M) * resolvent M γ = 1 := by
  have h1 : Tendsto (fun K => (1 - γ • M) * partialResolvent M γ K) atTop
      (𝓝 ((1 - γ • M) * resolvent M γ)) :=
    ((continuous_const.mul continuous_id).tendsto _).comp (tendsto_partialResolvent hM0 h hγ0 hγr)
  have h2 : Tendsto (fun K => 1 - (γ • M) ^ K) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_smul_pow_zero hM0 h hγ0 hγr)
  rw [sub_zero] at h2
  exact tendsto_nhds_unique (h1.congr fun K => one_sub_mul_sum_pow (γ • M) K) h2

/-- `resolvent M γ * (1 - γ • M) = 1` when `0 ≤ γ` and `γ * r < 1`. -/
theorem resolvent_mul_one_sub_smul (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) :
    resolvent M γ * (1 - γ • M) = 1 := by
  have h1 : Tendsto (fun K => partialResolvent M γ K * (1 - γ • M)) atTop
      (𝓝 (resolvent M γ * (1 - γ • M))) :=
    ((continuous_id.mul continuous_const).tendsto _).comp (tendsto_partialResolvent hM0 h hγ0 hγr)
  have h2 : Tendsto (fun K => 1 - (γ • M) ^ K) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_smul_pow_zero hM0 h hγ0 hγr)
  rw [sub_zero] at h2
  exact tendsto_nhds_unique (h1.congr fun K => sum_pow_mul_one_sub (γ • M) K) h2

/-- **Resolvent inverse identity**: for `0 ≤ γ` and `γ * r < 1`, `(1 - γ • M)⁻¹ = resolvent M γ`.
-/
theorem inv_one_sub_smul_eq_resolvent (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) :
    (1 - γ • M)⁻¹ = resolvent M γ :=
  Matrix.inv_eq_right_inv (one_sub_smul_mul_resolvent hM0 h hγ0 hγr)

/-- The discounted equilibrium law `(m₀ ᵥ* (1 - γ • M)⁻¹) / ∑ (m₀ ᵥ* (1 - γ • M)⁻¹)`. -/
noncomputable def resolventLaw (M : Matrix T T ℝ) (m₀ : T → ℝ) (γ : ℝ) (t : T) : ℝ :=
  (m₀ ᵥ* (1 - γ • M)⁻¹) t / ∑ s, (m₀ ᵥ* (1 - γ • M)⁻¹) s

theorem timelessCumul_eq_vecMul_partialResolvent (M : Matrix T T ℝ) (m₀ : T → ℝ) (K : ℕ)
    (γ : ℝ) :
    timelessCumul M m₀ K γ = m₀ ᵥ* partialResolvent M γ K := by
  funext t
  simp only [timelessCumul, vecMul, dotProduct, partialResolvent_apply, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n _ => ?_
  exact sum_congr rfl fun s _ => by ring

theorem le_vecMul_resolvent (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) (hm0 : ∀ t, 0 ≤ m₀ t) (t : T) :
    m₀ t ≤ (m₀ ᵥ* resolvent M γ) t := by
  have hdiag : 1 ≤ resolvent M γ t t := by
    simp only [resolvent, of_apply]
    have hsum := summable_pow_entry_of_lt_one hM0 h hγ0 hγr t t
    have h0 : (fun n : ℕ => γ ^ n * (M ^ n) t t) 0 = 1 := by simp
    rw [← h0]
    exact Summable.le_tsum hsum 0 fun k _ =>
      mul_nonneg (pow_nonneg hγ0 k) (pow_apply_nonneg hM0 k t t)
  have hnn : ∀ i j, 0 ≤ resolvent M γ i j := fun i j =>
    tsum_nonneg fun k => mul_nonneg (pow_nonneg hγ0 k) (pow_apply_nonneg hM0 k i j)
  calc m₀ t = m₀ t * 1 := (mul_one _).symm
    _ ≤ m₀ t * resolvent M γ t t := mul_le_mul_of_nonneg_left hdiag (hm0 t)
    _ ≤ ∑ s, m₀ s * resolvent M γ s t :=
        single_le_sum (fun s _ => mul_nonneg (hm0 s) (hnn s t)) (mem_univ t)
    _ = (m₀ ᵥ* resolvent M γ) t := rfl

theorem sum_vecMul_resolvent_pos (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0) :
    0 < ∑ s, (m₀ ᵥ* resolvent M γ) s := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, m₀ t₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (funext hall)
  have ht₀_pos : 0 < m₀ t₀ := lt_of_le_of_ne (hm0 t₀) ht₀.symm
  have hm_pos : 0 < ∑ s, m₀ s := sum_pos' (fun s _ => hm0 s) ⟨t₀, mem_univ t₀, ht₀_pos⟩
  exact hm_pos.trans_le (sum_le_sum fun s _ => le_vecMul_resolvent hM0 h hγ0 hγr hm0 s)

/-- **Discounted timeless convergence (`γ * r < 1`)**: `timelessLaw M m₀ K γ` converges as
`K → ∞` to the resolvent equilibrium `resolventLaw M m₀ γ`. -/
theorem tendsto_timelessLaw_discounted (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0) (t : T) :
    Tendsto (fun K => timelessLaw M m₀ K γ t) atTop (𝓝 (resolventLaw M m₀ γ t)) := by
  have hinv := inv_one_sub_smul_eq_resolvent hM0 h hγ0 hγr
  have hvec : Tendsto (fun K => timelessCumul M m₀ K γ) atTop (𝓝 (m₀ ᵥ* resolvent M γ)) := by
    simp only [timelessCumul_eq_vecMul_partialResolvent]
    exact (((continuous_const : Continuous fun _ : Matrix T T ℝ => m₀).matrix_vecMul
      continuous_id).tendsto _).comp (tendsto_partialResolvent hM0 h hγ0 hγr)
  have hnum : Tendsto (fun K => timelessCumul M m₀ K γ t) atTop
      (𝓝 ((m₀ ᵥ* resolvent M γ) t)) :=
    ((continuous_apply t).tendsto _).comp hvec
  have hden : Tendsto (fun K => ∑ s, timelessCumul M m₀ K γ s) atTop
      (𝓝 (∑ s, (m₀ ᵥ* resolvent M γ) s)) :=
    tendsto_finsetSum _ fun s _ => ((continuous_apply s).tendsto _).comp hvec
  have hZ : 0 < ∑ s, (m₀ ᵥ* resolvent M γ) s :=
    sum_vecMul_resolvent_pos hM0 h hγ0 hγr hm0 hm
  rw [resolventLaw, hinv]
  exact (hnum.div hden hZ.ne').congr fun _ => rfl

/-- **Permanent root memory in the discounted regime**: on the simplex of initial distributions,
`m₀ ↦ resolventLaw M m₀ γ` is **injective** whenever `0 ≤ γ` and `γ * r < 1`. Every distinct
initial state `m₀ ≠ m₁` produces a strictly distinct timeless limit law. -/
theorem resolventLaw_injective (hM0 : ∀ i j, 0 ≤ M i j) (h : M.IsPerronTriple r v w)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγr : γ * r < 1) {m₀ m₁ : T → ℝ}
    (hm₀0 : ∀ t, 0 ≤ m₀ t) (hm₀1 : ∑ t, m₀ t = 1)
    (hm₁0 : ∀ t, 0 ≤ m₁ t) (hm₁1 : ∑ t, m₁ t = 1)
    (heq : resolventLaw M m₀ γ = resolventLaw M m₁ γ) :
    m₀ = m₁ := by
  have hinv := inv_one_sub_smul_eq_resolvent hM0 h hγ0 hγr
  have hm₀_ne : m₀ ≠ 0 := fun h0 => by simp [h0] at hm₀1
  have hm₁_ne : m₁ ≠ 0 := fun h0 => by simp [h0] at hm₁1
  set Z₀ := ∑ s, (m₀ ᵥ* resolvent M γ) s
  set Z₁ := ∑ s, (m₁ ᵥ* resolvent M γ) s
  have hZ₀ : 0 < Z₀ := sum_vecMul_resolvent_pos hM0 h hγ0 hγr hm₀0 hm₀_ne
  have hZ₁ : 0 < Z₁ := sum_vecMul_resolvent_pos hM0 h hγ0 hγr hm₁0 hm₁_ne
  have hprop : m₀ ᵥ* resolvent M γ = (Z₀ / Z₁) • (m₁ ᵥ* resolvent M γ) := by
    funext t
    have ht := congrFun heq t
    simp only [resolventLaw, hinv] at ht
    change (m₀ ᵥ* resolvent M γ) t / Z₀ = (m₁ ᵥ* resolvent M γ) t / Z₁ at ht
    rw [div_eq_div_iff hZ₀.ne' hZ₁.ne'] at ht
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (m₀ ᵥ* resolvent M γ) t = (m₀ ᵥ* resolvent M γ) t * Z₁ / Z₁ := by
          rw [mul_div_cancel_right₀ _ hZ₁.ne']
      _ = (m₁ ᵥ* resolvent M γ) t * Z₀ / Z₁ := by rw [ht]
      _ = Z₀ / Z₁ * (m₁ ᵥ* resolvent M γ) t := by ring
  have hmul := congrArg (· ᵥ* (1 - γ • M)) hprop
  rw [vecMul_vecMul, smul_vecMul, vecMul_vecMul,
    resolvent_mul_one_sub_smul hM0 h hγ0 hγr, vecMul_one, vecMul_one] at hmul
  have hsum := congrArg (fun f : T → ℝ => ∑ t, f t) hmul
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hm₀1, hm₁1, mul_one] at hsum
  rw [hmul, ← hsum, one_smul]

end Discounted

/-! ### Regime II: Supercritical cutoff regime (`1 < γ * r`) and the youngness paradox -/

section Supercritical

/-- **Geometric Toeplitz / boundary-dominance lemma**: if `1 < lam` and `a n → L`, then the
`lam ^ n`-weighted average over `n < K` converges to `L` as `K → ∞`. -/
theorem tendsto_geom_weighted_avg {a : ℕ → ℝ} {L lam : ℝ} (hlam : 1 < lam)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun K => (∑ n ∈ range K, lam ^ n * a n) / ∑ n ∈ range K, lam ^ n) atTop (𝓝 L) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  set B := ∑ n ∈ range N, lam ^ n * |a n - L|
  have hB0 : 0 ≤ B := sum_nonneg fun n _ => mul_nonneg (pow_nonneg hlam0.le n) (abs_nonneg _)
  have hpow_top : Tendsto (fun K : ℕ => B / lam ^ K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hlam)
  rw [Metric.tendsto_atTop] at hpow_top
  obtain ⟨M₀, hM₀⟩ := hpow_top (ε / (2 * lam)) (div_pos hε (by linarith))
  refine ⟨max 1 (max N (M₀ + 1)), fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hKN : N ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKM : M₀ ≤ K - 1 := by
    have : M₀ + 1 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    omega
  set S := ∑ n ∈ range K, lam ^ n
  have hS_ge : lam ^ (K - 1) ≤ S :=
    single_le_sum (fun n _ => pow_nonneg hlam0.le n) (mem_range.2 (by omega))
  have hS_pos : 0 < S := (pow_pos hlam0 _).trans_le hS_ge
  have hdiff : (∑ n ∈ range K, lam ^ n * a n) / S - L =
      (∑ n ∈ range K, lam ^ n * (a n - L)) / S := by
    rw [div_sub' hS_pos.ne']
    congr 1
    rw [show S * L = ∑ n ∈ range K, lam ^ n * L from sum_mul _ _ L, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hS_pos]
  have hnum : |∑ n ∈ range K, lam ^ n * (a n - L)| ≤ B + S * (ε / 2) := by
    calc |∑ n ∈ range K, lam ^ n * (a n - L)|
        ≤ ∑ n ∈ range K, |lam ^ n * (a n - L)| := abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ range K, lam ^ n * |a n - L| :=
          sum_congr rfl fun n _ => by rw [abs_mul, abs_of_pos (pow_pos hlam0 n)]
      _ ≤ ∑ n ∈ range K, ((if n < N then lam ^ n * |a n - L| else 0) + lam ^ n * (ε / 2)) := by
          refine sum_le_sum fun n _ => ?_
          by_cases hn : n < N
          · simp only [hn, ite_true]
            linarith [mul_pos (pow_pos hlam0 n) (half_pos hε)]
          · simp only [hn, ite_false, zero_add]
            have hle : |a n - L| ≤ ε / 2 := by
              simpa [Real.dist_eq] using (hN n (not_lt.1 hn)).le
            exact mul_le_mul_of_nonneg_left hle (pow_nonneg hlam0.le n)
      _ = B + S * (ε / 2) := by
          rw [sum_add_distrib, ← sum_mul]
          congr 1
          rw [← sum_filter]
          have : (range K).filter (· < N) = range N := by
            ext n; simp only [mem_filter, mem_range]; omega
          rw [this]
  have hBS : B / S < ε / 2 := by
    have hm := hM₀ (K - 1) hKM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB0 (pow_pos hlam0 _).le)] at hm
    have h1 : B / S ≤ B / lam ^ (K - 1) :=
      div_le_div_of_nonneg_left hB0 (pow_pos hlam0 _) hS_ge
    calc B / S ≤ B / lam ^ (K - 1) := h1
      _ < ε / (2 * lam) := hm
      _ ≤ ε / 2 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  calc |∑ n ∈ range K, lam ^ n * (a n - L)| / S
      ≤ (B + S * (ε / 2)) / S := div_le_div_of_nonneg_right hnum hS_pos.le
    _ = B / S + ε / 2 := by rw [add_div, mul_div_cancel_left₀ _ hS_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

variable {M : Matrix T T ℝ} {r : ℝ} {v w m₀ : T → ℝ}

/-- Scaled cumulative asymptotics in the supercritical regime `1 < γ * r`:
`timelessCumul M m₀ K γ t / ∑ n ∈ range K, (γ * r) ^ n → (m₀ ⬝ᵥ v) * w t`. -/
theorem tendsto_timelessCumul_div_geom [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) {γ : ℝ} (hγr : 1 < γ * r) (m₀ : T → ℝ) (t : T) :
    Tendsto (fun K => timelessCumul M m₀ K γ t / ∑ n ∈ range K, (γ * r) ^ n)
      atTop (𝓝 ((m₀ ⬝ᵥ v) * w t)) := by
  have horb : Tendsto (fun n : ℕ => (r ^ n)⁻¹ * (m₀ ᵥ* M ^ n) t) atTop (𝓝 ((m₀ ⬝ᵥ v) * w t)) := by
    have hc := (((continuous_const : Continuous fun _ : Matrix T T ℝ => m₀).matrix_vecMul
      continuous_id).tendsto _).comp (hM.tendsto_pow h)
    have hct := ((continuous_apply t).tendsto _).comp hc
    simp only [Function.comp_def, id, vecMul_vecMulVec, Pi.smul_apply, smul_eq_mul] at hct
    refine hct.congr fun n => ?_
    simp [vecMul_smul]
  refine (tendsto_geom_weighted_avg hγr horb).congr fun K => ?_
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [mul_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero n h.pos.ne')]

/-- **Supercritical timeless convergence (`1 < γ * r`)**: the cumulative timeless law converges as
`K → ∞` to the left Perron vector `w / ∑ w`, erasing all memory of `m₀`. -/
theorem tendsto_timelessLaw_supercritical [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) {γ : ℝ} (hγr : 1 < γ * r) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0)
    (t : T) :
    Tendsto (fun K => timelessLaw M m₀ K γ t) atTop (𝓝 (w t / ∑ s, w s)) := by
  have hc : 0 < m₀ ⬝ᵥ v := by rw [dotProduct_comm]; exact dotProduct_pos_of_pos h.right_pos hm0 hm
  have hW : 0 < ∑ s, w s := sum_pos (fun s _ => h.left_pos s) univ_nonempty
  have hnum := tendsto_timelessCumul_div_geom hM h hγr m₀ t
  have hden : Tendsto (fun K => ∑ s, timelessCumul M m₀ K γ s / ∑ n ∈ range K, (γ * r) ^ n)
      atTop (𝓝 (∑ s, (m₀ ⬝ᵥ v) * w s)) :=
    tendsto_finsetSum _ fun s _ => tendsto_timelessCumul_div_geom hM h hγr m₀ s
  have hdiv := hnum.div hden (by rw [← mul_sum]; positivity)
  rw [← mul_sum, mul_div_mul_left _ _ hc.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : 0 < ∑ n ∈ range K, (γ * r) ^ n :=
    sum_pos (fun n _ => pow_pos (zero_lt_one.trans hγr) n) (nonempty_range_iff.2 (by omega))
  rw [← sum_div, div_div_div_cancel_right₀ hS.ne']
  rfl

/-- **Smolin's cumulative distribution `A(p)` (`γ = 1, 1 < r`)**: the undiscounted cumulative
law across all universes up to generation `K` converges to `w / ∑ w`. -/
theorem tendsto_timelessLaw_undiscounted [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) (hr : 1 < r) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0) (t : T) :
    Tendsto (fun K => timelessLaw M m₀ K 1 t) atTop (𝓝 (w t / ∑ s, w s)) :=
  tendsto_timelessLaw_supercritical hM h (by linarith) hm0 hm t

/-! ### The eternal-inflation youngness paradox -/

/-- Total observer count of internal age `a` before horizon `K` (`n + a < K`, so universes born
at generation `n < K - a` have reached age `a`). -/
def cutoffAgeCount (M : Matrix T T ℝ) (m₀ : T → ℝ) (obs : T → ℕ → ℝ) (K a : ℕ) : ℝ :=
  ∑ t, obs t a * ∑ n ∈ range (K - a), (m₀ ᵥ* M ^ n) t

/-- Normalised observer age distribution over internal ages `0, …, A - 1` up to horizon `K`. -/
noncomputable def cutoffAgeLaw (M : Matrix T T ℝ) (m₀ : T → ℝ) (obs : T → ℕ → ℝ)
    (A K a : ℕ) : ℝ :=
  cutoffAgeCount M m₀ obs K a / ∑ b ∈ range A, cutoffAgeCount M m₀ obs K b

/-- Geometric shift ratio: `(∑ n < K - a, r ^ n) / (∑ n < K, r ^ n) → (r ^ a)⁻¹` for `1 < r`. -/
theorem tendsto_geom_sum_sub_div {r : ℝ} (hr : 1 < r) (a : ℕ) :
    Tendsto (fun K : ℕ => (∑ n ∈ range (K - a), r ^ n) / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 ((r ^ a)⁻¹)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_inv : Tendsto (fun K : ℕ => (r⁻¹) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hr0.le) (inv_lt_one_of_one_lt₀ hr)
  have htop : Tendsto (fun K : ℕ => ((r ^ a)⁻¹ - (r⁻¹) ^ K) / (1 - (r⁻¹) ^ K))
      atTop (𝓝 (((r ^ a)⁻¹ - 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub hr_inv).div (tendsto_const_nhds.sub hr_inv) (by norm_num)
  simp only [sub_zero, div_one] at htop
  refine htop.congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with K hK
  rw [geom_sum_eq hr.ne', geom_sum_eq hr.ne', div_div_div_cancel_right₀ (sub_ne_zero.2 hr.ne')]
  have hKa : K = (K - a) + a := by omega
  have hrK : r ^ K ≠ 0 := pow_ne_zero K hr0.ne'
  have hra : r ^ a ≠ 0 := pow_ne_zero a hr0.ne'
  rw [inv_pow]
  calc ((r ^ a)⁻¹ - (r ^ K)⁻¹) / (1 - (r ^ K)⁻¹)
      = (((r ^ a)⁻¹ - (r ^ K)⁻¹) * r ^ K) / ((1 - (r ^ K)⁻¹) * r ^ K) :=
          (mul_div_mul_right _ _ hrK).symm
    _ = (r ^ (K - a) - 1) / (r ^ K - 1) := by
          congr 1
          · rw [sub_mul, inv_mul_cancel₀ hrK]
            nth_rw 1 [hKa]
            rw [pow_add, mul_comm (r ^ (K - a)), inv_mul_cancel_left₀ hra]
          · rw [sub_mul, one_mul, inv_mul_cancel₀ hrK]

/-- Scaled asymptotics of `cutoffAgeCount`:
`cutoffAgeCount M m₀ obs K a / ∑ n < K, r ^ n → (m₀ ⬝ᵥ v) * (r ^ a)⁻¹ * ∑ t, w t * obs t a`. -/
theorem tendsto_cutoffAgeCount_div_geom [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) (hr : 1 < r) (m₀ : T → ℝ) (obs : T → ℕ → ℝ) (a : ℕ) :
    Tendsto (fun K => cutoffAgeCount M m₀ obs K a / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 ((m₀ ⬝ᵥ v) * ((r ^ a)⁻¹ * ∑ t, w t * obs t a))) := by
  have htype : ∀ t, Tendsto
      (fun K : ℕ => (∑ n ∈ range (K - a), (m₀ ᵥ* M ^ n) t) / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 ((r ^ a)⁻¹ * ((m₀ ⬝ᵥ v) * w t))) := fun t => by
    have h1 := (tendsto_timelessCumul_div_geom hM h (γ := 1) (by linarith) m₀ t).comp
      (tendsto_sub_atTop_nat a)
    simp only [Function.comp_def, timelessCumul, one_pow, one_mul] at h1
    have h2 := tendsto_geom_sum_sub_div hr a
    refine (h2.mul h1).congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1)] with K hK
    have hS1 : (∑ n ∈ range (K - a), r ^ n) ≠ 0 :=
      (sum_pos (fun n _ => pow_pos h.pos n) (nonempty_range_iff.2 (by omega))).ne'
    have hS2 : (∑ n ∈ range K, r ^ n) ≠ 0 :=
      (sum_pos (fun n _ => pow_pos h.pos n) (nonempty_range_iff.2 (by omega))).ne'
    field_simp
  have hsum := tendsto_finsetSum univ fun t _ => (htype t).const_mul (obs t a)
  have hlim : ∑ t, obs t a * ((r ^ a)⁻¹ * ((m₀ ⬝ᵥ v) * w t)) =
      (m₀ ⬝ᵥ v) * ((r ^ a)⁻¹ * ∑ t, w t * obs t a) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hlim] at hsum
  refine hsum.congr fun K => ?_
  simp only [cutoffAgeCount, sum_div, mul_div_assoc]

/-- **The eternal-inflation youngness paradox (age-to-birth ratio)**: as the cutoff `K → ∞`, the
ratio of age-`a` observers to age-`0` observers is tilted by `(r ^ a)⁻¹` relative to the
single-universe stationary age ratio `(∑ w t * obs t a) / (∑ w t * obs t 0)`. -/
theorem tendsto_youngness_age_ratio [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) (hr : 1 < r) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0)
    (obs : T → ℕ → ℝ) (hobs0 : 0 < ∑ t, w t * obs t 0) (a : ℕ) :
    Tendsto (fun K => cutoffAgeCount M m₀ obs K a / cutoffAgeCount M m₀ obs K 0)
      atTop (𝓝 ((r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0))) := by
  have hc : 0 < m₀ ⬝ᵥ v := by rw [dotProduct_comm]; exact dotProduct_pos_of_pos h.right_pos hm0 hm
  have hnum := tendsto_cutoffAgeCount_div_geom hM h hr m₀ obs a
  have hden := tendsto_cutoffAgeCount_div_geom hM h hr m₀ obs 0
  simp only [pow_zero, inv_one, one_mul] at hden
  have hdiv := hnum.div hden (mul_pos hc hobs0).ne'
  have hlim : (m₀ ⬝ᵥ v) * ((r ^ a)⁻¹ * ∑ t, w t * obs t a) / ((m₀ ⬝ᵥ v) * ∑ t, w t * obs t 0) =
      (r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0) := by
    field_simp
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos h.pos n) (nonempty_range_iff.2 (by omega))).ne'
  exact div_div_div_cancel_right₀ hS _ _

/-- **Full normalised timeless observer age law (`K → ∞`)**: converges to the `r ^ (-a)`-tilted
stationary age distribution across `0, …, A - 1`. -/
theorem tendsto_cutoffAgeLaw [Nonempty T] (hM : M.IsPrimitive)
    (h : M.IsPerronTriple r v w) (hr : 1 < r) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0)
    (obs : T → ℕ → ℝ) {A : ℕ}
    (hpos : 0 < ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b) (a : ℕ) :
    Tendsto (fun K => cutoffAgeLaw M m₀ obs A K a) atTop
      (𝓝 (((r ^ a)⁻¹ * ∑ t, w t * obs t a) /
        ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b)) := by
  have hc : 0 < m₀ ⬝ᵥ v := by rw [dotProduct_comm]; exact dotProduct_pos_of_pos h.right_pos hm0 hm
  have hnum := tendsto_cutoffAgeCount_div_geom hM h hr m₀ obs a
  have hden : Tendsto (fun K => ∑ b ∈ range A, cutoffAgeCount M m₀ obs K b / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 (∑ b ∈ range A, (m₀ ⬝ᵥ v) * ((r ^ b)⁻¹ * ∑ t, w t * obs t b))) :=
    tendsto_finsetSum _ fun b _ => tendsto_cutoffAgeCount_div_geom hM h hr m₀ obs b
  rw [← mul_sum] at hden
  have hdiv := hnum.div hden (mul_pos hc hpos).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos h.pos n) (nonempty_range_iff.2 (by omega))).ne'
  rw [← sum_div, div_div_div_cancel_right₀ hS]
  rfl

/-- **Exponential youngness suppression under uniform single-universe ages**: if every universe
populates ages `0, …, A - 1` (`1 ≤ A`) equally (`obs t a = obs₀ t`), the `K → ∞` cutoff weight of
age `a` is `(r ^ a)⁻¹ / ∑ b < A, (r ^ b)⁻¹ ≤ (r ^ a)⁻¹`, strictly smaller than age `0`'s share for
every `a ≥ 1`. -/
theorem youngness_uniform_age_le {r : ℝ} (hr : 1 < r) {A a : ℕ} (hA : 1 ≤ A) :
    (r ^ a)⁻¹ / (∑ b ∈ range A, (r ^ b)⁻¹) ≤ (r ^ a)⁻¹ ∧
      (1 ≤ a → (r ^ a)⁻¹ / (∑ b ∈ range A, (r ^ b)⁻¹) < 1 / (∑ b ∈ range A, (r ^ b)⁻¹)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hden_ge : 1 ≤ ∑ b ∈ range A, (r ^ b)⁻¹ := by
    have h0 : (r ^ 0)⁻¹ = 1 := by simp
    rw [← h0]
    exact single_le_sum (fun b _ => inv_nonneg.2 (pow_nonneg hr0.le b))
      (mem_range.2 (by omega))
  have hden_pos : 0 < ∑ b ∈ range A, (r ^ b)⁻¹ := zero_lt_one.trans_le hden_ge
  refine ⟨div_le_self (inv_nonneg.2 (pow_nonneg hr0.le a)) hden_ge, fun ha => ?_⟩
  refine div_lt_div_of_pos_right ?_ hden_pos
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr (by omega))

end Supercritical

/-! ### Non-commuting `(n → ∞, ε → 0⁺)` metastability in CNS -/

section Metastability

omit [DecidableEq T] in
/-- At any fixed generation `n`, `genR N (Q ε) m₀ n` depends continuously on the kernel `Q ε`. -/
theorem tendsto_genR_of_tendsto_kernel {F : Filter ℝ} {Q : ℝ → T → T → ℝ} {Q₀ : T → T → ℝ}
    (hQ : ∀ s t, Tendsto (fun ε => Q ε s t) F (𝓝 (Q₀ s t))) (N m₀ : T → ℝ) (n : ℕ) (t : T) :
    Tendsto (fun ε => genR N (Q ε) m₀ n t) F (𝓝 (genR N Q₀ m₀ n t)) := by
  induction n generalizing t with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    simp only [genR]
    exact tendsto_finsetSum _ fun s _ => ((ih s).mul_const (N s)).mul (hQ s t)

omit [DecidableEq T] in
/-- If `Q₀` cannot escape a basin `B` (`∀ s ∈ B, ∀ t ∉ B, Q₀ s t = 0`) and `m₀` is supported in
`B`, then `genR N Q₀ m₀ n` vanishes outside `B` at every generation `n`. -/
theorem genR_eq_zero_outside_basin {N : T → ℝ} {Q₀ : T → T → ℝ} {m₀ : T → ℝ} {B : Finset T}
    (hbar : ∀ s ∈ B, ∀ t ∉ B, Q₀ s t = 0) (hm₀ : ∀ t ∉ B, m₀ t = 0) (n : ℕ) {t : T}
    (ht : t ∉ B) :
    genR N Q₀ m₀ n t = 0 := by
  induction n generalizing t with
  | zero => exact hm₀ t ht
  | succ n ih =>
    simp only [genR]
    refine sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ B
    · rw [hbar s hs t ht, mul_zero]
    · rw [ih hs, zero_mul, zero_mul]

omit [DecidableEq T] in
/-- **Metastable basin trapping at fixed cosmic horizon `n`**: when `Q ε → Q₀` with `B` a
zero-escape basin of `Q₀`, the generation-`n` type law puts vanishing mass outside `B` as
`ε → 0⁺` for every fixed `n`. -/
theorem tendsto_law_genR_basin_trapped {F : Filter ℝ} {N : T → ℝ} {Q : ℝ → T → T → ℝ}
    {Q₀ : T → T → ℝ} {m₀ : T → ℝ} {B : Finset T}
    (hQ : ∀ s t, Tendsto (fun ε => Q ε s t) F (𝓝 (Q₀ s t)))
    (hbar : ∀ s ∈ B, ∀ t ∉ B, Q₀ s t = 0) (hm₀ : ∀ t ∉ B, m₀ t = 0)
    (n : ℕ) (hZ : 0 < ∑ s ∈ B, genR N Q₀ m₀ n s) {t : T} (ht : t ∉ B) :
    Tendsto (fun ε => genR N (Q ε) m₀ n t / ∑ s, genR N (Q ε) m₀ n s) F (𝓝 0) := by
  have hZ_all : ∑ s, genR N Q₀ m₀ n s = ∑ s ∈ B, genR N Q₀ m₀ n s := by
    rw [← sum_subset (subset_univ B)]
    intro s _ hs
    exact genR_eq_zero_outside_basin hbar hm₀ n hs
  have hnum := tendsto_genR_of_tendsto_kernel hQ N m₀ n t
  rw [genR_eq_zero_outside_basin hbar hm₀ n ht] at hnum
  have hden : Tendsto (fun ε => ∑ s, genR N (Q ε) m₀ n s) F (𝓝 (∑ s, genR N Q₀ m₀ n s)) :=
    tendsto_finsetSum _ fun s _ => tendsto_genR_of_tendsto_kernel hQ N m₀ n s
  have hdiv := hnum.div hden (hZ_all ▸ hZ.ne')
  rw [zero_div] at hdiv
  exact hdiv.congr fun _ => rfl

/-- Any family of stochastic kernels satisfying `1 - ε ≤ Q ε s s` converges entrywise to the
identity kernel as `ε → 0⁺`. -/
theorem tendsto_kernel_id_of_diag {Q : ℝ → T → T → ℝ}
    (hQ : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s))
    (s t : T) :
    Tendsto (fun ε => Q ε s t) (𝓝[>] 0) (𝓝 (if s = t then 1 else 0)) := by
  have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  by_cases hst : s = t
  · subst hst
    simp only [ite_true]
    have hlow : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hQ] with ε hε using hε.2.2 s
    · filter_upwards [hQ] with ε hε
      rw [← hε.2.1 s]
      exact single_le_sum (fun t' _ => hε.1 s t') (mem_univ s)
  · simp only [hst, ite_false]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [hQ] with ε hε using hε.1 s t
    · filter_upwards [hQ] with ε hε
      have hpair : Q ε s s + Q ε s t ≤ ∑ t', Q ε s t' := by
        rw [← sum_pair (f := fun t' => Q ε s t') hst]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t' _ _ => hε.1 s t'
      linarith [hε.2.1 s, hε.2.2 s]

theorem genR_id_single (N : T → ℝ) (s₀ : T) (n : ℕ) (t : T) :
    genR N (fun s t => if s = t then 1 else 0) (Pi.single s₀ 1) n t =
      if t = s₀ then N s₀ ^ n else 0 := by
  induction n generalizing t with
  | zero =>
    rcases eq_or_ne t s₀ with rfl | h
    · simp [genR]
    · simp [genR, h]
  | succ n ih =>
    simp only [genR, ih]
    rcases eq_or_ne t s₀ with rfl | h
    · simp only [ite_true]
      rw [sum_eq_single t]
      · simp [pow_succ]
      · intro s _ hs; simp [hs]
      · simp
    · simp only [h, ite_false]
      refine sum_eq_zero fun s _ => ?_
      rcases eq_or_ne s s₀ with rfl | hs
      · simp [Ne.symm h]
      · simp [hs]

/-- **Fixed-horizon small-mutation limit (`ε → 0⁺` at fixed `n`)**: starting at any reproducing
type `s_loc` (`0 < N s_loc`), as `ε → 0⁺` the generation-`n` law concentrates on `s_loc` for
every fixed `n`. -/
theorem tendsto_law_genR_eps_zero_single {N : T → ℝ} {Q : ℝ → T → T → ℝ}
    (hQ : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s))
    {s_loc : T} (hN_loc : 0 < N s_loc) (n : ℕ) (t : T) :
    Tendsto (fun ε => genR N (Q ε) (Pi.single s_loc 1) n t /
      ∑ s, genR N (Q ε) (Pi.single s_loc 1) n s) (𝓝[>] 0) (𝓝 (if t = s_loc then 1 else 0)) := by
  have hkern := tendsto_kernel_id_of_diag hQ
  have hnum := tendsto_genR_of_tendsto_kernel hkern N (Pi.single s_loc 1) n t
  have hden : Tendsto (fun ε => ∑ s, genR N (Q ε) (Pi.single s_loc 1) n s) (𝓝[>] 0)
      (𝓝 (∑ s, genR N (fun s t => if s = t then 1 else 0) (Pi.single s_loc 1) n s)) :=
    tendsto_finsetSum _ fun s _ => tendsto_genR_of_tendsto_kernel hkern N (Pi.single s_loc 1) n s
  simp only [genR_id_single, sum_ite_eq', mem_univ, ite_true] at hnum hden
  have hpow : 0 < N s_loc ^ n := pow_pos hN_loc n
  have hdiv := hnum.div hden hpow.ne'
  have hlim : (if t = s_loc then N s_loc ^ n else 0) / N s_loc ^ n =
      if t = s_loc then 1 else 0 := by
    split_ifs <;> simp [div_self hpow.ne']
  rw [hlim] at hdiv
  exact hdiv.congr fun _ => rfl

/-- **Non-commuting `(n → ∞)` and `(ε → 0⁺)` limits in CNS metastability.**
When the ensemble starts at a suboptimal peak `s_loc` (`0 < N s_loc < N s_glob`) with primitive
mean matrices for small `ε > 0`:
* taking `ε → 0⁺` first and `n → ∞` second traps the law at `s_loc` (`limit = 1`);
* taking `n → ∞` first and `ε → 0⁺` second tunnels across the valley and evacuates `s_loc`
  (`limit = 0`);
so the two iterated limits are strictly unequal (`1 ≠ 0`). -/
theorem metastable_limits_noncommuting {N : T → ℝ} (hN : ∀ s, 0 ≤ N s)
    {Q : ℝ → T → T → ℝ} {r : ℝ → ℝ} {v w : ℝ → T → ℝ}
    (hQ : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) ∧ (meanMatrix N (Q ε)).IsPrimitive ∧
      (meanMatrix N (Q ε)).IsPerronTriple (r ε) (v ε) (w ε))
    {s_loc s_glob : T} (hN_loc : 0 < N s_loc) (hlt : N s_loc < N s_glob) :
    let L : ℕ → ℝ → ℝ := fun n ε =>
      genR N (Q ε) (Pi.single s_loc 1) n s_loc /
        ∑ s, genR N (Q ε) (Pi.single s_loc 1) n s
    limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) = 1 ∧
      limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) = 0 ∧
      limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) ≠
        limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) := by
  intro L
  have : Nonempty T := ⟨s_loc⟩
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hQ_base : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) := by
    filter_upwards [hQ] with ε hε using ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have h_eps_first : ∀ n : ℕ, limUnder (𝓝[>] 0) (fun ε => L n ε) = 1 := fun n => by
    have ht := tendsto_law_genR_eps_zero_single hQ_base hN_loc n s_loc
    simp only [ite_true] at ht
    exact ht.limUnder_eq
  have h1 : limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) = 1 := by
    simp only [h_eps_first]
    exact tendsto_const_nhds.limUnder_eq
  have hm0 : ∀ t, 0 ≤ (Pi.single s_loc 1 : T → ℝ) t := fun t => by
    rcases eq_or_ne t s_loc with rfl | h
    · simp
    · simp [h]
  have hm_ne : (Pi.single s_loc 1 : T → ℝ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 s_loc
  have h_n_first_ev : ∀ᶠ ε in 𝓝[>] 0,
      limUnder atTop (fun n => L n ε) = w ε s_loc / ∑ s, w ε s := by
    filter_upwards [hQ] with ε hε
    exact (tendsto_law_genR hε.2.2.2.1 hε.2.2.2.2 hm0 hm_ne s_loc).limUnder_eq
  have hQ_perron : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) ∧ (meanMatrix N (Q ε)).IsPerronTriple (r ε) (v ε) (w ε) := by
    filter_upwards [hQ] with ε hε using ⟨hε.1, hε.2.1, hε.2.2.1, hε.2.2.2.2⟩
  have h_stat_zero := tendsto_left_div_sum_zero hN hQ_perron hlt
  have h2 : limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) = 0 :=
    (h_stat_zero.congr' (h_n_first_ev.mono fun ε hε => hε.symm)).limUnder_eq
  exact ⟨h1, h2, by rw [h1, h2]; exact one_ne_zero⟩

/-- **Sharpness / negative test for non-commutativity**: if the population starts at the unique
global fitness maximum `s_glob` (`∀ t ≠ s_glob, N t < N s_glob`), then both iterated limits equal
`1` and **commute**. -/
theorem commuting_limits_at_global_max {N : T → ℝ} (hN : ∀ s, 0 ≤ N s)
    {Q : ℝ → T → T → ℝ} {r : ℝ → ℝ} {v w : ℝ → T → ℝ}
    (hQ : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) ∧ (meanMatrix N (Q ε)).IsPrimitive ∧
      (meanMatrix N (Q ε)).IsPerronTriple (r ε) (v ε) (w ε))
    {s_glob : T} (hN_glob : 0 < N s_glob) (hmax : ∀ t, t ≠ s_glob → N t < N s_glob) :
    let L : ℕ → ℝ → ℝ := fun n ε =>
      genR N (Q ε) (Pi.single s_glob 1) n s_glob /
        ∑ s, genR N (Q ε) (Pi.single s_glob 1) n s
    limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) = 1 ∧
      limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) = 1 := by
  intro L
  have : Nonempty T := ⟨s_glob⟩
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hQ_base : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) := by
    filter_upwards [hQ] with ε hε using ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have h_eps_first : ∀ n : ℕ, limUnder (𝓝[>] 0) (fun ε => L n ε) = 1 := fun n => by
    have ht := tendsto_law_genR_eps_zero_single hQ_base hN_glob n s_glob
    simp only [ite_true] at ht
    exact ht.limUnder_eq
  have h1 : limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) = 1 := by
    simp only [h_eps_first]
    exact tendsto_const_nhds.limUnder_eq
  have hm0 : ∀ t, 0 ≤ (Pi.single s_glob 1 : T → ℝ) t := fun t => by
    rcases eq_or_ne t s_glob with rfl | h
    · simp
    · simp [h]
  have hm_ne : (Pi.single s_glob 1 : T → ℝ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 s_glob
  have hQ_perron : ∀ᶠ ε in 𝓝[>] 0, (∀ s t, 0 ≤ Q ε s t) ∧ (∀ s, ∑ t, Q ε s t = 1) ∧
      (∀ s, 1 - ε ≤ Q ε s s) ∧ (meanMatrix N (Q ε)).IsPerronTriple (r ε) (v ε) (w ε) := by
    filter_upwards [hQ] with ε hε using ⟨hε.1, hε.2.1, hε.2.2.1, hε.2.2.2.2⟩
  have hother : ∀ t ∈ univ.erase s_glob,
      Tendsto (fun ε => w ε t / ∑ s, w ε s) (𝓝[>] 0) (𝓝 0) :=
    fun t ht => tendsto_left_div_sum_zero hN hQ_perron (hmax t (mem_erase.1 ht).1)
  have hsum_other : Tendsto (fun ε => ∑ t ∈ univ.erase s_glob, w ε t / ∑ s, w ε s) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using tendsto_finsetSum (univ.erase s_glob) hother
  have hstat_one : Tendsto (fun ε => w ε s_glob / ∑ s, w ε s) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun ε => 1 - ∑ t ∈ univ.erase s_glob, w ε t / ∑ s, w ε s) (𝓝[>] 0)
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub hsum_other
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hQ] with ε hε
    have hW : (∑ s, w ε s) ≠ 0 :=
      (sum_pos (fun s _ => hε.2.2.2.2.left_pos s) univ_nonempty).ne'
    have htot : (w ε s_glob / ∑ s, w ε s) + ∑ t ∈ univ.erase s_glob, w ε t / ∑ s, w ε s = 1 := by
      rw [add_sum_erase univ (fun t => w ε t / ∑ s, w ε s) (mem_univ s_glob), ← sum_div,
        div_self hW]
    linarith
  have h_n_first_ev : ∀ᶠ ε in 𝓝[>] 0,
      limUnder atTop (fun n => L n ε) = w ε s_glob / ∑ s, w ε s := by
    filter_upwards [hQ] with ε hε
    exact (tendsto_law_genR hε.2.2.2.1 hε.2.2.2.2 hm0 hm_ne s_glob).limUnder_eq
  have h2 : limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) = 1 :=
    (hstat_one.congr' (h_n_first_ev.mono fun ε hε => hε.symm)).limUnder_eq
  exact ⟨h1, h2⟩

end Metastability

/-! ### Sample-path stochastic timeless equilibrium and sample-path youngness paradox -/

open MeasureTheory ProbabilityTheory

section SamplePathTimeless

/-- Random sample-path `γ`-discounted cumulative population up to generation cutoff `K`:
`∑ n ∈ range K, γ ^ n * (Z n ω t : ℝ)`. -/
def sampleTimelessCumul {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (K : ℕ) (γ : ℝ) (ω : Ω) (t : T) : ℝ :=
  ∑ n ∈ range K, γ ^ n * (Z n ω t : ℝ)

/-- Random sample-path `γ`-discounted cumulative type law across generations `n < K`:
`(∑ n ∈ range K, γ ^ n * (Z n ω t : ℝ)) / ∑ s, ∑ n ∈ range K, γ ^ n * (Z n ω s : ℝ)`. -/
noncomputable def sampleTimelessLaw {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (K : ℕ) (γ : ℝ)
    (ω : Ω) (t : T) : ℝ :=
  sampleTimelessCumul Z K γ ω t / ∑ s, sampleTimelessCumul Z K γ ω s

/-- Random sample-path observer count at internal age `a` before horizon `K` (`n + a < K`). -/
def sampleCutoffAgeCount {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (obs : T → ℕ → ℝ) (K a : ℕ)
    (ω : Ω) : ℝ :=
  ∑ t, obs t a * ∑ n ∈ range (K - a), (Z n ω t : ℝ)

/-- Random sample-path observer age distribution across internal ages `0, …, A - 1` up to `K`. -/
noncomputable def sampleCutoffAgeLaw {Ω : Type*} (Z : ℕ → Ω → T → ℕ) (obs : T → ℕ → ℝ)
    (A K a : ℕ) (ω : Ω) : ℝ :=
  sampleCutoffAgeCount Z obs K a ω / ∑ b ∈ range A, sampleCutoffAgeCount Z obs K b ω

omit [Fintype T] [DecidableEq T] in
/-- Pathwise scaled cumulative asymptotics (`1 < γ * r`): along any trajectory `z : ℕ → T → ℝ`
satisfying `z n t / r ^ n → c * w t`, the `γ ^ n`-weighted cumulative sum up to `K` scales as
`(c * w t) * ∑ n < K, (γ * r) ^ n`. -/
theorem tendsto_pathwise_cumul_div_geom {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr0 : 0 < r) {γ : ℝ} (hγr : 1 < γ * r)
    (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t))) (t : T) :
    Tendsto (fun K => (∑ n ∈ range K, γ ^ n * z n t) / ∑ n ∈ range K, (γ * r) ^ n)
      atTop (𝓝 (c * w t)) := by
  have horb : Tendsto (fun n => (r ^ n)⁻¹ * z n t) atTop (𝓝 (c * w t)) :=
    (hz t).congr fun n => div_eq_inv_mul (z n t) (r ^ n)
  refine (tendsto_geom_weighted_avg hγr horb).congr fun K => ?_
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [mul_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero n hr0.ne')]

omit [DecidableEq T] in
/-- Pathwise supercritical timeless law (`1 < γ * r`, `0 < c`): the random amplitude `c` cancels
between numerator and denominator, yielding `w t / ∑ s, w s`. -/
theorem tendsto_pathwise_timelessLaw [Nonempty T] {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr0 : 0 < r) (hc : 0 < c) (hw : ∀ s, 0 < w s) {γ : ℝ} (hγr : 1 < γ * r)
    (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t))) (t : T) :
    Tendsto (fun K => (∑ n ∈ range K, γ ^ n * z n t) / ∑ s, ∑ n ∈ range K, γ ^ n * z n s)
      atTop (𝓝 (w t / ∑ s, w s)) := by
  have hW : 0 < ∑ s, w s := sum_pos (fun s _ => hw s) univ_nonempty
  have hnum := tendsto_pathwise_cumul_div_geom hr0 hγr hz t
  have hden : Tendsto
      (fun K => ∑ s, (∑ n ∈ range K, γ ^ n * z n s) / ∑ n ∈ range K, (γ * r) ^ n)
      atTop (𝓝 (∑ s, c * w s)) :=
    tendsto_finsetSum _ fun s _ => tendsto_pathwise_cumul_div_geom hr0 hγr hz s
  have hdiv := hnum.div hden (by rw [← mul_sum]; positivity)
  rw [← mul_sum, mul_div_mul_left _ _ hc.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : 0 < ∑ n ∈ range K, (γ * r) ^ n :=
    sum_pos (fun n _ => pow_pos (zero_lt_one.trans hγr) n) (nonempty_range_iff.2 (by omega))
  rw [← sum_div]
  exact div_div_div_cancel_right₀ hS.ne' _ _

omit [Fintype T] [DecidableEq T] in
/-- Pathwise shifted generation sum (`n < K - a`) scaled by `∑ n < K, r ^ n`. -/
theorem tendsto_pathwise_sub_sum_div_geom {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr : 1 < r) (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t)))
    (a : ℕ) (t : T) :
    Tendsto (fun K : ℕ => (∑ n ∈ range (K - a), z n t) / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 ((r ^ a)⁻¹ * (c * w t))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1 := (tendsto_pathwise_cumul_div_geom hr0 (γ := 1) (by linarith) hz t).comp
    (tendsto_sub_atTop_nat a)
  simp only [Function.comp_def, one_pow, one_mul] at h1
  have h2 := tendsto_geom_sum_sub_div hr a
  refine (h2.mul h1).congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with K hK
  have hS1 : (∑ n ∈ range (K - a), r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos hr0 n) (nonempty_range_iff.2 (by omega))).ne'
  have hS2 : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos hr0 n) (nonempty_range_iff.2 (by omega))).ne'
  field_simp

omit [Fintype T] [DecidableEq T] in
/-- Pathwise single-type observer age-to-birth ratio (`1 < r`, `0 < c`): along any trajectory with
`z n t / r ^ n → c * w t`, the ratio of age-`a` to age-`0` observers of type `t` up to horizon `K`
converges to `r ^ (-(a : ℝ)) * obs t a / obs t 0`. -/
theorem tendsto_pathwise_type_youngness_ratio {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr : 1 < r) (hc : 0 < c) {t : T} (hwt : 0 < w t)
    (hz : ∀ s, Tendsto (fun n => z n s / r ^ n) atTop (𝓝 (c * w s)))
    (obs : T → ℕ → ℝ) (hobs0 : obs t 0 ≠ 0) (a : ℕ) :
    Tendsto (fun K : ℕ =>
      (obs t a * ∑ n ∈ range (K - a), z n t) / (obs t 0 * ∑ n ∈ range K, z n t))
      atTop (𝓝 (r ^ (-(a : ℝ)) * obs t a / obs t 0)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnum := (tendsto_pathwise_sub_sum_div_geom hr hz a t).const_mul (obs t a)
  have hden := (tendsto_pathwise_sub_sum_div_geom hr hz 0 t).const_mul (obs t 0)
  simp only [Nat.sub_zero, pow_zero, inv_one, one_mul] at hden
  have hcw_ne : c * w t ≠ 0 := (mul_pos hc hwt).ne'
  have hdiv := hnum.div hden (mul_ne_zero hobs0 hcw_ne)
  have hlim : (obs t a * ((r ^ a)⁻¹ * (c * w t))) / (obs t 0 * (c * w t)) =
      r ^ (-(a : ℝ)) * obs t a / obs t 0 := by
    calc (obs t a * ((r ^ a)⁻¹ * (c * w t))) / (obs t 0 * (c * w t))
        = ((r ^ a)⁻¹ * obs t a * (c * w t)) / (obs t 0 * (c * w t)) := by ring
      _ = (r ^ a)⁻¹ * obs t a / obs t 0 := mul_div_mul_right _ _ hcw_ne
      _ = r ^ (-(a : ℝ)) * obs t a / obs t 0 := by rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos hr0 n) (nonempty_range_iff.2 (by omega))).ne'
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ hS _ _

omit [DecidableEq T] in
/-- Pathwise scaled asymptotics of total age-`a` observer count across all types. -/
theorem tendsto_pathwise_ageCount_div_geom {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr : 1 < r) (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t)))
    (obs : T → ℕ → ℝ) (a : ℕ) :
    Tendsto (fun K => (∑ t, obs t a * ∑ n ∈ range (K - a), z n t) / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 (c * ((r ^ a)⁻¹ * ∑ t, w t * obs t a))) := by
  have hsum := tendsto_finsetSum univ fun t _ =>
    (tendsto_pathwise_sub_sum_div_geom hr hz a t).const_mul (obs t a)
  have hlim : ∑ t, obs t a * ((r ^ a)⁻¹ * (c * w t)) =
      c * ((r ^ a)⁻¹ * ∑ t, w t * obs t a) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [hlim] at hsum
  refine hsum.congr fun K => ?_
  simp only [sum_div, mul_div_assoc]

omit [DecidableEq T] in
/-- Pathwise total observer age-to-birth ratio (`1 < r`, `0 < c`). -/
theorem tendsto_pathwise_youngness_ratio {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr : 1 < r) (hc : 0 < c)
    (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t)))
    (obs : T → ℕ → ℝ) (hobs0 : 0 < ∑ t, w t * obs t 0) (a : ℕ) :
    Tendsto (fun K =>
      (∑ t, obs t a * ∑ n ∈ range (K - a), z n t) /
        (∑ t, obs t 0 * ∑ n ∈ range K, z n t))
      atTop (𝓝 ((r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnum := tendsto_pathwise_ageCount_div_geom hr hz obs a
  have hden := tendsto_pathwise_ageCount_div_geom hr hz obs 0
  simp only [Nat.sub_zero, pow_zero, inv_one, one_mul] at hden
  have hdiv := hnum.div hden (mul_pos hc hobs0).ne'
  have hlim : c * ((r ^ a)⁻¹ * ∑ t, w t * obs t a) / (c * ∑ t, w t * obs t 0) =
      (r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0) := by
    rw [mul_div_mul_left _ _ hc.ne', mul_div_assoc]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hS : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos hr0 n) (nonempty_range_iff.2 (by omega))).ne'
  exact div_div_div_cancel_right₀ hS _ _

omit [DecidableEq T] in
/-- Pathwise normalised observer age distribution across `0, …, A - 1` (`1 < r`, `0 < c`). -/
theorem tendsto_pathwise_cutoffAgeLaw {z : ℕ → T → ℝ} {r c : ℝ} {w : T → ℝ}
    (hr : 1 < r) (hc : 0 < c)
    (hz : ∀ t, Tendsto (fun n => z n t / r ^ n) atTop (𝓝 (c * w t)))
    (obs : T → ℕ → ℝ) {A : ℕ}
    (hpos : 0 < ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b) (a : ℕ) :
    Tendsto (fun K =>
      (∑ t, obs t a * ∑ n ∈ range (K - a), z n t) /
        ∑ b ∈ range A, ∑ t, obs t b * ∑ n ∈ range (K - b), z n t)
      atTop (𝓝 (((r ^ a)⁻¹ * ∑ t, w t * obs t a) /
        ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnum := tendsto_pathwise_ageCount_div_geom hr hz obs a
  have hden : Tendsto
      (fun K => ∑ b ∈ range A,
        (∑ t, obs t b * ∑ n ∈ range (K - b), z n t) / ∑ n ∈ range K, r ^ n)
      atTop (𝓝 (∑ b ∈ range A, c * ((r ^ b)⁻¹ * ∑ t, w t * obs t b))) :=
    tendsto_finsetSum _ fun b _ => tendsto_pathwise_ageCount_div_geom hr hz obs b
  rw [← mul_sum] at hden
  have hdiv := hnum.div hden (mul_pos hc hpos).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  simp only [Pi.div_apply]
  have hS : (∑ n ∈ range K, r ^ n) ≠ 0 :=
    (sum_pos (fun n _ => pow_pos hr0 n) (nonempty_range_iff.2 (by omega))).ne'
  rw [← sum_div]
  exact div_div_div_cancel_right₀ hS _ _

/-- **Sample-Path Stochastic Timeless Equilibrium (`BoundedVarianceGW`, `1 < γ * r`)**:
for `P`-almost every random branching multiverse `ω` on `{0 < W_∞ ω}`, the random cumulative
observer fraction `sampleTimelessLaw Z K γ ω t` across generations `n < K` converges to the left
Perron equilibrium `w t / ∑ s, w s` (`W_∞ ω` cancels between numerator and denominator). -/
theorem ae_tendsto_samplePath_timelessLaw [Nonempty T]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}
    (hB : BoundedVarianceGW T Z ℱ P M σSq) (hM : M.IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    {γ : ℝ} (hγr : 1 < γ * r) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ t : T,
      Tendsto (fun K => sampleTimelessLaw Z K γ ω t) atTop (𝓝 (w t / ∑ s, w s)) := by
  filter_upwards [hB.ae_tendsto_galtonWatson_perron hM htr hr] with ω hω hpos t
  exact tendsto_pathwise_timelessLaw htr.pos hpos htr.left_pos hγr hω t

/-- **Undiscounted Sample-Path Smolin Cumulative Law (`γ = 1`, `BoundedVarianceGW`)**. -/
theorem ae_tendsto_samplePath_timelessLaw_undiscounted [Nonempty T]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}
    (hB : BoundedVarianceGW T Z ℱ P M σSq) (hM : M.IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ t : T,
      Tendsto (fun K => sampleTimelessLaw Z K 1 ω t) atTop (𝓝 (w t / ∑ s, w s)) :=
  ae_tendsto_samplePath_timelessLaw hB hM htr hr (by linarith)

/-- **Sample-Path Stochastic Timeless Equilibrium under Weak $L \log L$ Moments (`1 < γ * r`)**:
on `(gwZ z₀, gwMeasure p)` under `HasLLogLMoment p` (without finite second moments), almost surely
on `{0 < W_∞ ω}`, `sampleTimelessLaw (gwZ z₀) K γ ω t → w t / ∑ s, w s` as `K → ∞`. -/
theorem ae_tendsto_samplePath_timelessLaw_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {γ : ℝ} (hγr : 1 < γ * r) (z₀ : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω → ∀ t : T,
        Tendsto (fun K => sampleTimelessLaw (gwZ z₀) K γ ω t) atTop (𝓝 (w t / ∑ s, w s)) := by
  filter_upwards [ae_tendsto_gwZ_perron_llogL hL hM htr hr z₀] with ω hω hpos t
  exact tendsto_pathwise_timelessLaw htr.pos hpos htr.left_pos hγr hω t

/-- **Undiscounted Sample-Path Smolin Cumulative Law (`γ = 1`) under `HasLLogLMoment`**. -/
theorem ae_tendsto_samplePath_timelessLaw_undiscounted_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω → ∀ t : T,
        Tendsto (fun K => sampleTimelessLaw (gwZ z₀) K 1 ω t) atTop (𝓝 (w t / ∑ s, w s)) :=
  ae_tendsto_samplePath_timelessLaw_llogL hL hM htr hr (by linarith) z₀

/-- **Sample-Path Per-Type Youngness Paradox (`BoundedVarianceGW`)**: almost surely on `{0 < W_∞}`,
the random sample-path ratio of age-`a` to age-`0` observers of type `t` across `n + a < K`
converges to `r ^ (-(a : ℝ)) * obs t a / obs t 0`. -/
theorem ae_tendsto_samplePath_type_youngness_ratio [Nonempty T]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}
    (hB : BoundedVarianceGW T Z ℱ P M σSq) (hM : M.IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (obs : T → ℕ → ℝ) {t : T} (hobs0 : obs t 0 ≠ 0) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ a : ℕ,
      Tendsto (fun K =>
        (obs t a * ∑ n ∈ range (K - a), (Z n ω t : ℝ)) /
          (obs t 0 * ∑ n ∈ range K, (Z n ω t : ℝ)))
        atTop (𝓝 (r ^ (-(a : ℝ)) * obs t a / obs t 0)) := by
  filter_upwards [hB.ae_tendsto_galtonWatson_perron hM htr hr] with ω hω hpos a
  exact tendsto_pathwise_type_youngness_ratio hr hpos (htr.left_pos t) hω obs hobs0 a

/-- **Sample-Path Per-Type Youngness Paradox under `HasLLogLMoment`**. -/
theorem ae_tendsto_samplePath_type_youngness_ratio_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) (obs : T → ℕ → ℝ) {t : T} (hobs0 : obs t 0 ≠ 0) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω → ∀ a : ℕ,
        Tendsto (fun K =>
          (obs t a * ∑ n ∈ range (K - a), (gwZ z₀ n ω t : ℝ)) /
            (obs t 0 * ∑ n ∈ range K, (gwZ z₀ n ω t : ℝ)))
          atTop (𝓝 (r ^ (-(a : ℝ)) * obs t a / obs t 0)) := by
  filter_upwards [ae_tendsto_gwZ_perron_llogL hL hM htr hr z₀] with ω hω hpos a
  exact tendsto_pathwise_type_youngness_ratio hr hpos (htr.left_pos t) hω obs hobs0 a

/-- **Sample-Path Total Observer Youngness Paradox (`BoundedVarianceGW`)**: almost surely on
`{0 < W_∞}`, the total age-`a` to age-`0` observer ratio across all universe types converges to
`(r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0)`. -/
theorem ae_tendsto_samplePath_youngness_ratio [Nonempty T]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}
    (hB : BoundedVarianceGW T Z ℱ P M σSq) (hM : M.IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (obs : T → ℕ → ℝ) (hobs0 : 0 < ∑ t, w t * obs t 0) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ a : ℕ,
      Tendsto (fun K => sampleCutoffAgeCount Z obs K a ω / sampleCutoffAgeCount Z obs K 0 ω)
        atTop (𝓝 ((r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0))) := by
  filter_upwards [hB.ae_tendsto_galtonWatson_perron hM htr hr] with ω hω hpos a
  simpa only [sampleCutoffAgeCount, Nat.sub_zero] using
    tendsto_pathwise_youngness_ratio hr hpos hω obs hobs0 a

/-- **Sample-Path Total Observer Youngness Paradox under `HasLLogLMoment`**. -/
theorem ae_tendsto_samplePath_youngness_ratio_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) (obs : T → ℕ → ℝ) (hobs0 : 0 < ∑ t, w t * obs t 0) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω → ∀ a : ℕ,
        Tendsto (fun K =>
          sampleCutoffAgeCount (gwZ z₀) obs K a ω / sampleCutoffAgeCount (gwZ z₀) obs K 0 ω)
          atTop (𝓝 ((r ^ a)⁻¹ * ((∑ t, w t * obs t a) / ∑ t, w t * obs t 0))) := by
  filter_upwards [ae_tendsto_gwZ_perron_llogL hL hM htr hr z₀] with ω hω hpos a
  simpa only [sampleCutoffAgeCount, Nat.sub_zero] using
    tendsto_pathwise_youngness_ratio hr hpos hω obs hobs0 a

/-- **Sample-Path Cutoff Observer Age Law (`BoundedVarianceGW`)**: almost surely on `{0 < W_∞}`,
the random normalised observer age distribution across `0, …, A - 1` converges to the
`r ^ (-a)`-tilted stationary age law. -/
theorem ae_tendsto_samplePath_cutoffAgeLaw [Nonempty T]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {Z : ℕ → Ω → T → ℕ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix T T ℝ} {σSq : ℝ}
    (hB : BoundedVarianceGW T Z ℱ P M σSq) (hM : M.IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : M.IsPerronTriple r v w) (hr : 1 < r)
    (obs : T → ℕ → ℝ) {A : ℕ}
    (hpos_age : 0 < ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b) :
    ∀ᵐ ω ∂P, 0 < perronLimit Z ℱ P r v ω → ∀ a : ℕ,
      Tendsto (fun K => sampleCutoffAgeLaw Z obs A K a ω)
        atTop (𝓝 (((r ^ a)⁻¹ * ∑ t, w t * obs t a) /
          ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b)) := by
  filter_upwards [hB.ae_tendsto_galtonWatson_perron hM htr hr] with ω hω hpos a
  exact tendsto_pathwise_cutoffAgeLaw hr hpos hω obs hpos_age a

/-- **Sample-Path Cutoff Observer Age Law under `HasLLogLMoment`**. -/
theorem ae_tendsto_samplePath_cutoffAgeLaw_llogL [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (z₀ : T → ℕ) (obs : T → ℕ → ℝ) {A : ℕ}
    (hpos_age : 0 < ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b) :
    ∀ᵐ ω ∂(gwMeasure p),
      0 < perronLimit (gwZ z₀) (gwFiltration T) (gwMeasure p) r v ω → ∀ a : ℕ,
        Tendsto (fun K => sampleCutoffAgeLaw (gwZ z₀) obs A K a ω)
          atTop (𝓝 (((r ^ a)⁻¹ * ∑ t, w t * obs t a) /
            ∑ b ∈ range A, (r ^ b)⁻¹ * ∑ t, w t * obs t b)) := by
  filter_upwards [ae_tendsto_gwZ_perron_llogL hL hM htr hr z₀] with ω hω hpos a
  exact tendsto_pathwise_cutoffAgeLaw hr hpos hω obs hpos_age a

end SamplePathTimeless

/-! ### Concrete non-vacuity witnesses -/

namespace Example

/-- **Unconditional non-vacuity witness for non-commuting `(n, ε)` metastability**: on the
three-type fitness landscape `Nline = ![2, 1, 3]` with nearest-neighbour mutation `Qline ε`
(local peak `0` separated by fitness valley `1` from global peak `2`), starting at `0` gives
`lim_{n → ∞} lim_{ε → 0⁺} law(n, ε)(0) = 1 ≠ 0 = lim_{ε → 0⁺} lim_{n → ∞} law(n, ε)(0)`. -/
theorem line_metastable_limits_ne :
    let L : ℕ → ℝ → ℝ := fun n ε =>
      genR Nline (Qline ε) (Pi.single 0 1) n 0 /
        ∑ s, genR Nline (Qline ε) (Pi.single 0 1) n s
    limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) = 1 ∧
      limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) = 0 ∧
      limUnder atTop (fun n => limUnder (𝓝[>] 0) (fun ε => L n ε)) ≠
        limUnder (𝓝[>] 0) (fun ε => limUnder atTop (fun n => L n ε)) := by
  classical
  have triple_choice : ∀ ε : ℝ, ∃ r v w,
      (0 < ε ∧ ε < 1) → (meanMatrix Nline (Qline ε)).IsPerronTriple r v w := fun ε => by
    by_cases hε : 0 < ε ∧ ε < 1
    · obtain ⟨r, v, w, htr⟩ := exists_isPerronTriple_line hε.1 hε.2
      exact ⟨r, v, w, fun _ => htr⟩
    · exact ⟨1, fun _ => 1, fun _ => 1, fun hc => absurd hc hε⟩
  choose r v w hrvw using triple_choice
  refine metastable_limits_noncommuting (N := Nline) (Q := Qline) (r := r) (v := v) (w := w)
    (s_loc := 0) (s_glob := 2)
    (fun s => by fin_cases s <;> simp [Nline]) ?_
    (by simp [Nline]) (by simp [Nline]; norm_num)
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt] with ε (hε0 : 0 < ε) hε1
  exact ⟨Qline_nonneg hε0.le hε1.le, Qline_sum ε, Qline_diag ε,
    isPrimitive_meanMatrix_line hε0 hε1, hrvw ε ⟨hε0, hε1⟩⟩

/-- **Non-vacuity witness for the discounted / supercritical dichotomy**: on the supercritical
matrix `2 • fib` (`r > 2 > 1`), `γ = 0` (`γ * r = 0 < 1`) remembers the initial distribution
injectively, whereas `γ = 1` (`γ * r = r > 1`) converges to the unique Perron equilibrium from
every nonzero initial distribution. -/
theorem two_fib_dichotomy_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 2, 0]
    M.IsPrimitive ∧
      ∃ r v w, M.IsPerronTriple r v w ∧ 1 < r ∧
        (∀ m₀ m₁ : Fin 2 → ℝ, (∀ i, 0 ≤ m₀ i) → ∑ i, m₀ i = 1 →
          (∀ i, 0 ≤ m₁ i) → ∑ i, m₁ i = 1 →
          resolventLaw M m₀ 0 = resolventLaw M m₁ 0 → m₀ = m₁) ∧
        (∀ m₀ : Fin 2 → ℝ, (∀ i, 0 ≤ m₀ i) → m₀ ≠ 0 → ∀ t : Fin 2,
          Tendsto (fun K => timelessLaw M m₀ K 1 t) atTop (𝓝 (w t / ∑ s, w s))) := by
  intro M
  have hprim : M.IsPrimitive :=
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [M], 2, two_pos, fun i j => by
      fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  obtain ⟨r, v, w, htr, -⟩ := hprim.exists_isPerronTriple
  have hM0 : ∀ i j, 0 ≤ M i j := hprim.nonneg
  have hr2 : 2 ≤ r := by
    have := htr.diag_le hM0 0
    simpa [M] using this
  have hr1 : 1 < r := by linarith
  refine ⟨hprim, r, v, w, htr, hr1, ?_, ?_⟩
  · intro m₀ m₁ hm₀0 hm₀1 hm₁0 hm₁1 heq
    exact resolventLaw_injective hM0 htr le_rfl (by simp) hm₀0 hm₀1 hm₁0 hm₁1 heq
  · intro m₀ hm₀ hm t
    exact tendsto_timelessLaw_undiscounted hprim htr hr1 hm₀ hm t

/-- **Unconditional Infinite-Variance Sample-Path Timeless & Youngness Witness**:
on the heavy-tailed two-type branching multiverse `GaltonWatsonExample.heavyLaw`
(`HasLLogLMoment ∧ ¬ HasSecondMoment`), survival occurs with strictly positive probability, and
for `gwMeasure heavyLaw`-almost every surviving multiverse tree `ω`:
1. the undiscounted random cumulative observer fraction up to cutoff `K` converges to `1 / 2` for
   each type `t : Fin 2`; and
2. under uniform per-universe observer production `obs _ _ = 1`, the random sample-path ratio of
   age-`a` to age-`0` observers up to horizon `K` converges to `(heavyPerronRoot ^ a)⁻¹` for
   every internal proper age `a : ℕ`. -/
theorem heavy_samplePath_timeless_and_youngness_witness :
    let p := GaltonWatsonExample.heavyLaw
    let r := GaltonWatsonExample.heavyPerronRoot
    let z₀ : Fin 2 → ℕ := Pi.single 0 1
    let P := gwMeasure p
    HasLLogLMoment p ∧
    ¬ HasSecondMoment p ∧
    0 < P.real {ω | 0 < perronLimit (gwZ z₀) (gwFiltration (Fin 2)) P r ![1, 1] ω} ∧
    (∀ᵐ ω ∂P, 0 < perronLimit (gwZ z₀) (gwFiltration (Fin 2)) P r ![1, 1] ω →
      (∀ t : Fin 2,
        Tendsto (fun K => sampleTimelessLaw (gwZ z₀) K 1 ω t) atTop (𝓝 (1 / 2))) ∧
      (∀ a : ℕ,
        Tendsto (fun K =>
          sampleCutoffAgeCount (gwZ z₀) (fun _ _ => 1) K a ω /
            sampleCutoffAgeCount (gwZ z₀) (fun _ _ => 1) K 0 ω)
          atTop (𝓝 ((r ^ a)⁻¹)))) := by
  intro p r z₀ P
  have hL : HasLLogLMoment p := GaltonWatsonExample.hasLLogLMoment_heavyLaw
  have hnot2 : ¬ HasSecondMoment p := GaltonWatsonExample.not_hasSecondMoment_heavyLaw
  have hr : 1 < r := GaltonWatsonExample.one_lt_heavyPerronRoot
  obtain ⟨hprim, htr⟩ := GaltonWatsonExample.isPrimitive_and_perron_heavyLaw
  have hz_ne : z₀ ≠ 0 := fun h => by simpa [z₀] using congrFun h 0
  have hpos := measureReal_perronLimit_pos_llogL hL htr hr hz_ne
  have htime := ae_tendsto_samplePath_timelessLaw_undiscounted_llogL hL hprim htr hr z₀
  have hobs0 : (0 : ℝ) < ∑ t : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) t * 1 := by
    simp [Fin.sum_univ_two]
  have hyoung := ae_tendsto_samplePath_youngness_ratio_llogL hL hprim htr hr z₀
    (obs := fun _ _ => 1) hobs0
  refine ⟨hL, hnot2, hpos, ?_⟩
  filter_upwards [htime, hyoung] with ω hωt hωy hWpos
  refine ⟨fun t => ?_, fun a => ?_⟩
  · have hw : (![1 / 2, 1 / 2] : Fin 2 → ℝ) t / ∑ s : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s =
        1 / 2 := by
      fin_cases t <;> simp [Fin.sum_univ_two] <;> norm_num
    exact hw ▸ hωt hWpos t
  · have hratio : (r ^ a)⁻¹ *
        ((∑ t : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) t * 1) /
          ∑ t : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) t * 1) = (r ^ a)⁻¹ := by
      simp [Fin.sum_univ_two]
    exact hratio ▸ hωy hWpos a

end Example

end SOA.Selection

#print axioms SOA.Selection.inv_one_sub_smul_eq_resolvent
#print axioms SOA.Selection.tendsto_timelessLaw_discounted
#print axioms SOA.Selection.resolventLaw_injective
#print axioms SOA.Selection.tendsto_timelessLaw_supercritical
#print axioms SOA.Selection.tendsto_youngness_age_ratio
#print axioms SOA.Selection.tendsto_cutoffAgeLaw
#print axioms SOA.Selection.metastable_limits_noncommuting
#print axioms SOA.Selection.commuting_limits_at_global_max
#print axioms SOA.Selection.ae_tendsto_samplePath_timelessLaw
#print axioms SOA.Selection.ae_tendsto_samplePath_timelessLaw_llogL
#print axioms SOA.Selection.ae_tendsto_samplePath_type_youngness_ratio
#print axioms SOA.Selection.ae_tendsto_samplePath_type_youngness_ratio_llogL
#print axioms SOA.Selection.ae_tendsto_samplePath_youngness_ratio
#print axioms SOA.Selection.ae_tendsto_samplePath_youngness_ratio_llogL
#print axioms SOA.Selection.ae_tendsto_samplePath_cutoffAgeLaw
#print axioms SOA.Selection.ae_tendsto_samplePath_cutoffAgeLaw_llogL
#print axioms SOA.Selection.Example.line_metastable_limits_ne
#print axioms SOA.Selection.Example.two_fib_dichotomy_witness
#print axioms SOA.Selection.Example.heavy_samplePath_timeless_and_youngness_witness
