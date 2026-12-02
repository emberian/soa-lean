import SOA.Agency.ReflectiveOracle.Sampling
import SOA.Solomonoff.Merging.Semimeasure

set_option autoImplicit false

/-!
# Prediction and interval calibration for the reflective Solomonoff prior

The completed universal mixture merges with every completed component and satisfies
finite-horizon squared-error and block-prediction bounds. For computable rational
intervals, an oracle program samples the projected forecast. Its description weight
gives Kusum’s cumulative interval-error bound for every compatible data law
(arXiv:2611.14454, Theorem 2.6).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-- **One-Step Solomonoff–Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared prediction error over any horizon
`N` is at most `((encode M + 1) * log 2) / 2`. -/
theorem sum_expectedSqError_reflectiveM_le (O : Query → ℝ) (M : Code) (N : ℕ) :
    ∑ t ∈ Finset.range N,
      expectedSqError (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) t ≤
      ((encode M + 1 : ℝ) * Real.log 2) / 2 := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h' := sum_expectedSqError_le (isBitMeasure_completedMeasure M O) hν hc hdom N
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h'

/-- **`k`-Step Block Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared `k`-step `ℓ¹` distance is bounded by
`2 * k * ((encode M + 1) * log 2)`. -/
theorem sum_expectedSqBlockDist_reflectiveM_le (O : Query → ℝ) (M : Code) (N k : ℕ) :
    ∑ n ∈ Finset.range N,
      expectedSqBlockDist (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) n k ≤
      2 * k * ((encode M + 1 : ℝ) * Real.log 2) := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hμ := isSeqMeasure_iff_isBitMeasure.2 (isBitMeasure_completedMeasure M O)
  have hν : IsSeqSemimeasure (fun x => (reflectiveM O x).toReal) :=
    isSeqSemimeasure_iff_isBitSemimeasure.2
      ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
        fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h := sum_expectedSqBlockDist_le hμ hν hc hdom N k
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h

/-- **Blackwell–Dubins Uniform Multi-Step Merging for `reflectiveM O`**:
along `seqMeasure (completedMeasure M O)`-almost every infinite bit sequence `z`, the `k`-step
predictions of `reflectiveM O` merge with `completedMeasure M O` uniformly in `k`. -/
theorem ae_mergesAlong_reflectiveM (O : Query → ℝ) (M : Code) :
    ∀ᵐ z ∂seqMeasure (completedMeasure M O),
      MergesAlong (fun x => (reflectiveM O x).toReal)
        (prefixMass (seqMeasure (completedMeasure M O))) z := by
  set P := seqMeasure (completedMeasure M O)
  have hadd : ∀ x, completedMeasure M O (x ++ [false]) + completedMeasure M O (x ++ [true]) =
      completedMeasure M O x := fun x => by
    have h := (isMeasure_completedMeasure M O).additive x
    rwa [Fintype.sum_bool, add_comm] at h
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_seqMeasure (isMeasure_completedMeasure M O).nil
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * prefixMass P x ≤ (reflectiveM O x).toReal := by
    intro x
    have hP : prefixMass P x = (completedMeasure M O x).toReal := by
      rw [prefixMass_eq, measureReal_def,
        seqMeasure_cyl ((isSemimeasure_completedMeasure M O).ne_top []) hadd x]
    rw [hP]
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  exact ae_mergesAlong hν hc hdom

/-- Distance from a forecast `p ∈ [0, 1]` to a constraint interval `[a, b]` (`2611.14454` Thm. 2.6):
`max (max (a - p) (p - b)) 0`. -/
noncomputable def intervalDist (p a b : ℝ) : ℝ :=
  max (max (a - p) (p - b)) 0

/-- Clamping `p` onto `[a, b]` (`a ≤ b`) changes `p` by exactly `|clamp - p| = intervalDist p a b`. -/
theorem abs_clamp_sub_eq_intervalDist {p a b : ℝ} (hab : a ≤ b) :
    |max a (min p b) - p| = intervalDist p a b := by
  unfold intervalDist
  rcases lt_or_ge p a with hpa | hap
  · have hmin : min p b = p := min_eq_left (hpa.le.trans hab)
    have hmax : max a p = a := max_eq_left hpa.le
    rw [hmin, hmax, abs_of_pos (sub_pos.2 hpa)]
    have h1 : max (a - p) (p - b) = a - p := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith)]
  · rcases le_or_gt p b with hpb | hbp
    · rw [min_eq_left hpb, max_eq_right hap, sub_self, abs_zero]
      have h1 : max (a - p) (p - b) ≤ 0 := max_le (by linarith) (by linarith)
      rw [max_eq_right h1]
    · rw [min_eq_right hbp.le, max_eq_right hab, abs_of_neg (by linarith)]
      have h1 : max (a - p) (p - b) = p - b := max_eq_right (by linarith)
      rw [h1, max_eq_left (by linarith)]
      ring

/-- One-step Bernoulli Bregman/KL projection inequality (`2611.14454` eq. (4)):
when `m ∈ [a, b] ⊆ [0, 1]` and `q = max a (min p b)` with `p ∈ (0, 1)`,
`2 * intervalDist p a b ^ 2 ≤ m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p))`. -/
theorem two_mul_sq_intervalDist_le_kl_diff {m p a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hma : a ≤ m) (hmb : m ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    let q := max a (min p b)
    2 * intervalDist p a b ^ 2 ≤
      m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p)) := by
  intro q
  have hq0 : 0 ≤ q := le_max_of_le_left ha0
  have hq1 : q ≤ 1 := max_le (hab.trans hb1) ((min_le_right p b).trans hb1)
  have hpinsker := two_mul_sq_le_binaryKL hq0 hq1 hp0 hp1
  have hdist_sq : (q - p) ^ 2 = intervalDist p a b ^ 2 := by
    rw [← sq_abs, abs_clamp_sub_eq_intervalDist hab]
  rw [← hdist_sq]
  -- Show `(m - q)` and `log (q / p)` + `log ((1 - p) / (1 - q))` have the same sign:
  rcases hq0.eq_or_lt with hq_zero | hq_pos
  · -- `q = 0` forces `a = 0` and `min p b = 0`; since `p > 0`, `b = 0`, hence `m = 0 = q`:
    have ha_zero : a = 0 := le_antisymm (hq_zero ▸ le_max_left a (min p b)) ha0
    have hmin_zero : min p b ≤ 0 := hq_zero ▸ le_max_right a (min p b)
    have hb_zero : b = 0 := le_antisymm (by
      rcases min_cases p b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith) (ha_zero ▸ hab)
    have hm_zero : m = 0 := le_antisymm (hb_zero ▸ hmb) (ha_zero ▸ hma)
    change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
    rw [hm_zero, ← hq_zero]
    simpa [← hq_zero] using hpinsker
  · rcases hq1.eq_or_lt with hq_one | hq_lt1
    · -- `q = 1`: since `p < 1`, `min p b < 1`, so `a = 1`, hence `b = 1` and `m = 1 = q`:
      have hmin_lt : min p b < 1 := lt_of_le_of_lt (min_le_left p b) hp1
      have ha_one : a = 1 := by
        rcases max_cases a (min p b) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm.trans hq_one
        · linarith
      have hm_one : m = 1 := le_antisymm ( hmb.trans hb1 ) (ha_one ▸ hma)
      change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
      rw [hm_one]
      simpa [hq_one] using hpinsker
    · -- Interior `0 < q < 1`: use exact identity `(m - q) * log ((q * (1 - p)) / (p * (1 - q))) ≥ 0`:
      have hgap : (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) -
          (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) =
          (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) := by ring
      suffices hnonneg : 0 ≤ (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) by
        linarith
      rcases lt_or_ge p a with hpa | hap
      · -- `p < a`: `q = a`, so `m ≥ q > p` and `1 - q < 1 - p`:
        have hqa : q = a := by
          dsimp [q]
          rw [min_eq_left (hpa.le.trans hab), max_eq_left hpa.le]
        have hmq : 0 ≤ m - q := by linarith
        have hl1 : 0 ≤ Real.log (q / p) :=
          Real.log_nonneg ((one_le_div hp0).2 (by linarith))
        have hl2 : Real.log ((1 - q) / (1 - p)) ≤ 0 :=
          Real.log_nonpos (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).2 (by linarith))
        exact mul_nonneg hmq (by linarith)
      · rcases le_or_gt p b with hpb | hbp
        · -- `a ≤ p ≤ b`: `q = p`, log terms vanish:
          have hqp : q = p := by
            dsimp [q]
            rw [min_eq_left hpb, max_eq_right hap]
          simp [hqp]
        · -- `b < p`: `q = b`, so `m ≤ q < p` and `1 - q > 1 - p`:
          have hqb : q = b := by
            dsimp [q]
            rw [min_eq_right hbp.le, max_eq_right hab]
          have hmq : m - q ≤ 0 := by linarith
          have hl1 : Real.log (q / p) ≤ 0 :=
            Real.log_nonpos (div_nonneg hq0 hp0.le) ((div_le_one hp0).2 (by linarith))
          have hl2 : 0 ≤ Real.log ((1 - q) / (1 - p)) :=
            Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
          exact mul_nonneg_of_nonpos_of_nonpos hmq (by linarith)

/-- Projected comparison measure `ν_I` (`2611.14454` Proof of Theorem 2.6) clamping `ξ`'s next-bit
forecast `ξ(x ++ [true]) / ξ x` onto `[l x, u x]` at every history `x`. -/
noncomputable def intervalProjKernel (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) : Kernel Bool :=
  Kernel.bernoulli fun h =>
    let p := Set.projIcc (l h) (u h) (hlu h) (ξ (h ++ [true]) / ξ h)
    ⟨p, (hl0 h).trans p.property.1, p.property.2.trans (hu1 h)⟩

noncomputable def intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : List Bool) : ℝ :=
  ((intervalProjKernel ξ l u hl0 hlu hu1).pathProb x).toReal

theorem isBitMeasure_intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    IsBitMeasure (intervalProjMeasure ξ l u hl0 hlu hu1) :=
  (Kernel.isMeasure_pathProb (Kernel.isStochastic_bernoulli _)).toReal_isBitMeasure

private theorem intervalProjMeasure_step (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : List Bool) :
    intervalProjMeasure ξ l u hl0 hlu hu1 (x ++ [true]) =
      intervalProjMeasure ξ l u hl0 hlu hu1 x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
    intervalProjMeasure ξ l u hl0 hlu hu1 (x ++ [false]) =
      intervalProjMeasure ξ l u hl0 hlu hu1 x *
        (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) := by
  set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
  have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
  have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
  constructor
  · simp only [intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
      Kernel.bernoulli_apply, Set.coe_projIcc, min_comm (u x),
      ↓reduceIte]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0]
  · simp only [intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
      Kernel.bernoulli_apply, Set.coe_projIcc, min_comm (u x),
      Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]

private theorem intervalProjMeasure_pos_of_compat {ξ μ l u : List Bool → ℝ}
    (hξ : IsBitMeasure ξ) (hξ_pos : ∀ x, 0 < ξ x)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hμ : IsBitMeasure μ)
    (hcompat : ∀ x, l x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ u x * μ x) :
    ∀ x, 0 < μ x → 0 < intervalProjMeasure ξ l u hl0 hlu hu1 x := by
  set ν := intervalProjMeasure ξ l u hl0 hlu hu1
  have hν : IsBitMeasure ν := isBitMeasure_intervalProjMeasure ξ l u hl0 hlu hu1
  have hν_step : ∀ x, ν (x ++ [true]) = ν x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
      ν (x ++ [false]) = ν x * (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) :=
    intervalProjMeasure_step ξ l u hl0 hlu hu1
  intro x
  induction x using List.reverseRecOn with
  | nil => intro _; rw [hν.nil]; exact zero_lt_one
  | append_singleton y b ih =>
    intro hμ_yb
    have hμ_y : 0 < μ y := by
      have hadd := hμ.additive y
      have h0f := hμ.nonneg (y ++ [false])
      have h0t := hμ.nonneg (y ++ [true])
      cases b <;> linarith
    have hν_y : 0 < ν y := ih hμ_y
    set p := ξ (y ++ [true]) / ξ y
    have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
    have hp1 : p < 1 :=
      (div_lt_one (hξ_pos y)).2 (by linarith [hξ.additive y, hξ_pos (y ++ [false])])
    set q := max (l y) (min p (u y))
    cases b
    · rw [(hν_step y).2]
      have hq_lt1 : q < 1 := by
        by_contra hge1
        have hq1 : q = 1 := le_antisymm
          (max_le ((hlu y).trans (hu1 y)) ((min_le_right _ _).trans (hu1 y))) (not_lt.1 hge1)
        have hl1 : l y = 1 := by
          rcases max_cases (l y) (min p (u y)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hm.symm.trans hq1
          · linarith [min_le_left p (u y)]
        have hmt : μ y ≤ μ (y ++ [true]) := by
          have := (hcompat y).1; rw [hl1, one_mul] at this; exact this
        linarith [hμ.additive y]
      exact mul_pos hν_y (by linarith)
    · rw [(hν_step y).1]
      have hq_pos : 0 < q := by
        by_contra hle0
        have hq0 : q = 0 := le_antisymm (not_lt.1 hle0) (le_max_of_le_left (hl0 y))
        have hmin0 : min p (u y) ≤ 0 := hq0 ▸ le_max_right (l y) (min p (u y))
        have hu0 : u y = 0 := le_antisymm
          (by rcases min_cases p (u y) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith) (hl0 y |>.trans (hlu y))
        have hmt : μ (y ++ [true]) ≤ 0 := by
          have := (hcompat y).2; rw [hu0, zero_mul] at this; exact this
        linarith
      exact mul_pos hν_y hq_pos

/-- **Kusum's Incomplete-Model Projection Theorem (`2611.14454` Theorem 2.6)**:
let `[l x, u x] ⊆ [0, 1]` specify conditional interval constraints at each history `x`, let `ξ` be
a full-support probability measure dominating its `[l, u]`-projection `ν_I` with constant `c > 0`,
and let `μ` be *any* probability measure compatible with `[l, u]` (`l x * μ x ≤ μ (x ++ [true]) ≤ u x * μ x`,
even if `μ` is uncomputable!). Then over every horizon `N`,
`2 * ∑_{t < N} E_μ[dist(ξ(1 | x_{<t}), [l(x_{<t}), u(x_{<t})])^2] ≤ log (1 / c)`. -/
theorem sum_expectedSqIntervalDist_le {ξ μ l u : List Bool → ℝ}
    (hξ : IsBitMeasure ξ) (hξ_pos : ∀ x, 0 < ξ x)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ x, c * intervalProjMeasure ξ l u hl0 hlu hu1 x ≤ ξ x)
    (hμ : IsBitMeasure μ)
    (hcompat : ∀ x, l x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ u x * μ x)
    (N : ℕ) :
    2 * ∑ t ∈ Finset.range N,
      ∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2 ≤
      Real.log (1 / c) := by
  set ν := intervalProjMeasure ξ l u hl0 hlu hu1
  have hν : IsBitMeasure ν := isBitMeasure_intervalProjMeasure ξ l u hl0 hlu hu1
  have hν_step : ∀ x, ν (x ++ [true]) = ν x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
      ν (x ++ [false]) = ν x * (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) :=
    intervalProjMeasure_step ξ l u hl0 hlu hu1
  have hac_ν : ∀ x, 0 < μ x → 0 < ν x :=
    intervalProjMeasure_pos_of_compat hξ hξ_pos hl0 hlu hu1 hμ hcompat
  -- Stepwise KL telescoping: `2 * E_μ[d_t^2] ≤ L (t + 1) - L t` where `L t = ∑_{|x|=t} μ x * log (ν x / ξ x)`:
  let L : ℕ → ℝ := fun t => ∑ x ∈ words Bool t, μ x * Real.log (ν x / ξ x)
  have hstep_le : ∀ t,
      2 * (∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2) ≤
        L (t + 1) - L t := by
    intro t
    dsimp only [L]
    rw [sum_words_bool_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hμ.nonneg x).eq_or_lt with hμ0 | hμx
    · have hμf : μ (x ++ [false]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [true])]) (hμ.nonneg _)
      have hμt : μ (x ++ [true]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [false])]) (hμ.nonneg _)
      rw [← hμ0, hμf, hμt]
      simp
    · have hνx : 0 < ν x := hac_ν x hμx
      set p := ξ (x ++ [true]) / ξ x
      have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
      have hp1 : p < 1 := (div_lt_one (hξ_pos x)).2 (by linarith [hξ.additive x, hξ_pos (x ++ [false])])
      have h1p : 1 - p = ξ (x ++ [false]) / ξ x := by
        have hadd := hξ.additive x
        have hne := (hξ_pos x).ne'
        dsimp [p]; field_simp; linarith
      set m := μ (x ++ [true]) / μ x
      have hma : l x ≤ m := (le_div_iff₀ hμx).2 (hcompat x).1
      have hmb : m ≤ u x := (div_le_iff₀ hμx).2 (hcompat x).2
      have h1m : 1 - m = μ (x ++ [false]) / μ x := by
        have hadd := hμ.additive x
        have hne := hμx.ne'
        dsimp [m]; field_simp; linarith
      set q := max (l x) (min p (u x))
      have hbreg := mul_le_mul_of_nonneg_left
        (two_mul_sq_intervalDist_le_kl_diff (hl0 x) (hlu x) (hu1 x) hma hmb hp0 hp1) hμx.le
      -- Relate `μ x * (m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p)))` to the log increment:
      have hterm_t : μ x * (m * Real.log (q / p)) =
          μ (x ++ [true]) * (Real.log (ν (x ++ [true]) / ξ (x ++ [true])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [true])).eq_or_lt with hmt0 | hmt_pos
        · simp [m, ← hmt0]
        · have hνt : 0 < ν (x ++ [true]) := hac_ν _ hmt_pos
          have hqp : q / p = (ν (x ++ [true]) / ξ (x ++ [true])) / (ν x / ξ x) := by
            rw [(hν_step x).1]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [true])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * m = μ (x ++ [true]) := mul_div_cancel₀ _ hμx.ne'
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνt (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hterm_f : μ x * ((1 - m) * Real.log ((1 - q) / (1 - p))) =
          μ (x ++ [false]) * (Real.log (ν (x ++ [false]) / ξ (x ++ [false])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [false])).eq_or_lt with hmf0 | hmf_pos
        · simp [h1m, ← hmf0]
        · have hνf : 0 < ν (x ++ [false]) := hac_ν _ hmf_pos
          have hqp : (1 - q) / (1 - p) = (ν (x ++ [false]) / ξ (x ++ [false])) / (ν x / ξ x) := by
            rw [(hν_step x).2, h1p]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [false])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * (1 - m) = μ (x ++ [false]) := by
            rw [h1m, mul_div_cancel₀ _ hμx.ne']
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνf (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hrhs : μ x * (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) =
          (μ (x ++ [false]) * Real.log (ν (x ++ [false]) / ξ (x ++ [false])) +
            μ (x ++ [true]) * Real.log (ν (x ++ [true]) / ξ (x ++ [true]))) -
          μ x * Real.log (ν x / ξ x) := by
        rw [mul_add, hterm_t, hterm_f, ← hμ.additive x]
        ring
      change 2 * (μ x * intervalDist p (l x) (u x) ^ 2) ≤ _
      linarith
  -- Sum `t = 0 .. N - 1`, telescope `L N - L 0`, and bound `L 0 = 0`, `L N ≤ log (1 / c)`:
  have htele : ∑ t ∈ Finset.range N, (L (t + 1) - L t) = L N - L 0 :=
    Finset.sum_range_sub L N
  have hL0 : L 0 = 0 := by
    simp [L, words_zero, hμ.nil, hν.nil, hξ.nil]
  have hLN : L N ≤ Real.log (1 / c) := by
    have hterm : ∀ x ∈ words Bool N, μ x * Real.log (ν x / ξ x) ≤ μ x * Real.log (1 / c) := by
      intro x _
      rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hνx := hac_ν x hpos
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hνx (hξ_pos x)) ?_) hpos.le
        rw [div_le_div_iff₀ (hξ_pos x) hc, one_mul, mul_comm]
        exact hdom x
    calc L N ≤ ∑ x ∈ words Bool N, μ x * Real.log (1 / c) := Finset.sum_le_sum hterm
      _ = Real.log (1 / c) := by
        rw [← Finset.sum_mul, (isSeqMeasure_iff_isBitMeasure.2 hμ).sum_words N, one_mul]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) => hstep_le t
  rw [← Finset.mul_sum, htele, hL0, sub_zero] at hsum
  exact hsum.trans hLN

/-- A reflective comparison between two possible Bernoulli samplers picks their larger
success probability. At equality every oracle randomisation gives the same value. -/
theorem mix_eq_max_of_comparison {p a t : ℝ}
    (hlt : p < a → t = 0) (hgt : a < p → t = 1) :
    t * p + (1 - t) * a = max a p := by
  rcases lt_trichotomy p a with h | rfl | h
  · simp [hlt h, max_eq_left h.le]
  · rw [max_self]; ring
  · simp [hgt h, max_eq_right h.le]

private theorem mix_eq_min_of_comparison {p b t : ℝ}
    (hlt : p < b → t = 0) (hgt : b < p → t = 1) :
    t * b + (1 - t) * p = min p b := by
  rcases lt_trichotomy p b with h | rfl | h
  · simp [hlt h, min_eq_left h.le]
  · rw [min_self]; ring
  · simp [hgt h, min_eq_right h.le]

/-- Project an oracle-sampled conditional probability onto a computable rational interval.
The same compiled machine works for every reflective oracle. It compares the forecast to
both endpoints and samples the selected endpoint or the original forecast. -/
theorem exists_intervalProjCode (q : ℕ → Query) (l u : ℕ → RatThresh)
    (hq : Computable q) (hl : Computable l) (hu : Computable u)
    (hl0 : ∀ x, 0 ≤ threshVal (l x)) (hlu : ∀ x, threshVal (l x) ≤ threshVal (u x))
    (hu1 : ∀ x, threshVal (u x) ≤ 1) :
    ∃ M : Code, ∀ {O : Query → ℝ}, IsReflectiveOracle O → ∀ x,
      completedProb M x O = (Set.projIcc _ _ (hlu x) (O (q x)) : ℝ) := by
  obtain ⟨S, hS⟩ := exists_querySampler q hq
  let cmd (x : ℕ) (tr : List Bool) : OracleCmd :=
    if tr.isEmpty then OracleCmd.draw (OracleDraw.query ⟨S, x, l x⟩)
    else if tr.length = 1 then OracleCmd.draw (OracleDraw.query ⟨S, x, u x⟩)
    else if tr.length = 2 then
      if tr.headD false then
        if tr.getLastD false then OracleCmd.draw (OracleDraw.coin (u x)) else OracleCmd.draw (OracleDraw.query (q x))
      else OracleCmd.draw (OracleDraw.coin (l x))
    else OracleCmd.halt (tr.getLastD false)
  obtain ⟨M, hM⟩ := exists_oneStepCode (cmd := cmd) (by unfold cmd; oracle_computable)
  refine ⟨M, fun {O} hO x => ?_⟩
  have hb : IsBoundedCmd 4 (cmd x) [] := by
    apply IsBoundedCmd.draw (.query _) rfl <;> apply IsBoundedCmd.draw (.query _) rfl
    all_goals first
      | exact .draw (.coin _) rfl (.halt true rfl) (.halt false rfl)
      | exact .draw (.query _) rfl (.halt true rfl) (.halt false rfl)
  obtain ⟨hp, hh⟩ := hS O x
  rw [clamp01_of_mem_Icc (hO.mem_Icc _)] at hp
  have hlow := hO.compare hh (l x)
  have hhigh := hO.compare hh (u x)
  rw [hp] at hlow hhigh
  have hmin := mix_eq_min_of_comparison hhigh.1 hhigh.2
  have hmax := mix_eq_max_of_comparison (p := min (O (q x)) (threshVal (u x)))
    (a := threshVal (l x)) (t := O ⟨S, x, l x⟩)
    (fun h => hlow.1 ((min_lt_iff.mp h).resolve_right (not_lt_of_ge (hlu x))))
    (fun h => hlow.2 (lt_min_iff.mp h).1)
  rw [completedProb_eq_acceptProb_of_halts hO (acceptProb_add_rejectProb_eq_one_of_bounded (hM x) hb O),
    acceptProb_of_bounded (hM x) hb O]
  have hlx : threshVal (l x) ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0 x, (hlu x).trans (hu1 x)⟩
  have hux : threshVal (u x) ∈ Set.Icc (0 : ℝ) 1 := ⟨(hl0 x).trans (hlu x), hu1 x⟩
  change clamp01 (O ⟨S, x, l x⟩) *
      (clamp01 (O ⟨S, x, u x⟩) * (clamp01 (threshVal (u x)) * 1 + _ * 0) +
        (1 - clamp01 (O ⟨S, x, u x⟩)) * (clamp01 (O (q x)) * 1 + _ * 0)) +
      (1 - clamp01 (O ⟨S, x, l x⟩)) *
      (clamp01 (O ⟨S, x, u x⟩) * (clamp01 (threshVal (l x)) * 1 + _ * 0) +
        (1 - clamp01 (O ⟨S, x, u x⟩)) * (clamp01 (threshVal (l x)) * 1 + _ * 0)) = _
  simp only [clamp01_of_mem_Icc (hO.mem_Icc _), clamp01_of_mem_Icc hlx,
    clamp01_of_mem_Icc hux, mul_one, mul_zero, add_zero]
  rw [Set.coe_projIcc, min_comm (threshVal (u x)), hmin, ← hmax]
  ring

/-- The projected cylinder law is a component of the reflective mixture whenever its input
forecasts can be sampled by a computable family of oracle queries. -/
theorem exists_completedMeasure_intervalProj (q : List Bool → Query) (l u : List Bool → RatThresh)
    (hq : Computable q) (hl : Computable l) (hu : Computable u)
    (hl0 : ∀ x, 0 ≤ threshVal (l x)) (hlu : ∀ x, threshVal (l x) ≤ threshVal (u x))
    (hu1 : ∀ x, threshVal (u x) ≤ 1) :
    ∃ M : Code, ∀ {O : Query → ℝ}, IsReflectiveOracle O → ∀ ξ : List Bool → ℝ,
      (∀ x, O (q x) = ξ (x ++ [true]) / ξ x) → ∀ x,
      (completedMeasure M O x).toReal = intervalProjMeasure ξ
        (fun h => threshVal (l h)) (fun h => threshVal (u h))
        hl0 hlu hu1 x := by
  let history (n : ℕ) := (decode (α := List Bool) n).getD []
  have hd : Computable history := by unfold history; oracle_computable
  obtain ⟨M, hM⟩ := exists_intervalProjCode (q ∘ history) (l ∘ history) (u ∘ history)
    (hq.comp hd) (hl.comp hd) (hu.comp hd) (fun n => hl0 (history n))
    (fun n => hlu (history n)) (fun n => hu1 (history n))
  refine ⟨M, fun {O} hO ξ hqξ x => ?_⟩
  unfold completedMeasure intervalProjMeasure
  congr 1
  suffices heq : completedKernel M O = intervalProjKernel ξ _ _ _ _ _ by rw [heq]
  ext h b
  simp only [completedKernel, intervalProjKernel, Kernel.bernoulli_apply, hM hO,
    Set.coe_projIcc, Function.comp_apply, history, encodek, Option.getD_some, hqξ]

/-- Kusum's interval calibration bound for the universal reflective predictor. The single
description-length constant depends on the computable endpoints and works for every
reflective oracle, compatible measure, and finite horizon. -/
theorem sum_expectedSqIntervalDist_reflectiveM_le (l u : List Bool → RatThresh)
    (hl : Computable l) (hu : Computable u)
    (hl0 : ∀ x, 0 ≤ threshVal (l x)) (hlu : ∀ x, threshVal (l x) ≤ threshVal (u x))
    (hu1 : ∀ x, threshVal (u x) ≤ 1) :
    ∃ M : Code, ∀ {O : Query → ℝ}, IsReflectiveOracle O →
      let ξ := fun h => (reflectiveM O h).toReal
      let L := fun (h : List Bool) => threshVal (l h)
      let U := fun (h : List Bool) => threshVal (u h)
      ∀ {μ}, IsBitMeasure μ → (∀ x, L x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ U x * μ x) →
      ∀ N, 2 * ∑ t ∈ Finset.range N, ∑ x ∈ words Bool t,
        μ x * intervalDist (ξ (x ++ [true]) / ξ x) (L x) (U x) ^ 2 ≤
          (encode M + 1 : ℝ) * Real.log 2 := by
  obtain ⟨q, hq, H⟩ := reflectiveM_forecasts_samplable
  obtain ⟨M, hM⟩ := exists_completedMeasure_intervalProj q l u hq hl hu hl0 hlu hu1
  refine ⟨M, ?_⟩
  intro O hO ξ L U μ hμ hcompat N
  have hdom x := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
    (reflectiveM_dominates_completed O M x)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    hM hO ξ (H hO)] at hdom
  have H := sum_expectedSqIntervalDist_le (isBitMeasure_reflectiveM O) (reflectiveM_pos hO)
    hl0 hlu hu1
    (by positivity : (0 : ℝ) < 2⁻¹ ^ (encode M + 1)) hdom hμ hcompat N
  simpa only [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] using H

end SOA.Agency
