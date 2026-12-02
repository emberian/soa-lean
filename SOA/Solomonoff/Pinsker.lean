import SOA.Solomonoff.Basic

set_option autoImplicit false

/-!
# The log-sum inequality and Pinsker's inequality on a finite type

For a probability vector `p` and a subprobability vector `q` on a finite type, with `q i > 0`
wherever `p i > 0`,

  `(∑ i, |p i - q i|) ^ 2 ≤ 2 * ∑ i, p i * log (p i / q i)`.

This is Pinsker's inequality in the form Hutter uses for sequence prediction: his distances
`a = ∑ i, |y i - z i|` and `d = ∑ i, y i ln (y i / z i)` satisfy `a ≤ √(2 d)` (inequality (4)
of *Convergence and loss bounds for Bayesian sequence prediction*, where it is cited from Cover
and Thomas, for two probability vectors). Here the reference vector may be a *sub*probability,
which is what prediction with a semimeasure needs; that extension is not in the source.
The two-point case is proved first, by calculus (`two_mul_sq_le_binaryKL`, with its
subprobability form `two_mul_sq_le_kl_sub`, which keeps the sharp constant `2 (y₀ - z₀)²` that
the one-step convergence theorem uses); the general case reduces to it by the log-sum inequality,
applied to the two blocks `{i | q i ≤ p i}` and its complement.

## Main results

* `two_mul_sq_le_binaryKL`, `two_mul_sq_le_kl_sub`: binary Pinsker, against a probability and
  against a subprobability.
* `sum_mul_log_div_le_sum`: the **log-sum inequality**
  `(∑ p) * log (∑ p / ∑ q) ≤ ∑ p i * log (p i / q i)`.
* `sum_mul_log_div_nonneg`: **Gibbs' inequality** for a reference of total mass at most that of
  `p`.
* `sq_sum_abs_sub_le_two_mul_sum_mul_log`: **Pinsker's inequality**.
* `sum_sq_sub_le_two_mul_sum_mul_log`: the same bound for `∑ i, (p i - q i) ^ 2`.

## Fidelity

* Source claim (Hutter, inequality (4)): `a ≤ √(2 d)`, for probability vectors `y` and `z`
  ("`y_i ≥ 0`, `z_i ≥ 0`, `∑ y_i = ∑ z_i = 1`"). Proved as
  `sq_sum_abs_sub_le_two_mul_sum_mul_log` in the squared form `a ^ 2 ≤ 2 d`, and for the wider
  class `∑ z ≤ 1` (the source's case is `hq1` with equality). The hypothesis
  `0 < p i → 0 < q i` is the finiteness of `d`: with real
  logarithms `log (p i / 0) = 0`, so without it the right-hand side is not the relative entropy.
* Negative test: that hypothesis is needed for the formula as written. The closing `example`
  takes `p = (1, 0)` and `q = (0, 1)`: the left side is `4` and the right side is `0`.
* Non-vacuity and sharpness of the form: the closing `example` evaluates both sides at
  `p = q`, where the inequality is `0 ≤ 0`.

## References

* M. Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, IEEE Trans. Inform.
  Theory 49 (2003) 2061–2067, arXiv:cs/0301014, inequalities (3)–(4).
* The two-block reduction is the textbook proof of Pinsker's inequality (Cover and Thomas,
  *Elements of Information Theory*, Lemma 12.6.1 in the edition Hutter cites; not consulted).
-/

namespace SOA.Solomonoff

open Real Finset

/-! ### Binary Pinsker -/

/-- The Pinsker gap `KL((y, 1-y) ‖ (t, 1-t)) - 2 (y - t)²`, written so that it is differentiable
in `t` on `(0, 1)` for every `y`. -/
private noncomputable def pinskerGap (y t : ℝ) : ℝ :=
  y * log y - y * log t + (1 - y) * log (1 - y) - (1 - y) * log (1 - t) - 2 * (y - t) ^ 2

private theorem hasDerivAt_pinskerGap (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (pinskerGap y) ((t - y) * (2 * t - 1) ^ 2 / (t * (1 - t))) t := by
  have h1 := (hasDerivAt_log ht0.ne').const_mul y
  have h2 := (((hasDerivAt_id' t).const_sub 1).log (by linarith)).const_mul (1 - y)
  have h3 := (((hasDerivAt_id' t).const_sub y).pow 2).const_mul 2
  have := ((((hasDerivAt_const t (y * log y)).sub h1).add
    (hasDerivAt_const t ((1 - y) * log (1 - y)))).sub h2).sub h3
  refine this.congr_deriv ?_
  have h4 : (1 - t) ≠ 0 := by linarith
  field_simp
  ring

private theorem continuousOn_pinskerGap {y a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (pinskerGap y) (Set.Icc a b) := fun _ ht =>
  (hasDerivAt_pinskerGap y (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousAt.continuousWithinAt

private theorem pinskerGap_zero : pinskerGap 0 = fun t => -log (1 - t) - 2 * t ^ 2 := by
  funext t
  simp only [pinskerGap, zero_mul, sub_zero, log_one, mul_zero, one_mul, zero_sub, even_two,
    Even.neg_pow]
  ring

private theorem pinskerGap_one : pinskerGap 1 = fun t => -log t - 2 * (1 - t) ^ 2 := by
  funext t
  simp only [pinskerGap, log_one, mul_zero, one_mul, sub_self, zero_mul, sub_zero]
  ring

/-- **Binary Pinsker inequality.** -/
theorem two_mul_sq_le_binaryKL {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 < z)
    (hz1 : z < 1) :
    2 * (y - z) ^ 2 ≤ y * log (y / z) + (1 - y) * log ((1 - y) / (1 - z)) := by
  have hFy : pinskerGap y y = 0 := by simp only [pinskerGap]; ring
  have hFz : y * log (y / z) + (1 - y) * log ((1 - y) / (1 - z)) - 2 * (y - z) ^ 2 =
      pinskerGap y z := by
    simp only [pinskerGap]
    rcases hy0.eq_or_lt with rfl | hy
    · simp only [zero_mul, sub_zero, log_one, mul_zero, one_mul, one_div, log_inv]
      ring
    rcases hy1.eq_or_lt with rfl | hy'
    · simp only [sub_self, zero_mul, one_mul, log_one, one_div, log_inv, mul_zero]
      ring
    rw [log_div hy.ne' hz0.ne', log_div (by linarith) (by linarith)]
    ring
  have hd : ∀ t, 0 < t → t < 1 →
      deriv (pinskerGap y) t = (t - y) * (2 * t - 1) ^ 2 / (t * (1 - t)) :=
    fun t ht0 ht1 => (hasDerivAt_pinskerGap y ht0 ht1).deriv
  have hdiff : ∀ a b, 0 < a → b < 1 → DifferentiableOn ℝ (pinskerGap y) (interior (Set.Icc a b)) :=
    fun a b ha hb t ht => by
      rw [interior_Icc] at ht
      exact (hasDerivAt_pinskerGap y (ha.trans ht.1) (ht.2.trans hb)).differentiableAt
        |>.differentiableWithinAt
  rw [← sub_nonneg, hFz, ← hFy]
  rcases le_or_gt y z with hyz | hzy
  · -- the gap increases on `[y, z]`
    have hnonneg : ∀ t ∈ interior (Set.Icc y z), 0 ≤ deriv (pinskerGap y) t := fun t ht => by
      rw [interior_Icc] at ht
      have h3 : 0 < t := lt_of_le_of_lt hy0 ht.1
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ t - y := by linarith [ht.1]
      rw [hd t h3 (ht.2.trans hz1)]
      exact div_nonneg (mul_nonneg h2 (sq_nonneg _)) (mul_pos h3 h1).le
    rcases hy0.eq_or_lt with rfl | hy
    · have hcont : ContinuousOn (pinskerGap 0) (Set.Icc 0 z) := by
        rw [pinskerGap_zero]
        have hlog : ContinuousOn (fun t : ℝ => log (1 - t)) (Set.Icc 0 z) :=
          ContinuousOn.log (f := fun t => 1 - t) (continuousOn_const.sub continuousOn_id)
            fun t ht => by linarith [ht.2]
        exact hlog.neg.sub (continuousOn_const.mul (continuousOn_id.pow 2))
      have hdiff0 : DifferentiableOn ℝ (pinskerGap 0) (interior (Set.Icc 0 z)) := fun t ht => by
        rw [interior_Icc] at ht
        exact (hasDerivAt_pinskerGap 0 ht.1 (ht.2.trans hz1)).differentiableAt
          |>.differentiableWithinAt
      exact monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont hdiff0 hnonneg
        ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0.le
    · exact monotoneOn_of_deriv_nonneg (convex_Icc y z) (continuousOn_pinskerGap hy hz1)
        (hdiff y z hy hz1) hnonneg ⟨le_rfl, hyz⟩ ⟨hyz, le_rfl⟩ hyz
  · -- the gap decreases on `[z, y]`
    have hnonpos : ∀ t ∈ interior (Set.Icc z y), deriv (pinskerGap y) t ≤ 0 := fun t ht => by
      rw [interior_Icc] at ht
      have h3 : 0 < t := hz0.trans ht.1
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : t - y ≤ 0 := by linarith [ht.2]
      rw [hd t h3 (by linarith [ht.2])]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _))
        (mul_pos h3 h1).le
    rcases hy1.eq_or_lt with rfl | hy
    · have hcont : ContinuousOn (pinskerGap 1) (Set.Icc z 1) := by
        rw [pinskerGap_one]
        have hlog : ContinuousOn (fun t : ℝ => log t) (Set.Icc z 1) :=
          ContinuousOn.log (f := fun t => t) continuousOn_id fun t ht => by linarith [ht.1]
        exact hlog.neg.sub (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
      have hdiff1 : DifferentiableOn ℝ (pinskerGap 1) (interior (Set.Icc z 1)) := fun t ht => by
        rw [interior_Icc] at ht
        exact (hasDerivAt_pinskerGap 1 (hz0.trans ht.1) ht.2).differentiableAt
          |>.differentiableWithinAt
      exact antitoneOn_of_deriv_nonpos (convex_Icc z 1) hcont hdiff1 hnonpos
        ⟨le_rfl, hz1.le⟩ ⟨hz1.le, le_rfl⟩ hz1.le
    · exact antitoneOn_of_deriv_nonpos (convex_Icc z y) (continuousOn_pinskerGap hz0 hy)
        (hdiff z y hz0 hy) hnonpos ⟨le_rfl, hzy.le⟩ ⟨hzy.le, le_rfl⟩ hzy.le

/-- Binary Pinsker against a subprobability `(z₀, z₁)`, `z₀ + z₁ ≤ 1`: the relative entropy of
`(y₀, y₁)` (a probability) is at least `2 (y₀ - z₀)²`. Every `y_b > 0` needs `z_b > 0`. -/
theorem two_mul_sq_le_kl_sub {y₀ y₁ z₀ z₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy : y₀ + y₁ = 1)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz : z₀ + z₁ ≤ 1) (h₀ : 0 < y₀ → 0 < z₀)
    (h₁ : 0 < y₁ → 0 < z₁) :
    2 * (y₀ - z₀) ^ 2 ≤ y₀ * log (y₀ / z₀) + y₁ * log (y₁ / z₁) := by
  rcases hz₀.eq_or_lt with rfl | hz₀'
  · -- `z₀ = 0` forces `y₀ = 0`
    have hy₀0 : y₀ = 0 := by
      by_contra hne
      exact (h₀ (lt_of_le_of_ne hy₀ (Ne.symm hne))).false
    subst hy₀0
    have hy₁1 : y₁ = 1 := by linarith
    subst hy₁1
    have : 0 ≤ log (1 / z₁) := log_nonneg (by
      rw [le_div_iff₀ (h₁ one_pos)]
      linarith)
    simpa using this
  rcases (show z₀ ≤ 1 by linarith).eq_or_lt with rfl | hz₀1
  · -- `z₀ = 1` forces `z₁ = 0`, hence `y₁ = 0`, `y₀ = 1`
    have hz₁0 : z₁ = 0 := by linarith
    subst hz₁0
    have hy₁0 : y₁ = 0 := by
      by_contra hne
      exact (h₁ (lt_of_le_of_ne hy₁ (Ne.symm hne))).false
    subst hy₁0
    have hy₀1 : y₀ = 1 := by linarith
    subst hy₀1
    simp
  have key := two_mul_sq_le_binaryKL hy₀ (by linarith) hz₀' hz₀1
  have hy₁eq : y₁ = 1 - y₀ := by linarith
  have hstep : (1 - y₀) * log ((1 - y₀) / (1 - z₀)) ≤ y₁ * log (y₁ / z₁) := by
    rw [hy₁eq]
    rcases (show 0 ≤ 1 - y₀ by linarith).eq_or_lt with h | h
    · rw [← h]
      simp
    · have hz₁' : 0 < z₁ := h₁ (by linarith)
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos h (by linarith)) ?_) h.le
      exact div_le_div_of_nonneg_left h.le hz₁' (by linarith)
  linarith

/-! ### The log-sum inequality and Pinsker on a finite type -/

variable {ι : Type*}

theorem sum_pos_of_sum_pos {s : Finset ι} {p q : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, 0 < p i → 0 < q i) (h : 0 < ∑ i ∈ s, p i) :
    0 < ∑ i ∈ s, q i := by
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ s, 0 < p i := by
    by_contra hcon
    push Not at hcon
    exact absurd h (not_lt.2 (Finset.sum_nonpos hcon))
  exact Finset.sum_pos' hq ⟨i, hi, hpq i hi hpi⟩

/-- **The log-sum inequality.** -/
theorem sum_mul_log_div_le_sum {s : Finset ι} {p q : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, p i) * log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  rcases (Finset.sum_nonneg hp).eq_or_lt with ha | ha
  · have hzero : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).1 ha.symm
    rw [← ha, zero_mul, Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]]
  have hb : 0 < ∑ i ∈ s, q i := sum_pos_of_sum_pos hq hpq ha
  set a := ∑ i ∈ s, p i with ha_def
  set b := ∑ i ∈ s, q i with hb_def
  have key : ∀ i ∈ s, p i * log (a / b) + (p i - q i * (a / b)) ≤ p i * log (p i / q i) := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul, zero_add, zero_sub, neg_nonpos]
      exact mul_nonneg (hq i hi) (div_pos ha hb).le
    · have hqi := hpq i hi hpos
      have hab : 0 < a / b := div_pos ha hb
      have ht : 0 < q i * (a / b) / p i := div_pos (mul_pos hqi hab) hpos
      have hlog := Real.log_le_sub_one_of_pos ht
      rw [Real.log_div (mul_pos hqi hab).ne' hpos.ne', Real.log_mul hqi.ne' hab.ne'] at hlog
      rw [Real.log_div hpos.ne' hqi.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : p i * (q i * (a / b) / p i - 1) = q i * (a / b) - p i := by
        field_simp
      rw [hcancel] at hmul
      linarith
  have hcancel : b * (a / b) = a := mul_div_cancel₀ a hb.ne'
  calc a * log (a / b) = ∑ i ∈ s, (p i * log (a / b) + (p i - q i * (a / b))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← ha_def, ← hb_def, hcancel, sub_self, add_zero]
    _ ≤ ∑ i ∈ s, p i * log (p i / q i) := Finset.sum_le_sum key

/-- **Gibbs' inequality**: the relative entropy of `p` from a reference `q` of total mass at most
that of `p` is nonnegative. -/
theorem sum_mul_log_div_nonneg {s : Finset ι} {p q : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpq : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hle : ∑ i ∈ s, q i ≤ ∑ i ∈ s, p i) : 0 ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  refine le_trans ?_ (sum_mul_log_div_le_sum hp hq hpq)
  rcases (Finset.sum_nonneg hp).eq_or_lt with ha | ha
  · rw [← ha, zero_mul]
  · have hb := sum_pos_of_sum_pos hq hpq ha
    exact mul_nonneg ha.le (Real.log_nonneg ((one_le_div hb).2 hle))

/-- **Pinsker's inequality** on a finite type, against a subprobability reference: for a
probability vector `p` and `q ≥ 0` with `∑ q ≤ 1` and `q i > 0` wherever `p i > 0`,
`(∑ i, |p i - q i|) ^ 2 ≤ 2 * ∑ i, p i * log (p i / q i)`. -/
theorem sq_sum_abs_sub_le_two_mul_sum_mul_log [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1)
    (hpq : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * ∑ i, p i * log (p i / q i) := by
  classical
  set A : Finset ι := univ.filter fun i => q i ≤ p i with hA
  set B : Finset ι := univ.filter fun i => ¬q i ≤ p i with hB
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ A, f i + ∑ i ∈ B, f i = ∑ i, f i := fun f =>
    Finset.sum_filter_add_sum_filter_not univ _ f
  set P := ∑ i ∈ A, p i with hP
  set Q := ∑ i ∈ A, q i with hQ
  set P' := ∑ i ∈ B, p i with hP'
  set Q' := ∑ i ∈ B, q i with hQ'
  have hPP : P + P' = 1 := (hsplit p).trans hp1
  have hQQ : Q + Q' ≤ 1 := (hsplit q).le.trans hq1
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => hp i
  have hP'0 : 0 ≤ P' := Finset.sum_nonneg fun i _ => hp i
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => hq i
  have hQ'0 : 0 ≤ Q' := Finset.sum_nonneg fun i _ => hq i
  have hQP : Q ≤ P := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
  have hPQ' : P' ≤ Q' := Finset.sum_le_sum fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le
  have habs : ∑ i, |p i - q i| = (P - Q) + (Q' - P') := by
    rw [← hsplit fun i => |p i - q i|, hP, hQ, hP', hQ', ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i hi =>
        abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hi).2)
    · exact Finset.sum_congr rfl fun i hi => by
        rw [abs_of_neg (sub_neg.2 (not_le.1 (Finset.mem_filter.1 hi).2)), neg_sub]
  have hbin : 2 * (P - Q) ^ 2 ≤ P * log (P / Q) + P' * log (P' / Q') :=
    two_mul_sq_le_kl_sub hP0 hP'0 hPP hQ0 hQ'0 hQQ
      (sum_pos_of_sum_pos (fun i _ => hq i) fun i _ => hpq i)
      (sum_pos_of_sum_pos (fun i _ => hq i) fun i _ => hpq i)
  have hlsA := sum_mul_log_div_le_sum (s := A) (fun i _ => hp i) (fun i _ => hq i)
    fun i _ => hpq i
  have hlsB := sum_mul_log_div_le_sum (s := B) (fun i _ => hp i) (fun i _ => hq i)
    fun i _ => hpq i
  have hkl := hsplit fun i => p i * log (p i / q i)
  have hle : ∑ i, |p i - q i| ≤ 2 * (P - Q) := by rw [habs]; linarith
  have h0 : 0 ≤ ∑ i, |p i - q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc (∑ i, |p i - q i|) ^ 2 ≤ (2 * (P - Q)) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = 2 * (2 * (P - Q) ^ 2) := by ring
    _ ≤ 2 * (P * log (P / Q) + P' * log (P' / Q')) := by gcongr
    _ ≤ 2 * ∑ i, p i * log (p i / q i) := by rw [← hkl]; gcongr

/-- Pinsker's inequality for the squared Euclidean distance. -/
theorem sum_sq_sub_le_two_mul_sum_mul_log [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1)
    (hpq : ∀ i, 0 < p i → 0 < q i) :
    ∑ i, (p i - q i) ^ 2 ≤ 2 * ∑ i, p i * log (p i / q i) := by
  refine le_trans ?_ (sq_sum_abs_sub_le_two_mul_sum_mul_log hp hp1 hq hq1 hpq)
  calc ∑ i, (p i - q i) ^ 2 = ∑ i, |p i - q i| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ i, |p i - q i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-! ### Instances -/

/-- At `p = q` both sides of Pinsker's inequality vanish. -/
example : (∑ _i : Bool, |(2⁻¹ : ℝ) - 2⁻¹|) ^ 2 = 0 ∧
    2 * ∑ _i : Bool, (2⁻¹ : ℝ) * log (2⁻¹ / 2⁻¹) = 0 := by
  simp

/-- Negative test: without `0 < p i → 0 < q i` the formula fails, because `log (1 / 0) = 0` in
`ℝ`. For `p = (1, 0)` and `q = (0, 1)` the left side is `4` and the right side is `0`. -/
example : ¬((∑ i : Bool, |(bif i then (1 : ℝ) else 0) - (bif i then 0 else 1)|) ^ 2 ≤
    2 * ∑ i : Bool, (bif i then (1 : ℝ) else 0) *
      log ((bif i then (1 : ℝ) else 0) / (bif i then 0 else 1))) := by
  simp

end SOA.Solomonoff

#print axioms SOA.Solomonoff.sum_mul_log_div_le_sum
#print axioms SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log
