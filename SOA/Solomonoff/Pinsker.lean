import SOA.Solomonoff.Convergence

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
`SOA.Solomonoff.Convergence` proves the two-point case
(`two_mul_sq_le_kl_sub`); the general case reduces to it by the log-sum inequality, applied to the
two blocks `{i | q i ≤ p i}` and its complement.

## Main results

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
