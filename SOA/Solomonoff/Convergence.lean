import SOA.Solomonoff.Universal

/-!
# Solomonoff's convergence theorem (binary alphabet)

If a semimeasure `ν` dominates a probability measure `μ` on binary sequences, `c * μ x ≤ ν x`
for all `x`, then `ν`'s predictions converge to `μ`'s in mean square, with a total error budget
that depends only on `c`:

  `Σ_{t < n} E_μ[(μ(0 | x_{<t}) - ν(0 | x_{<t}))²] ≤ log(1/c) / 2`  for every `n`.

For `ν = M U` with `U` universal and `μ = M T` a measure computed by a machine `T` that `U`
simulates after a `K`-bit prefix, `c = 2⁻¹ ^ K` and the bound is `K * log 2 / 2`
(Solomonoff 1978; Hutter 2005, *Universal Artificial Intelligence*, §3.2).

The proof: the expected log-likelihood ratio `D_n = E_μ[log(μ(x_{<n}) / ν(x_{<n}))]` is at most
`log(1/c)` by dominance, it is nonnegative at `n = 0`, and by the chain rule it grows at step `t`
by the expected one-step relative entropy, which is at least twice the squared prediction error
by the binary Pinsker inequality (`two_mul_sq_le_binaryKL`), extended to subprobability
predictions (`two_mul_sq_le_kl_sub`).

## Main definitions

* `IsBitMeasure μ`, `IsBitSemimeasure ν`: (semi)measures on finite bit strings.
* `condFalse ν x`: the predicted probability that `false` follows `x`.
* `expectedSqError μ ν t`: `E_μ[(condFalse μ x - condFalse ν x)²]` over the length-`t` prefixes.

## Main results

* `two_mul_sq_le_binaryKL`: binary Pinsker inequality.
* `sum_expectedSqError_le`: the convergence bound for any dominated pair.
* `sum_expectedSqError_M_le`: the bound `K * log 2 / 2` for `M U` against a machine-computed
  measure `M T` when `U` simulates `T` after `K` bits.
* `isBitMeasure_M_copy`: the copying machine computes the uniform measure, an instance.
-/

open MeasureTheory Real
open scoped ENNReal

namespace SOA.Solomonoff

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

/-! ### Bit (semi)measures -/

/-- A probability measure on binary sequences, given by its values on cylinders. -/
structure IsBitMeasure (μ : List Bool → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  nil : μ [] = 1
  additive : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x

/-- A semimeasure on binary sequences. -/
structure IsBitSemimeasure (ν : List Bool → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  nil_le : ν [] ≤ 1
  superadditive : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x

/-- The predicted probability that `false` follows `x`. -/
noncomputable def condFalse (ν : List Bool → ℝ) (x : List Bool) : ℝ := ν (x ++ [false]) / ν x

/-- The set of bit words of length `t`. -/
def wordsOfLength (t : ℕ) : Finset (List Bool) := (bitWords t).toFinset

@[simp] theorem mem_wordsOfLength {t : ℕ} {x : List Bool} : x ∈ wordsOfLength t ↔ x.length = t := by
  simp [wordsOfLength]

/-- The `μ`-expected squared difference of the two predictions at step `t`. -/
noncomputable def expectedSqError (μ ν : List Bool → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength t, μ x * (condFalse μ x - condFalse ν x) ^ 2

/-- Expected log-likelihood ratio of `μ` against `ν` on the first `n` bits. -/
noncomputable def logRatio (μ ν : List Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength n, μ x * log (μ x / ν x)

/-! ### Sums over words -/

private theorem sum_flatMap_append (f : List Bool → ℝ) (l : List (List Bool)) :
    ((l.flatMap fun w => [w ++ [false], w ++ [true]]).map f).sum =
      (l.map fun w => f (w ++ [false]) + f (w ++ [true])).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero]

/-- A sum over words of length `n + 1` is a sum over words of length `n` and the next bit. -/
theorem sum_wordsOfLength_succ (f : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ wordsOfLength (n + 1), f x =
      ∑ w ∈ wordsOfLength n, (f (w ++ [false]) + f (w ++ [true])) := by
  set L := (bitWords n).flatMap fun w => [w ++ [false], w ++ [true]]
  have hL : L.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun w _ => by simp, (nodup_bitWords n).imp fun {a b} hab => ?_⟩
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hperm : List.Perm (bitWords (n + 1)) L := by
    refine (List.perm_ext_iff_of_nodup (nodup_bitWords _) hL).2 fun w => ?_
    simp only [mem_bitWords, L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hw
      have hne : w ≠ [] := by
        rintro rfl
        simp at hw
      refine ⟨w.dropLast, by simp [hw], ?_⟩
      rw [← List.dropLast_append_getLast hne]
      cases w.getLast hne <;> simp
    · rintro ⟨a, ha, rfl | rfl⟩ <;> simp [ha]
  rw [wordsOfLength, wordsOfLength, List.sum_toFinset _ (nodup_bitWords _),
    List.sum_toFinset _ (nodup_bitWords _), (hperm.map f).sum_eq, sum_flatMap_append]

theorem sum_wordsOfLength_measure {μ : List Bool → ℝ} (hμ : IsBitMeasure μ) (n : ℕ) :
    ∑ x ∈ wordsOfLength n, μ x = 1 := by
  induction n with
  | zero => simp [wordsOfLength, bitWords, hμ.nil]
  | succ n ih =>
    rw [sum_wordsOfLength_succ]
    simpa only [hμ.additive] using ih

/-! ### The convergence theorem -/

/-- One step of the chain rule, with Pinsker: at a word of `μ`-mass `m₀ + m₁` and `ν`-mass
`v ≥ v₀ + v₁`. -/
theorem kl_step {m₀ m₁ v₀ v₁ v : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hv₀ : 0 ≤ v₀)
    (hv₁ : 0 ≤ v₁) (hv : v₀ + v₁ ≤ v) (h₀ : 0 < m₀ → 0 < v₀) (h₁ : 0 < m₁ → 0 < v₁)
    (hpos : 0 < m₀ + m₁ → 0 < v) :
    (m₀ + m₁) * log ((m₀ + m₁) / v) + (m₀ + m₁) * (2 * (m₀ / (m₀ + m₁) - v₀ / v) ^ 2) ≤
      m₀ * log (m₀ / v₀) + m₁ * log (m₁ / v₁) := by
  rcases (show 0 ≤ m₀ + m₁ by positivity).eq_or_lt with hm | hm
  · have e₀ : m₀ = 0 := by linarith
    have e₁ : m₁ = 0 := by linarith
    subst e₀ e₁
    simp
  have hvpos := hpos hm
  have hpin := two_mul_sq_le_kl_sub (y₀ := m₀ / (m₀ + m₁)) (y₁ := m₁ / (m₀ + m₁))
    (z₀ := v₀ / v) (z₁ := v₁ / v)
    (div_nonneg hm₀ hm.le) (div_nonneg hm₁ hm.le) (by rw [← add_div, div_self hm.ne'])
    (div_nonneg hv₀ hvpos.le) (div_nonneg hv₁ hvpos.le)
    (by rw [← add_div, div_le_one hvpos]; exact hv)
    (fun h => div_pos (h₀ (by simpa [div_pos_iff_of_pos_right hm] using h)) hvpos)
    (fun h => div_pos (h₁ (by simpa [div_pos_iff_of_pos_right hm] using h)) hvpos)
  -- `m_b log(m_b / v_b) = m_b log (m / v) + m y_b log (y_b / z_b)`
  have hterm : ∀ {mb vb : ℝ}, 0 ≤ mb → (0 < mb → 0 < vb) →
      mb * log (mb / vb) = mb * log ((m₀ + m₁) / v) +
        (m₀ + m₁) * (mb / (m₀ + m₁) * log (mb / (m₀ + m₁) / (vb / v))) := by
    intro mb vb hmb hvb
    rcases hmb.eq_or_lt with rfl | hmb'
    · simp
    have hvb' := hvb hmb'
    rw [show mb / (m₀ + m₁) / (vb / v) = (mb / vb) / ((m₀ + m₁) / v) by field_simp,
      log_div (div_pos hmb' hvb').ne' (div_pos hm hvpos).ne']
    field_simp
    ring
  rw [hterm hm₀ h₀, hterm hm₁ h₁]
  have := mul_le_mul_of_nonneg_left hpin hm.le
  nlinarith [this]

theorem logRatio_succ_ge {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (t : ℕ) :
    logRatio μ ν t + 2 * expectedSqError μ ν t ≤ logRatio μ ν (t + 1) := by
  have hpos : ∀ x, 0 < μ x → 0 < ν x := fun x hx => (mul_pos hc hx).trans_le (hdom x)
  rw [logRatio, logRatio, expectedSqError, sum_wordsOfLength_succ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := kl_step (hμ.nonneg (x ++ [false])) (hμ.nonneg (x ++ [true]))
    (hν.nonneg (x ++ [false])) (hν.nonneg (x ++ [true])) (hν.superadditive x)
    (hpos _) (hpos _) (by rw [hμ.additive]; exact hpos x)
  rw [hμ.additive] at h
  simp only [condFalse]
  linarith

theorem logRatio_le {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ) {c : ℝ} (hc : 0 < c)
    (hdom : ∀ x, c * μ x ≤ ν x) (n : ℕ) : logRatio μ ν n ≤ log (1 / c) := by
  calc logRatio μ ν n ≤ ∑ x ∈ wordsOfLength n, μ x * log (1 / c) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases (hμ.nonneg x).eq_or_lt with h | h
        · rw [← h]
          simp
        have hν : 0 < ν x := (mul_pos hc h).trans_le (hdom x)
        refine mul_le_mul_of_nonneg_left (log_le_log (div_pos h hν) ?_) h.le
        rw [div_le_div_iff₀ hν hc]
        linarith [hdom x]
    _ = log (1 / c) := by rw [← Finset.sum_mul, sum_wordsOfLength_measure hμ, one_mul]

theorem logRatio_zero_nonneg {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    0 ≤ logRatio μ ν 0 := by
  have h0 : 0 < ν [] := by
    have := hdom []
    rw [hμ.nil, mul_one] at this
    exact hc.trans_le this
  have : wordsOfLength 0 = {[]} := rfl
  rw [logRatio, this, Finset.sum_singleton, hμ.nil, one_mul]
  exact log_nonneg (by rw [le_div_iff₀ h0]; linarith [hν.nil_le])

/-- **Solomonoff's convergence theorem** (binary, finite-horizon form). If the semimeasure `ν`
dominates the measure `μ` with constant `c > 0`, the expected squared prediction errors summed
over any horizon are at most `log(1/c) / 2`. -/
theorem sum_expectedSqError_le {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (n : ℕ) :
    ∑ t ∈ Finset.range n, expectedSqError μ ν t ≤ log (1 / c) / 2 := by
  have h : ∀ n, logRatio μ ν 0 + 2 * ∑ t ∈ Finset.range n, expectedSqError μ ν t ≤
      logRatio μ ν n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [logRatio_succ_ge hμ hν hc hdom n]
  linarith [h n, logRatio_le hμ hc hdom n, logRatio_zero_nonneg hμ hν hc hdom]

/-! ### Instantiation for `M` -/

theorem isBitSemimeasure_M (U : MonoMachine Bool) : IsBitSemimeasure fun x => (M U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := by simp
  superadditive x := by
    have h := sum_M_append_singleton_le U x {false, true}
    rw [Finset.sum_pair (by decide)] at h
    have hf : ∀ y, M U y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U y)
    rw [← ENNReal.toReal_add (hf _) (hf _)]
    exact ENNReal.toReal_mono (hf _) h

/-- **Convergence for `M`.** If `U` simulates `T` after a `K`-bit prefix and `T` computes a
probability measure (`M T` is additive), then `M U` predicts `M T`'s next bit with expected
squared errors summing to at most `K * log 2 / 2`, over every horizon. -/
theorem sum_expectedSqError_M_le {U T : MonoMachine Bool} {w : List Bool} (hs : Simulates U T w)
    (hT : IsBitMeasure fun x => (M T x).toReal) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        expectedSqError (fun x => (M T x).toReal) (fun x => (M U x).toReal) t ≤
      w.length * log 2 / 2 := by
  have hc : (0 : ℝ) < 2⁻¹ ^ w.length := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ w.length * (M T x).toReal ≤ (M U x).toReal := fun x => by
    have h := hs.dominates x
    have hf : M U x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U x)
    have := ENNReal.toReal_mono hf h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have := sum_expectedSqError_le hT (isBitSemimeasure_M U) hc hdom n
  rwa [one_div, inv_pow, inv_inv, log_pow] at this

/-! ### An instance: the copying machine computes the uniform measure -/

/-- The machine that copies its input to its output. -/
def copyMachine : MonoMachine Bool where
  run p := p
  mono _ _ h := h
  comp := Computable.id

theorem M_copyMachine (x : List Bool) : M copyMachine x = 2⁻¹ ^ x.length := by
  have : Produces copyMachine x = {ω | ω.take x.length = x} := by
    ext ω
    constructor
    · rintro ⟨n, hn⟩
      have hl : x.length ≤ n := by simpa [copyMachine] using hn.length_le
      exact (Tape.prefix_take_iff hl).1 hn
    · intro h
      refine ⟨x.length, ?_⟩
      change x <+: ω.take x.length
      rw [h]
  rw [M, this, tapeMeasure_take_eq rfl]

theorem isBitMeasure_M_copy : IsBitMeasure fun x => (M copyMachine x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp
  additive x := by
    rw [M_copyMachine, M_copyMachine, M_copyMachine]
    simp only [List.length_append, List.length_singleton, pow_succ, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring

/-- The convergence theorem is not vacuous: a universal machine's predictions of fair coin flips
have summed expected squared error bounded by a constant. -/
theorem exists_bound_universal_copy :
    ∃ K : ℕ, ∀ n, ∑ t ∈ Finset.range n,
        expectedSqError (fun x => (M copyMachine x).toReal)
          (fun x => (M (universalMachine Bool) x).toReal) t ≤ K * log 2 / 2 := by
  obtain ⟨w, hw⟩ := universalMachine_universal Bool copyMachine
  exact ⟨w.length, sum_expectedSqError_M_le hw isBitMeasure_M_copy⟩

end SOA.Solomonoff
