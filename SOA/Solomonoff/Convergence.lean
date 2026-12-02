import SOA.Solomonoff.Pinsker
import SOA.Solomonoff.Universal

set_option autoImplicit false

/-!
# Solomonoff's convergence theorem, with a rate for `k`-step prediction

Let `μ` be a probability measure on sequences over a finite alphabet `α`, given by its values on
cylinders (`IsSeqMeasure`), and `ν` a semimeasure (`IsSeqSemimeasure`) that dominates it:
`c * μ x ≤ ν x`. Solomonoff's theorem (Solomonoff 1978; Hutter 2005, *Universal Artificial
Intelligence*, §3.2) bounds the summed expected error of `ν`'s predictions of the *next symbol*.
This file bounds the error of its predictions of the *next `k` symbols*, and recovers the binary
one-step theorem with its sharp constant as the case `k = 1`.

Write `D n = ∑_{|x| = n} μ x * log (μ x / ν x)` for the relative entropy on the first `n`
symbols (`relEntropy`) and `d_k(x)` for the relative entropy between the two conditional
distributions of the next `k` symbols after `x` (`blockKL`). The chain rule is the exact identity

  `E_μ [d_k (x_{<n})] = D (n + k) - D n`    (`expectedBlockKL_eq`),

so the sum over `n < N` telescopes in blocks:

  `∑_{n < N} E_μ [d_k (x_{<n})] = ∑_{j < k} (D (N + j) - D j) ≤ k * log (1 / c)`
  (`sum_expectedBlockKL_eq`, `sum_expectedBlockKL_le`).

Pinsker's inequality (`SOA.Solomonoff.Pinsker`) turns this into a bound on the `ℓ¹` distance
`blockL1Dist μ ν x k = ∑_{|z| = k} |μ(z | x) - ν(z | x)|` (twice the total variation distance when
`ν` is a measure):

  `∑_{n < N} E_μ [blockL1Dist(x_{<n}) ^ 2] ≤ 2 * k * log (1 / c)`   (`sum_expectedSqBlockDist_le`).

For the binary alphabet and `k = 1`, binary Pinsker against a subprobability
(`two_mul_sq_le_kl_sub`) gives the sharper one-step bound

  `Σ_{t < n} E_μ[(μ(0 | x_{<t}) - ν(0 | x_{<t}))²] ≤ log(1/c) / 2`   (`sum_expectedSqError_le`).

For `ν = M U` with `U` universal and `μ = M T` a measure computed by a machine `T` that `U`
simulates after a `K`-bit prefix, `c = 2⁻¹ ^ K`.

## Main definitions

* `words α n`: the finite set of words of length `n`.
* `IsSeqMeasure`, `IsSeqSemimeasure`: (semi)measures on `α`-sequences by their cylinder values.
  For `α = Bool`, `IsBitMeasure` and `IsBitSemimeasure` state the same with two-term
  additivity (`isSeqMeasure_iff_isBitMeasure`, `isSeqSemimeasure_iff_isBitSemimeasure`).
* `relEntropy`, `condProb`, `blockKL`, `blockL1Dist`, `expectedBlockKL`, `expectedSqBlockDist`.
* `condFalse`, `expectedSqError`: the binary one-step prediction and its expected squared error.

## Main results

* `expectedBlockKL_eq`: the **block chain rule** for relative entropy.
* `sum_expectedBlockKL_eq`, `sum_expectedBlockKL_le`.
* `sum_expectedSqBlockDist_le`: the **`k`-step convergence rate**.
* `sum_expectedSqError_le`: **Solomonoff's one-step theorem** for bits, with constant
  `log (1/c) / 2`.
* `sum_expectedSqBlockDist_M_le`: for monotone machines over a finite alphabet: if `U` simulates
  `T` after a `K`-bit prefix and `M T` is a measure, the bound is `2 * k * K * log 2`.
* `exists_sum_expectedBlockKL_eq`: the bound `k * log (1 / c)` on the relative entropies is
  attained, for every `k` and every `c ∈ (0, 1]`.
* `exists_le_sum_expectedSqBlockDist`: the summed squared distance can be as large as
  `k * (1 - c) ^ 2`, so no bound independent of `k` holds.

## Fidelity

* Sources. Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, gives for one
  step (`k = 1`) `∑_t E[d_t] = D_n ≤ ln w_μ⁻¹` and the entropy inequalities `s ≤ d`,
  `a ≤ √(2d)`. For several steps, Hutter, *On universal prediction and Bayesian confirmation*,
  §2 says only: "One can also show multi-step lookahead convergence
  `ξ(x_{t:n_t} | ω_{<t}) − μ(x_{t:n_t} | ω_{<t}) → 0` (even for unbounded horizon
  `1 ≤ n_t − t + 1 → ∞`)", referring to his 2004 book, which was not consulted. So the rate
  proved here is not a transcription of a quoted statement; it is the bound that the chain-rule
  argument gives, with the constants worked out, and `exists_sum_expectedBlockKL_eq` shows its
  dependence on `k` is exact for the relative entropies.
* What is assumed: `μ` is a measure, `ν` a semimeasure, and `c * μ x ≤ ν x` for all `x` with one
  `c > 0`. For a universal machine and a computable measure this is `Simulates.dominates` with
  `c = 2^{-K}`.
* What is excluded: unbounded horizons `k = k(n)` (the bound here grows linearly in `k`, and
  `exists_le_sum_expectedSqBlockDist` shows a sum over `n` cannot stay bounded uniformly in `k`);
  almost-sure statements; off-path conditionals (the expectation is over `μ`-histories only).
* Negative tests: `exists_le_sum_expectedSqBlockDist` (no `k`-free bound);
  `expectedSqBlockDist_constSeq_coinSeq` (domination cannot be dropped: the fair-coin measure is
  positive on every word, dominates the point mass on `true true …` with no constant, and its
  one-step predictions stay at expected squared distance `1` at every time, so the sum is
  unbounded); `expectedSqBlockDist_constSeq_of_ne` (the same for two point masses on different
  constant sequences; there `ν` vanishes on the `μ`-histories, so its conditionals are `0 / 0`,
  which is `0` in Lean: that instance tests the formula, not a prediction).
* Non-vacuity: `exists_bound_universal_copy_block` instantiates the theorem for the reference
  universal machine predicting fair coin flips (`isBitMeasure_M_copy`).

## References

* M. Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, IEEE Trans. Inform.
  Theory 49 (2003) 2061–2067, arXiv:cs/0301014 (Theorem 1 and inequalities (4), (8)).
* M. Hutter, *On universal prediction and Bayesian confirmation*, Theoret. Comput. Sci. 384
  (2007) 33–48, arXiv:0709.1516 (§2, the sentence quoted above).
-/

namespace SOA.Solomonoff

open Real Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ### Words of a given length -/

/-- The finite set of words of length `n` over a finite alphabet. -/
def words (α : Type) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ((words α n) ×ˢ (univ : Finset α)).image fun p => p.1 ++ [p.2]

@[simp] theorem words_zero : words α 0 = {[]} := rfl

@[simp] theorem mem_words {n : ℕ} {x : List α} : x ∈ words α n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [List.length_eq_zero_iff]
  | succ n ih =>
    simp only [words, mem_image, mem_product, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨u, a, hu, rfl⟩
      simp [ih.1 hu]
    · intro hx
      have hne : x ≠ [] := by
        rintro rfl
        simp at hx
      refine ⟨x.dropLast, x.getLast hne, ih.2 (by simp [hx]), List.dropLast_concat_getLast hne⟩

theorem words_one : words α 1 = Finset.univ.map
    ⟨fun p : α => [p], fun ⦃p q⦄ h => by simpa using h⟩ := by
  ext l
  simp only [mem_words, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hl
    rcases l with _ | ⟨p, _ | _⟩
    · simp at hl
    · exact ⟨p, rfl⟩
    · simp at hl
  · rintro ⟨p, rfl⟩; rfl

theorem card_words (n : ℕ) : (words α n).card = Fintype.card α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [words, Finset.card_image_of_injective, Finset.card_product, ih, Finset.card_univ,
      pow_succ]
    rintro ⟨u, a⟩ ⟨u', a'⟩ h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact Prod.ext h1 h2

/-- A sum over words of length `n + 1` is a sum over words of length `n` and the last letter. -/
theorem sum_words_succ {M : Type*} [AddCommMonoid M] (f : List α → M) (n : ℕ) :
    ∑ w ∈ words α (n + 1), f w = ∑ u ∈ words α n, ∑ a, f (u ++ [a]) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  rintro ⟨u, a⟩ - ⟨u', a'⟩ - h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  exact Prod.ext h1 h2

/-- A sum over words of length `n + k` is a sum over a word of length `n` followed by a word of
length `k`. -/
theorem sum_words_add {M : Type*} [AddCommMonoid M] (f : List α → M) (n k : ℕ) :
    ∑ w ∈ words α (n + k), f w = ∑ x ∈ words α n, ∑ z ∈ words α k, f (x ++ z) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, sum_words_succ, ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_words_succ fun z => f (x ++ z)]
    simp only [List.append_assoc]

/-! ### Measures and semimeasures on sequences -/

/-- A probability measure on sequences over `α`, given by its values on cylinders. -/
structure IsSeqMeasure (μ : List α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  nil : μ [] = 1
  additive : ∀ x, ∑ a, μ (x ++ [a]) = μ x

/-- A semimeasure on sequences over `α`. -/
structure IsSeqSemimeasure (ν : List α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  nil_le : ν [] ≤ 1
  superadditive : ∀ x, ∑ a, ν (x ++ [a]) ≤ ν x

theorem IsSeqMeasure.sum_words_append {μ : List α → ℝ} (hμ : IsSeqMeasure μ) (x : List α)
    (k : ℕ) : ∑ z ∈ words α k, μ (x ++ z) = μ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_words_succ fun z => μ (x ++ z), ← ih]
    exact Finset.sum_congr rfl fun u _ => by
      simp only [← List.append_assoc]
      exact hμ.additive (x ++ u)

theorem IsSeqMeasure.sum_words {μ : List α → ℝ} (hμ : IsSeqMeasure μ) (n : ℕ) :
    ∑ x ∈ words α n, μ x = 1 := by
  have := hμ.sum_words_append [] n
  simpa [hμ.nil] using this

theorem IsSeqSemimeasure.sum_words_append_le {ν : List α → ℝ} (hν : IsSeqSemimeasure ν)
    (x : List α) (k : ℕ) : ∑ z ∈ words α k, ν (x ++ z) ≤ ν x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_words_succ fun z => ν (x ++ z)]
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) ih
    simp only [← List.append_assoc]
    exact hν.superadditive (x ++ u)

theorem IsSeqSemimeasure.sum_words_le {ν : List α → ℝ} (hν : IsSeqSemimeasure ν) (n : ℕ) :
    ∑ x ∈ words α n, ν x ≤ 1 := by
  have := hν.sum_words_append_le [] n
  exact (by simpa using this : ∑ x ∈ words α n, ν x ≤ ν []).trans hν.nil_le

/-! ### Relative entropy and block distances -/

/-- The relative entropy of `μ` from `ν` on the first `n` symbols. -/
noncomputable def relEntropy (μ ν : List α → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ words α n, μ x * log (μ x / ν x)

/-- The conditional probability `ν(z | x) = ν (x ++ z) / ν x` that `z` follows `x`. -/
noncomputable def condProb (ν : List α → ℝ) (x z : List α) : ℝ := ν (x ++ z) / ν x

/-- The relative entropy between the predictions of `μ` and `ν` for the next `k` symbols after
the history `x`. -/
noncomputable def blockKL (μ ν : List α → ℝ) (x : List α) (k : ℕ) : ℝ :=
  ∑ z ∈ words α k, condProb μ x z * log (condProb μ x z / condProb ν x z)

/-- The `ℓ¹` distance between the predictions of `μ` and `ν` for the next `k` symbols after the
history `x`. -/
noncomputable def blockL1Dist (μ ν : List α → ℝ) (x : List α) (k : ℕ) : ℝ :=
  ∑ z ∈ words α k, |condProb μ x z - condProb ν x z|

/-- The `μ`-expected `k`-step relative entropy after `n` symbols. -/
noncomputable def expectedBlockKL (μ ν : List α → ℝ) (n k : ℕ) : ℝ :=
  ∑ x ∈ words α n, μ x * blockKL μ ν x k

/-- The `μ`-expected squared `k`-step `ℓ¹` distance after `n` symbols. -/
noncomputable def expectedSqBlockDist (μ ν : List α → ℝ) (n k : ℕ) : ℝ :=
  ∑ x ∈ words α n, μ x * blockL1Dist μ ν x k ^ 2

section ChainRule

variable {μ ν : List α → ℝ}

/-- The chain rule at one history. -/
theorem mul_blockKL (hμ : IsSeqMeasure μ) (hac : ∀ x, 0 < μ x → 0 < ν x) (x : List α) (k : ℕ) :
    μ x * blockKL μ ν x k =
      ∑ z ∈ words α k, μ (x ++ z) * log (μ (x ++ z) / ν (x ++ z)) - μ x * log (μ x / ν x) := by
  rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
  · have hz : ∀ z ∈ words α k, μ (x ++ z) = 0 := by
      have hsum := hμ.sum_words_append x k
      rw [← h0] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hμ.nonneg _).1 hsum
    rw [← h0, zero_mul, zero_mul, sub_zero,
      Finset.sum_eq_zero fun z hz' => by rw [hz z hz', zero_mul]]
  · have hνx := hac x hpos
    have hterm : ∀ z ∈ words α k,
        μ x * (condProb μ x z * log (condProb μ x z / condProb ν x z)) =
          μ (x ++ z) * log (μ (x ++ z) / ν (x ++ z)) - μ (x ++ z) * log (μ x / ν x) := by
      intro z _
      simp only [condProb]
      rcases (hμ.nonneg (x ++ z)).eq_or_lt with hz0 | hzpos
      · simp [← hz0]
      · have hνz := hac _ hzpos
        rw [Real.log_div (div_pos hzpos hpos).ne' (div_pos hνz hνx).ne',
          Real.log_div hzpos.ne' hpos.ne', Real.log_div hνz.ne' hνx.ne',
          Real.log_div hzpos.ne' hνz.ne', Real.log_div hpos.ne' hνx.ne']
        field_simp
        ring
    rw [blockKL, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hμ.sum_words_append]

/-- **The block chain rule for relative entropy.** The expected relative entropy between the
`k`-step predictions after `n` symbols is the increment of the relative entropy from `n` to
`n + k` symbols. -/
theorem expectedBlockKL_eq (hμ : IsSeqMeasure μ) (hac : ∀ x, 0 < μ x → 0 < ν x) (n k : ℕ) :
    expectedBlockKL μ ν n k = relEntropy μ ν (n + k) - relEntropy μ ν n := by
  rw [expectedBlockKL, relEntropy, relEntropy, sum_words_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => mul_blockKL hμ hac x k

omit [Fintype α] [DecidableEq α] in
/-- Telescoping in blocks of `k`. -/
theorem sum_range_sub_shift (D : ℕ → ℝ) (N k : ℕ) :
    ∑ n ∈ range N, (D (n + k) - D n) = ∑ j ∈ range k, (D (N + j) - D j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have htele : ∑ j ∈ range k, (D (N + (j + 1)) - D (N + j)) = D (N + k) - D N := by
      simpa using Finset.sum_range_sub (fun j => D (N + j)) k
    rw [Finset.sum_range_succ, ih, ← htele, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show N + 1 + j = N + (j + 1) by omega]
      ring

/-- **The summed `k`-step relative entropies telescope**: an exact identity. -/
theorem sum_expectedBlockKL_eq (hμ : IsSeqMeasure μ) (hac : ∀ x, 0 < μ x → 0 < ν x) (N k : ℕ) :
    ∑ n ∈ range N, expectedBlockKL μ ν n k =
      ∑ j ∈ range k, (relEntropy μ ν (N + j) - relEntropy μ ν j) := by
  simp only [expectedBlockKL_eq hμ hac]
  exact sum_range_sub_shift (relEntropy μ ν) N k

theorem relEntropy_nonneg (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    (hac : ∀ x, 0 < μ x → 0 < ν x) (n : ℕ) : 0 ≤ relEntropy μ ν n :=
  sum_mul_log_div_nonneg (fun x _ => hμ.nonneg x) (fun x _ => hν.nonneg x) (fun x _ => hac x)
    ((hν.sum_words_le n).trans (hμ.sum_words n).ge)

theorem relEntropy_le (hμ : IsSeqMeasure μ) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x)
    (n : ℕ) : relEntropy μ ν n ≤ log (1 / c) := by
  have hterm : ∀ x ∈ words α n, μ x * log (μ x / ν x) ≤ μ x * log (1 / c) := by
    intro x _
    rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hνx : 0 < ν x := (mul_pos hc hpos).trans_le (hdom x)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hpos hνx) ?_) hpos.le
      rw [div_le_div_iff₀ hνx hc, one_mul, mul_comm]
      exact hdom x
  calc relEntropy μ ν n ≤ ∑ x ∈ words α n, μ x * log (1 / c) := Finset.sum_le_sum hterm
    _ = log (1 / c) := by rw [← Finset.sum_mul, hμ.sum_words, one_mul]

omit [DecidableEq α] in
theorem pos_of_dominates (hμ : IsSeqMeasure μ) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x)
    (x : List α) (hx : 0 < μ x) : 0 < ν x :=
  have := hμ
  (mul_pos hc hx).trans_le (hdom x)

/-- **The summed expected `k`-step relative entropies are at most `k * log (1 / c)`.** -/
theorem sum_expectedBlockKL_le (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν) {c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (N k : ℕ) :
    ∑ n ∈ range N, expectedBlockKL μ ν n k ≤ k * log (1 / c) := by
  have hac := pos_of_dominates hμ hc hdom
  rw [sum_expectedBlockKL_eq hμ hac]
  calc ∑ j ∈ range k, (relEntropy μ ν (N + j) - relEntropy μ ν j)
      ≤ ∑ _j ∈ range k, log (1 / c) := Finset.sum_le_sum fun j _ => by
        linarith [relEntropy_le hμ hc hdom (N + j), relEntropy_nonneg hμ hν hac j]
    _ = k * log (1 / c) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

/-- Pinsker's inequality for the `k`-step predictions after a history of positive
`μ`-probability. -/
theorem sq_blockDist_le (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    (hac : ∀ x, 0 < μ x → 0 < ν x) {x : List α} (hx : 0 < μ x) (k : ℕ) :
    blockL1Dist μ ν x k ^ 2 ≤ 2 * blockKL μ ν x k := by
  have hνx := hac x hx
  have h := sq_sum_abs_sub_le_two_mul_sum_mul_log (ι := words α k)
    (p := fun z => condProb μ x z) (q := fun z => condProb ν x z)
    (fun z => div_nonneg (hμ.nonneg _) hx.le)
    (by
      rw [Finset.sum_coe_sort (words α k) fun z => condProb μ x z]
      simp only [condProb]
      rw [← Finset.sum_div, hμ.sum_words_append, div_self hx.ne'])
    (fun z => div_nonneg (hν.nonneg _) hνx.le)
    (by
      rw [Finset.sum_coe_sort (words α k) fun z => condProb ν x z]
      simp only [condProb]
      rw [← Finset.sum_div, div_le_one hνx]
      exact hν.sum_words_append_le x k)
    (fun z hz => by
      have hz' : 0 < μ (x ++ z) := by
        by_contra hcon
        have h0 : μ (x ++ z) = 0 := le_antisymm (not_lt.1 hcon) (hμ.nonneg _)
        simp [condProb, h0] at hz
      exact div_pos (hac _ hz') hνx)
  rw [Finset.sum_coe_sort (words α k) fun z => |condProb μ x z - condProb ν x z|,
    Finset.sum_coe_sort (words α k)
      fun z => condProb μ x z * log (condProb μ x z / condProb ν x z)] at h
  exact h

theorem expectedSqBlockDist_le (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    (hac : ∀ x, 0 < μ x → 0 < ν x) (n k : ℕ) :
    expectedSqBlockDist μ ν n k ≤ 2 * expectedBlockKL μ ν n k := by
  rw [expectedSqBlockDist, expectedBlockKL, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have := sq_blockDist_le hμ hν hac hpos k
    nlinarith

/-- **A convergence rate for `k`-step prediction.** If the semimeasure `ν` dominates the measure
`μ` with constant `c > 0`, then the `μ`-expected squared `ℓ¹` distances between the predictions
of `μ` and `ν` for the next `k` symbols, summed over any horizon, are at most
`2 * k * log (1 / c)`. -/
theorem sum_expectedSqBlockDist_le (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν) {c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (N k : ℕ) :
    ∑ n ∈ range N, expectedSqBlockDist μ ν n k ≤ 2 * k * log (1 / c) := by
  have hac := pos_of_dominates hμ hc hdom
  calc ∑ n ∈ range N, expectedSqBlockDist μ ν n k
      ≤ ∑ n ∈ range N, 2 * expectedBlockKL μ ν n k :=
        Finset.sum_le_sum fun n _ => expectedSqBlockDist_le hμ hν hac n k
    _ = 2 * ∑ n ∈ range N, expectedBlockKL μ ν n k := by rw [Finset.mul_sum]
    _ ≤ 2 * (k * log (1 / c)) := by
        gcongr
        exact sum_expectedBlockKL_le hμ hν hc hdom N k
    _ = 2 * k * log (1 / c) := by ring

end ChainRule

/-! ### Monotone machines over a finite alphabet -/

section Machines

variable [Primcodable α]

omit [DecidableEq α] in
theorem isSeqSemimeasure_M (U : MonoMachine α) : IsSeqSemimeasure fun x => (M U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := by simp
  superadditive x := by
    have h := sum_M_append_singleton_le U x univ
    have hf : ∀ y, M U y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U y)
    rw [← ENNReal.toReal_sum fun a _ => hf _]
    exact ENNReal.toReal_mono (hf _) h

/-- **`k`-step convergence for `M`.** If `U` simulates `T` after a `K`-bit prefix and `T`
computes a probability measure, then `M U` predicts the next `k` symbols of `M T` with expected
squared `ℓ¹` errors summing to at most `2 * k * K * log 2`, over every horizon. -/
theorem sum_expectedSqBlockDist_M_le {U T : MonoMachine α} {w : List Bool}
    (hs : Simulates U T w) (hT : IsSeqMeasure fun x => (M T x).toReal) (N k : ℕ) :
    ∑ n ∈ range N,
        expectedSqBlockDist (fun x => (M T x).toReal) (fun x => (M U x).toReal) n k ≤
      2 * k * (w.length * log 2) := by
  have hc : (0 : ℝ) < 2⁻¹ ^ w.length := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ w.length * (M T x).toReal ≤ (M U x).toReal := fun x => by
    have h := hs.dominates x
    have hf : M U x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U x)
    have := ENNReal.toReal_mono hf h
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have := sum_expectedSqBlockDist_le hT (isSeqSemimeasure_M U) hc hdom N k
  rwa [one_div, inv_pow, inv_inv, log_pow] at this

end Machines

/-! ### The binary alphabet: Solomonoff's one-step theorem with the sharp constant -/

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

theorem isSeqMeasure_iff_isBitMeasure {μ : List Bool → ℝ} : IsSeqMeasure μ ↔ IsBitMeasure μ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => by rw [← h3 x, Fintype.sum_bool, add_comm]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => by rw [← h3 x, Fintype.sum_bool, add_comm]⟩

theorem isSeqSemimeasure_iff_isBitSemimeasure {ν : List Bool → ℝ} :
    IsSeqSemimeasure ν ↔ IsBitSemimeasure ν := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => by have := h3 x; rwa [Fintype.sum_bool, add_comm] at this⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => by rw [Fintype.sum_bool, add_comm]; exact h3 x⟩

/-- A sum over bit words of length `n + 1` is a sum over words of length `n` and the next bit. -/
theorem sum_words_bool_succ (f : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ words Bool (n + 1), f x = ∑ w ∈ words Bool n, (f (w ++ [false]) + f (w ++ [true])) := by
  rw [sum_words_succ]
  exact Finset.sum_congr rfl fun w _ => by rw [Fintype.sum_bool, add_comm]

/-- The predicted probability that `false` follows `x`. -/
noncomputable def condFalse (ν : List Bool → ℝ) (x : List Bool) : ℝ := ν (x ++ [false]) / ν x

/-- The `μ`-expected squared difference of the two predictions at step `t`. -/
noncomputable def expectedSqError (μ ν : List Bool → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ words Bool t, μ x * (condFalse μ x - condFalse ν x) ^ 2

section Binary

variable {μ ν : List Bool → ℝ}

/-- At a history of positive `μ`-probability, the one-step relative entropy is at least twice
the squared prediction error (binary Pinsker against the subprobability `ν(· | x)`). -/
theorem two_mul_sq_condFalse_sub_le_blockKL (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν)
    (hac : ∀ x, 0 < μ x → 0 < ν x) {x : List Bool} (hx : 0 < μ x) :
    2 * (condFalse μ x - condFalse ν x) ^ 2 ≤ blockKL μ ν x 1 := by
  have hνx := hac x hx
  have h1 : blockKL μ ν x 1 =
      condProb μ x [false] * log (condProb μ x [false] / condProb ν x [false]) +
        condProb μ x [true] * log (condProb μ x [true] / condProb ν x [true]) := by
    have := sum_words_bool_succ
      (fun z => condProb μ x z * log (condProb μ x z / condProb ν x z)) 0
    rw [blockKL]
    simpa only [zero_add, words_zero, Finset.sum_singleton, List.nil_append] using this
  have hpos : ∀ b, 0 < condProb μ x [b] → 0 < condProb ν x [b] := fun b h =>
    div_pos (hac _ (pos_of_mul_pos_left (by simpa [condProb, div_eq_mul_inv] using h)
      (inv_nonneg.2 hx.le))) hνx
  rw [h1]
  have hy : condProb μ x [false] + condProb μ x [true] = 1 := by
    rw [condProb, condProb, ← add_div, hμ.additive, div_self hx.ne']
  have hz : condProb ν x [false] + condProb ν x [true] ≤ 1 := by
    rw [condProb, condProb, ← add_div, div_le_one hνx]
    exact hν.superadditive x
  exact two_mul_sq_le_kl_sub (div_nonneg (hμ.nonneg _) hx.le) (div_nonneg (hμ.nonneg _) hx.le)
    hy (div_nonneg (hν.nonneg _) hνx.le) (div_nonneg (hν.nonneg _) hνx.le) hz
    (hpos false) (hpos true)

/-- **Solomonoff's convergence theorem** (binary, finite-horizon form, sharp constant). If the
semimeasure `ν` dominates the measure `μ` with constant `c > 0`, the expected squared prediction
errors summed over any horizon are at most `log(1/c) / 2`. This is the block chain rule at
`k = 1` with binary Pinsker in place of the general one, which would give only `2 log (1/c)` for
the squared `ℓ¹` distance. -/
theorem sum_expectedSqError_le (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν) {c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (n : ℕ) :
    ∑ t ∈ Finset.range n, expectedSqError μ ν t ≤ log (1 / c) / 2 := by
  have hμ' := isSeqMeasure_iff_isBitMeasure.2 hμ
  have hac := pos_of_dominates hμ' hc hdom
  have hstep : ∀ t, 2 * expectedSqError μ ν t ≤ expectedBlockKL μ ν t 1 := fun t => by
    rw [expectedSqError, expectedBlockKL, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have := mul_le_mul_of_nonneg_left
        (two_mul_sq_condFalse_sub_le_blockKL hμ hν hac hpos) hpos.le
      linarith
  have h := sum_expectedBlockKL_le hμ' (isSeqSemimeasure_iff_isBitSemimeasure.2 hν) hc hdom n 1
  rw [Nat.cast_one, one_mul] at h
  have := Finset.sum_le_sum fun t (_ : t ∈ Finset.range n) => hstep t
  rw [← Finset.mul_sum] at this
  linarith

end Binary

theorem isBitSemimeasure_M (U : MonoMachine Bool) : IsBitSemimeasure fun x => (M U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := by simp
  superadditive x := by
    have h := sum_M_append_singleton_le U x {false, true}
    rw [Finset.sum_pair (by decide)] at h
    have hf : ∀ y, M U y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U y)
    rw [← ENNReal.toReal_add (hf _) (hf _)]
    exact ENNReal.toReal_mono (hf _) h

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

/-- Non-vacuity: a universal machine predicts every block of `k` fair coin flips with summed
expected squared error at most `2 * k * K * log 2`, for one constant `K`. -/
theorem exists_bound_universal_copy_block :
    ∃ K : ℕ, ∀ N k : ℕ, ∑ n ∈ range N,
        expectedSqBlockDist (fun x => (M copyMachine x).toReal)
          (fun x => (M (universalMachine Bool) x).toReal) n k ≤ 2 * k * (K * log 2) := by
  obtain ⟨w, hw⟩ := universalMachine_universal Bool copyMachine
  exact ⟨w.length, fun N k =>
    sum_expectedSqBlockDist_M_le hw (isSeqMeasure_iff_isBitMeasure.2 isBitMeasure_M_copy) N k⟩

/-! ### Sharpness and necessity -/

section Sharp

variable (a : α)

/-- The point mass on the constant sequence `a a a …`. -/
noncomputable def constSeq (x : List α) : ℝ := if x = List.replicate x.length a then 1 else 0

/-- The semimeasure that follows `a a a …` with mass `1` up to length `T` and mass `c`
afterwards. -/
noncomputable def dropSeq (T : ℕ) (c : ℝ) (x : List α) : ℝ :=
  if x = List.replicate x.length a then (if x.length ≤ T then 1 else c) else 0

variable {a}

omit [Fintype α] [DecidableEq α] in
theorem append_singleton_eq_replicate_iff {x : List α} {b : α} :
    x ++ [b] = List.replicate (x ++ [b]).length a ↔ x = List.replicate x.length a ∧ b = a := by
  rw [List.length_append, List.length_singleton, List.replicate_succ']
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, rfl⟩
    rw [← h1]

theorem sum_ite_append_singleton (x : List α) (g : ℝ) :
    ∑ b, (if x ++ [b] = List.replicate (x ++ [b]).length a then g else 0) =
      if x = List.replicate x.length a then g else 0 := by
  simp only [append_singleton_eq_replicate_iff]
  by_cases hx : x = List.replicate x.length a
  · simp [← hx]
  · simp [hx]

variable (a)

theorem isSeqMeasure_constSeq : IsSeqMeasure (constSeq a) where
  nonneg x := by rw [constSeq]; split_ifs <;> norm_num
  nil := by simp [constSeq]
  additive x := sum_ite_append_singleton x 1

theorem isSeqSemimeasure_dropSeq (T : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    IsSeqSemimeasure (dropSeq a T c) where
  nonneg x := by rw [dropSeq]; split_ifs <;> linarith
  nil_le := by simp [dropSeq]
  superadditive x := by
    have h := sum_ite_append_singleton (a := a) x (if x.length + 1 ≤ T then 1 else c)
    simp only [dropSeq, List.length_append, List.length_singleton] at h ⊢
    rw [h]
    split_ifs <;> linarith

omit [Fintype α] in
theorem mul_constSeq_le_dropSeq (T : ℕ) {c : ℝ} (hc1 : c ≤ 1) (x : List α) :
    c * constSeq a x ≤ dropSeq a T c x := by
  rw [constSeq, dropSeq]
  split_ifs <;> linarith

theorem relEntropy_constSeq_dropSeq (T : ℕ) (c : ℝ) (n : ℕ) :
    relEntropy (constSeq a) (dropSeq a T c) n = if n ≤ T then 0 else log (1 / c) := by
  rw [relEntropy, Finset.sum_eq_single (List.replicate n a)]
  · simp only [constSeq, dropSeq, List.length_replicate, ite_true, one_mul]
    split_ifs <;> simp
  · intro x hx hne
    rw [mem_words] at hx
    rw [constSeq, hx]
    simp [hne]
  · intro h
    exact absurd (mem_words.2 (List.length_replicate ..)) h

include a in
/-- **The bound `k * log (1 / c)` on the summed `k`-step relative entropies is attained**, for
every `k` and every `c ∈ (0, 1]`: the constant sequence against a semimeasure that loses the
mass `1 - c` at time `k`. -/
theorem exists_sum_expectedBlockKL_eq {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    ∃ μ ν : List α → ℝ, IsSeqMeasure μ ∧ IsSeqSemimeasure ν ∧ (∀ x, c * μ x ≤ ν x) ∧
      ∃ N, ∑ n ∈ range N, expectedBlockKL μ ν n k = k * log (1 / c) := by
  have hμ := isSeqMeasure_constSeq a
  have hdom := mul_constSeq_le_dropSeq a k hc1
  refine ⟨constSeq a, dropSeq a k c, hμ, isSeqSemimeasure_dropSeq a k hc.le hc1, hdom,
    k + 1, ?_⟩
  rw [sum_expectedBlockKL_eq hμ (pos_of_dominates hμ hc hdom)]
  simp only [relEntropy_constSeq_dropSeq]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [ite_eq_right fun h : k + 1 + j ≤ k => absurd h (by omega),
      ite_eq_left (Finset.mem_range.1 hj).le, sub_zero],
    Finset.sum_const, card_range, nsmul_eq_mul]

include a in
/-- **No bound independent of `k`.** The summed expected squared `k`-step distance can be as
large as `k * (1 - c) ^ 2`, with domination constant `c`. -/
theorem exists_le_sum_expectedSqBlockDist {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    ∃ μ ν : List α → ℝ, IsSeqMeasure μ ∧ IsSeqSemimeasure ν ∧ (∀ x, c * μ x ≤ ν x) ∧
      ∃ N, k * (1 - c) ^ 2 ≤ ∑ n ∈ range N, expectedSqBlockDist μ ν n k := by
  have hμ := isSeqMeasure_constSeq a
  have hdom := mul_constSeq_le_dropSeq a k hc1
  refine ⟨constSeq a, dropSeq a k c, hμ, isSeqSemimeasure_dropSeq a k hc.le hc1, hdom,
    k + 1, ?_⟩
  have hnn : ∀ n, 0 ≤ expectedSqBlockDist (constSeq a) (dropSeq a k c) n k := fun n =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) (sq_nonneg _)
  have hstep : ∀ n ∈ Finset.Ico 1 (k + 1),
      (1 - c) ^ 2 ≤ expectedSqBlockDist (constSeq a) (dropSeq a k c) n k := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
    have hdist : 1 - c ≤ blockL1Dist (constSeq a) (dropSeq a k c) (List.replicate n a) k := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun z => |condProb (constSeq a) (List.replicate n a) z -
          condProb (dropSeq a k c) (List.replicate n a) z|)
        (fun z _ => abs_nonneg _) (mem_words.2 (List.length_replicate (n := k) (a := a))))
      have hlen : ¬n + k ≤ k := by omega
      have hlen' : n ≤ k := by omega
      simp only [condProb, constSeq, dropSeq, List.replicate_append_replicate,
        List.length_replicate, ite_true, hlen, hlen', ite_false, div_one]
      rw [abs_of_nonneg (by linarith)]
    calc (1 - c) ^ 2 ≤ blockL1Dist (constSeq a) (dropSeq a k c) (List.replicate n a) k ^ 2 :=
          pow_le_pow_left₀ (by linarith) hdist 2
      _ = constSeq a (List.replicate n a) *
            blockL1Dist (constSeq a) (dropSeq a k c) (List.replicate n a) k ^ 2 := by
          simp [constSeq]
      _ ≤ expectedSqBlockDist (constSeq a) (dropSeq a k c) n k :=
          Finset.single_le_sum
            (f := fun x => constSeq a x * blockL1Dist (constSeq a) (dropSeq a k c) x k ^ 2)
            (fun x _ => mul_nonneg (hμ.nonneg x) (sq_nonneg _))
            (mem_words.2 (List.length_replicate ..))
  calc k * (1 - c) ^ 2 = ∑ _n ∈ Finset.Ico 1 (k + 1), (1 - c) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        simp
    _ ≤ ∑ n ∈ Finset.Ico 1 (k + 1), expectedSqBlockDist (constSeq a) (dropSeq a k c) n k :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ range (k + 1), expectedSqBlockDist (constSeq a) (dropSeq a k c) n k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Finset.mem_range.2 (Finset.mem_Ico.1 hn).2) fun n _ _ => hnn n

variable {a}

omit [Fintype α] in
theorem constSeq_replicate_succ_append_of_ne {b : α} (hab : a ≠ b) (n : ℕ) (z : List α) :
    constSeq b (List.replicate (n + 1) a ++ z) = 0 := by
  rw [constSeq, ite_eq_right]
  intro h
  exfalso
  rw [List.replicate_succ, List.cons_append, List.length_cons, List.replicate_succ] at h
  exact hab (List.cons.inj h).1

/-- **Domination is necessary** (degenerate instance). For two distinct letters `a ≠ b`, the
point masses on `a a a …` and on `b b b …` are both measures, neither dominates the other, and
the expected squared `k`-step distance is `1` at every time `n + 1`: the sum over `n` is
unbounded. Here `ν` is `0` on every nonempty `μ`-history, so `condProb ν` is `0 / 0 = 0`; see
`expectedSqBlockDist_constSeq_coinSeq` for an instance without division by zero. -/
theorem expectedSqBlockDist_constSeq_of_ne {b : α} (hab : a ≠ b) (n k : ℕ) :
    expectedSqBlockDist (constSeq a) (constSeq b) (n + 1) k = 1 := by
  have hμ := isSeqMeasure_constSeq a
  have hdist : blockL1Dist (constSeq a) (constSeq b) (List.replicate (n + 1) a) k = 1 := by
    rw [blockL1Dist]
    have h1 : constSeq a (List.replicate (n + 1) a) = 1 := by simp [constSeq]
    rw [Finset.sum_congr rfl fun z _ => by
      rw [condProb, condProb, constSeq_replicate_succ_append_of_ne hab, zero_div, sub_zero, h1,
        div_one, abs_of_nonneg (hμ.nonneg _)]]
    rw [hμ.sum_words_append, h1]
  rw [expectedSqBlockDist, Finset.sum_eq_single (List.replicate (n + 1) a)]
  · rw [hdist]
    simp [constSeq]
  · intro x hx hne
    rw [mem_words] at hx
    rw [constSeq, hx]
    simp [hne]
  · intro h
    exact absurd (mem_words.2 (List.length_replicate ..)) h

end Sharp

/-! ### Necessity of domination, with a reference measure that is positive everywhere -/

/-- The fair-coin measure on binary words. -/
noncomputable def coinSeq (x : List Bool) : ℝ := 2⁻¹ ^ x.length

theorem isSeqMeasure_coinSeq : IsSeqMeasure coinSeq where
  nonneg x := by rw [coinSeq]; positivity
  nil := by simp [coinSeq]
  additive x := by
    simp only [coinSeq, List.length_append, List.length_singleton, Fintype.sum_bool, pow_succ]
    ring

theorem coinSeq_pos (x : List Bool) : 0 < coinSeq x := by rw [coinSeq]; positivity

/-- The fair-coin measure dominates the point mass on `true true …` with no constant. -/
theorem not_dominates_coinSeq {c : ℝ} (hc : 0 < c) :
    ¬∀ x, c * constSeq true x ≤ coinSeq x := by
  intro h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (2⁻¹ : ℝ) < 1)
  have := h (List.replicate n true)
  simp [constSeq, coinSeq] at this
  simp at hn
  linarith

/-- **Domination is necessary.** The fair-coin measure is positive on every word
(`coinSeq_pos`), so all its conditionals are defined, but it does not dominate the point mass on
`true true …` (`not_dominates_coinSeq`), and its one-step predictions are at expected squared
`ℓ¹` distance `1` from the truth at every time: the sum over `n` is unbounded. -/
theorem expectedSqBlockDist_constSeq_coinSeq (n : ℕ) :
    expectedSqBlockDist (constSeq true) coinSeq n 1 = 1 := by
  have hdist : blockL1Dist (constSeq true) coinSeq (List.replicate n true) 1 = 1 := by
    rw [blockL1Dist, show (1 : ℕ) = 0 + 1 from rfl, sum_words_succ]
    simp only [words_zero, Finset.sum_singleton, Fintype.sum_bool, List.nil_append, condProb,
      coinSeq, List.length_append, List.length_replicate, List.length_singleton]
    have h1 : constSeq true (List.replicate n true ++ [true]) = 1 := by
      rw [constSeq, ite_eq_left]
      rw [← List.replicate_succ']; simp
    have h0 : constSeq true (List.replicate n true ++ [false]) = 0 := by
      rw [constSeq, ite_eq_right]
      intro h
      have := (append_singleton_eq_replicate_iff (a := true)).1 h
      simp at this
    have hn : constSeq true (List.replicate n true) = 1 := by simp [constSeq]
    rw [h1, h0, hn]
    have hp : (2⁻¹ : ℝ) ^ n ≠ 0 := by positivity
    have hq : (2⁻¹ : ℝ) ^ (n + 1) / 2⁻¹ ^ n = 2⁻¹ := by
      rw [pow_succ, mul_div_cancel_left₀ _ hp]
    rw [List.length_nil, zero_add, hq]
    norm_num
  rw [expectedSqBlockDist, Finset.sum_eq_single (List.replicate n true)]
  · rw [hdist]
    simp [constSeq]
  · intro x hx hne
    rw [mem_words] at hx
    rw [constSeq, hx]
    simp [hne]
  · intro h
    exact absurd (mem_words.2 (List.length_replicate ..)) h

end SOA.Solomonoff

#print axioms SOA.Solomonoff.sum_expectedSqError_le
#print axioms SOA.Solomonoff.expectedBlockKL_eq
#print axioms SOA.Solomonoff.sum_expectedBlockKL_eq
#print axioms SOA.Solomonoff.sum_expectedSqBlockDist_le
#print axioms SOA.Solomonoff.sum_expectedSqBlockDist_M_le
#print axioms SOA.Solomonoff.exists_bound_universal_copy_block
#print axioms SOA.Solomonoff.exists_sum_expectedBlockKL_eq
#print axioms SOA.Solomonoff.exists_le_sum_expectedSqBlockDist
#print axioms SOA.Solomonoff.expectedSqBlockDist_constSeq_of_ne
#print axioms SOA.Solomonoff.expectedSqBlockDist_constSeq_coinSeq
