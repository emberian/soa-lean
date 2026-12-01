import SOA.Solomonoff.BlockConvergence
import SOA.Solomonoff.Prefix.Bounds

namespace SOA.Solomonoff
open Real Finset
open scoped ENNReal

theorem PrefixMachine.infinite_setOf_size_add_lt_KP (V : PrefixMachine ℕ) (c : ℕ) :
    {n : ℕ | ((n.size + c : ℕ) : ℕ∞) < V.KP n}.Infinite :=
  V.infinite_setOf_lt_KP (f := fun n => n.size + c) (by
    simp only [pow_add]
    rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_size]
    exact ENNReal.top_mul (by simp))

/-- uniform -/
noncomputable def coinSeq (x : List Bool) : ℝ := 2⁻¹ ^ x.length

theorem isSeqMeasure_coinSeq : IsSeqMeasure coinSeq where
  nonneg x := by rw [coinSeq]; positivity
  nil := by simp [coinSeq]
  additive x := by
    simp only [coinSeq, List.length_append, List.length_singleton, Fintype.sum_bool, pow_succ]
    ring

theorem coinSeq_pos (x : List Bool) : 0 < coinSeq x := by rw [coinSeq]; positivity

theorem not_dominates_coinSeq {c : ℝ} (hc : 0 < c) :
    ¬∀ x, c * constSeq true x ≤ coinSeq x := by
  intro h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (2⁻¹ : ℝ) < 1)
  have := h (List.replicate n true)
  simp [constSeq, coinSeq] at this
  simp at hn
  linarith

theorem expectedSqBlockDist_constSeq_coinSeq (n : ℕ) :
    expectedSqBlockDist (constSeq true) coinSeq n 1 = 1 := by
  have hdist : blockDist (constSeq true) coinSeq (List.replicate n true) 1 = 1 := by
    rw [blockDist, show (1 : ℕ) = 0 + 1 from rfl, sum_words_succ]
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
#print axioms SOA.Solomonoff.expectedSqBlockDist_constSeq_coinSeq
#print axioms SOA.Solomonoff.PrefixMachine.infinite_setOf_size_add_lt_KP
