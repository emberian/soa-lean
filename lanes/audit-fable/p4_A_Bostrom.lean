import SOA.Papers.Bostrom.Canon
open Finset SOA.Problems SOA.Papers.Bostrom

/-- A fixed-length address code: 120 bits for each of the first 2^120 ranks. -/
def flat (r : ℕ) : ℚ := if r < 2 ^ 120 then 1 / 2 ^ 120 else 0

theorem sum_flat {n : ℕ} (hn : n ≤ 2 ^ 120) : ∑ r ∈ range n, flat r = n / 2 ^ 120 := by
  have : ∀ r ∈ range n, flat r = 1 / 2 ^ 120 := fun r hr => by
    simp only [flat]; rw [if_pos (lt_of_lt_of_le (mem_range.1 hr) hn)]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]; ring

/-- Kraft holds on the larger world (and on all of ℕ: total mass 1). -/
example : ∑ r ∈ range (10 ^ 36), flat r ≤ 1 := by
  rw [sum_flat (by norm_num)]; norm_num

/-- The Kraft-bounded code gives the philosopher's full trillion on Bostrom's numbers:
the same odds as `presumptuous_bostrom` (weight one per observer). -/
example :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
      (fun _ => ()) id) (lin Bool) (codeBridge flat) blankHistory true false = 1 / 10 ^ 12 := by
  rw [presumptuous_code]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [sum_flat (by norm_num), sum_flat (by norm_num)]
  norm_num

/-- and `le_odds_code`'s lower bound is 10^24/2^120 < 10^-12: it does not exclude the trillion. -/
example : (1 / 2 : ℚ) / (1 / 2) * ∑ r ∈ range (10 ^ 24), flat r < 1 / 10 ^ 12 := by
  rw [sum_flat (by norm_num)]; norm_num

/-- Census vs a Kraft address code at a given world and rank: the census is the *heavier* one
(factor 2^120 / N w ≥ 1), the opposite of the reading drawn from the unnormalised `address`. -/
example (prior : Bool → ℚ) (w : Bool) :
    rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (census (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)) {w}
        (rankHistory 0) =
      (2 ^ 120 / ((if w then 10 ^ 24 else 10 ^ 36 : ℕ) : ℚ)) *
      rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (codeBridge flat) {w} (rankHistory 0) := by
  rw [rho_rank, rho_rank]
  cases w <;> simp [census_sel, codeBridge, flat, Stage.birthRank] <;> ring

/-- `presumptuous_mix` at x = 0 (address bridge with no weight): factor 1. -/
example : ((0 : ℚ) * 5 + 1) / (0 * 7 + 1) = 1 := by norm_num
