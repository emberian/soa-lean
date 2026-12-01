import SOA.ContentAddressed
/-! Check 2. In ContentAddressed's own `Test` language, the fixed-cost pair test
`both [room A] [room B]` matches both UNTOLD Sailor's children and no bystander, exactly as it
matches both early-label Beauties.  With the same two tests (hence the same two weights, whatever
`U` is) the untold Sailor's child and early-label Beauty get the same answer. -/
open SOA.ContentAddressed
open scoped ENNReal

theorem sailor_both_mix (n : ℕ) (W W' : ℝ≥0∞) :
    post prior (population n sailorLife)
      (censusMix ![W, W'] ![select (population n sailorLife) (Test.start [Signal.room true]).eval,
        select (population n sailorLife) (Test.both [Signal.room true] [Signal.room false]).eval])
      (sailorLife true) headsEv = (W + W') / (3 * W + 2 * W') := by
  refine post_two_tests n sailorLife _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W W' <;>
    simp [Test.eval, Test.start, Test.both, startsWith, sailorLife, childhood]

/-- Same tests, same weights, same answer: the model does not separate them. -/
theorem untold_sailor_eq_early_beauty (n : ℕ) (c : List Signal) (W W' : ℝ≥0∞) :
    post prior (population n sailorLife)
      (censusMix ![W, W'] ![select (population n sailorLife) (Test.start [Signal.room true]).eval,
        select (population n sailorLife) (Test.both [Signal.room true] [Signal.room false]).eval])
      (sailorLife true) headsEv =
    post prior (population n (earlyC c))
      (censusMix ![W, W'] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.both [Signal.room true] [Signal.room false]).eval])
      (earlyC c true) headsEv := by
  rw [sailor_both_mix, early_both_mix]

/-- `untold_priced`'s hypotheses hA hB hX hold for this fixed-cost test, so its `hpair`
is a comparison of two O(1)-cost tests, not "the pair test must encode both lives". -/
example : (Test.both [Signal.room true] [Signal.room false]).eval (sailorLife true) = true ∧
    (Test.both [Signal.room true] [Signal.room false]).eval (sailorLife false) = true ∧
    (Test.both [Signal.room true] [Signal.room false]).eval [Signal.elsewhere] = false := by
  simp [Test.eval, Test.both, startsWith, sailorLife, childhood]
#print axioms untold_sailor_eq_early_beauty
