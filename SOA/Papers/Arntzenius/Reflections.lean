import SOA.Papers.DeSe.Instances

set_option autoImplicit false

/-!
# Arntzenius (2002): reflections on Sleeping Beauty

F. Arntzenius, *Reflections on Sleeping Beauty*, Analysis 62 (2002) 53–62,
doi:10.1093/analys/62.1.53 (`source/dese/arntzenius2002.pdf`).

## The paper

Arntzenius gives an argument for `1/3` (Elga's) and one for `1/2` (no new information,
conditionalization, Reflection), finds neither compelling because Beauty "will violate
conditionalization" whatever she does, and argues:

1. **Degrees of belief and betting odds come apart.** Asked at each awakening, "the potential
   gains and losses are multiplied by 2 when it is tails because SB is twice asked the same
   question, and is bound to give the same answers". An evidential decision theorist with
   credence `1/2` and a causal one with credence `1/3` accept the same bets: bets on tails "at
   1 : 2 odds or better".
2. So if Beauty sets "her degrees of belief to whatever they need to be, given the decision
   theory and dependencies that she accepts", her credence in heads depends on her decision
   theory; better "that her epistemic state upon waking up should not include a definite degree
   of belief in heads".
3. Another option: on waking "update her location belief to 'it is now Monday', and leave her
   degrees of belief in heads the same". No damage on Monday, "severe cognitive damage" on
   Tuesday.

## Main results

* `variable_stakes`: the variable-stakes bet of §4 is fair at credence `1/2`.
* `accepts_iff_of_parallel`, `same_bets`: the evidential halfer and the causal thirder accept
  exactly the same bets at an awakening.
* `sundayPolicy_iff`: **the credence that fits the bets depends on the decision theory.** The
  Sunday-optimal policy for a bet offered at every awakening is: accept iff
  `θ u_H + 2 (1 - θ) u_T > 0`. An agent's waking rule is that policy iff she is causal with
  credence `θ / (2 - θ)` or evidential with credence `θ`. This is the pair of facts from which
  Arntzenius concludes that the bets fix no credence.
* `mondayBridge`, `monday_values`, `monday_ignores_tuesday`: option 3 as a stream theory: the
  bridge that follows Beauty to Monday's "told" stage and gives Tuesday's awakening no weight.
  Its credence in heads is `θ` throughout, and by `Bostrom.Hybrid.leafOnly_doubleHalfer` it is
  the only kind of sure-to-continue bridge for which that holds.

The Reflection Principle: that Elga's credences violate it is
`Halpern.elga_sureThing_fails`; that no bridge certain on Sunday of waking can have them is
`ElgaLewis.not_e7_of_certainFor`. The causal/evidential verdicts on Hitchcock's book are
`Betting.canonical_oneBody`.

## Fidelity

* **Betting odds.** "1 : 2 odds means that you win $1 if it lands on the side you nominate and
  you lose $2 if it lands on the other side." A bet is its pair of payoffs `u H`, `u T`;
  acceptance is `Betting.Accepts`, strict positive expected value, the causal agent weighing
  tails by `1 - c` and the evidential one by `2 (1 - c)` (`Betting.Agent.wakingTails` in the
  wallet `oneBody`). Arntzenius's Dormant Belle and twin examples are not formalised; they are
  the wallets `selfish` and `total` of `SOA/Problems/Betting.lean`.
* **`sundayPolicy_iff`.** Proved for a positive waking credence. The criterion for two rules
  to accept the same bets (they are parallel) is `accepts_iff_iff`.
* **No definite credence.** Arntzenius's conclusion that Beauty should "jettison" degrees of
  belief is not a theorem and is not formalised; `sundayPolicy_iff` is the fact it rests on.
* **Option 3.** Source: "on Monday morning she will have exactly the beliefs that a person P
  would have who does not have to worry about possible cognitive malfunction", and on Tuesday
  "she would have the very same degrees of belief as she had on Monday". `monday_ignores_tuesday`:
  the Tuesday stage exists on tails and has weight zero.

## References

* F. Arntzenius, as above.
* F. Arntzenius, *Some problems for conditionalization and reflection*, Journal of Philosophy
  100 (2003) 356–370 (cited through Halpern and Meacham, not read).
-/

namespace SOA.Papers.Arntzenius

open SOA.Problems SOA.Problems.Betting

/-! ## Odds and credences -/

/-- **The variable-stakes bet** of §4: at 1 : 2 odds on tails, with stakes `$1` versus `$2` on
heads and `$2` versus `$4` on tails, "you lose $2 or win $2, and each is equally likely". -/
theorem variable_stakes : (1 / 2 : ℚ) * (-2) + 1 / 2 * 2 = 0 := by norm_num

/-- Two acceptance rules with positive coefficients accept the same bets iff they are
parallel. -/
theorem accepts_iff_iff {a b a' b' : ℚ} (ha : 0 < a) (ha' : 0 < a') :
    (∀ u : Bet, Accepts a b u ↔ Accepts a' b' u) ↔ a * b' = a' * b := by
  constructor
  · intro h
    have h1 := h fun c => match c with | .H => b | .T => -a
    have h2 := h fun c => match c with | .H => -b | .T => a
    simp only [Accepts] at h1 h2
    have e1 : ¬ 0 < a' * b + b' * -a := fun hp => by
      have := h1.2 hp; nlinarith
    have e2 : ¬ 0 < a' * -b + b' * a := fun hp => by
      have := h2.2 hp; nlinarith
    linarith [not_lt.1 e1, not_lt.1 e2]
  · intro e u
    simp only [Accepts]
    have key : a' * (a * u .H + b * u .T) = a * (a' * u .H + b' * u .T) := by
      linear_combination -u .T * e
    constructor
    · intro h
      have : 0 < a * (a' * u .H + b' * u .T) := key ▸ mul_pos ha' h
      by_contra hn
      nlinarith [not_lt.1 hn]
    · intro h
      have : 0 < a' * (a * u .H + b * u .T) := key ▸ mul_pos ha h
      by_contra hn
      nlinarith [not_lt.1 hn]

theorem accepts_iff_of_parallel {a b a' b' : ℚ} (ha : 0 < a) (ha' : 0 < a')
    (e : a * b' = a' * b) (u : Bet) : Accepts a b u ↔ Accepts a' b' u :=
  (accepts_iff_iff ha ha').2 e u

/-- **The evidential halfer and the causal thirder accept the same bets** at an awakening. -/
theorem same_bets (u : Bet) :
    Accepts (halfer .evidential).waking ((halfer .evidential).wakingTails Wallet.oneBody) u ↔
      Accepts (thirder .causal).waking ((thirder .causal).wakingTails Wallet.oneBody) u := by
  refine accepts_iff_of_parallel ?_ ?_ ?_ u <;>
    norm_num [halfer, thirder, Agent.wakingTails, Wallet.oneBody]

/-- **The credence that fits the bets depends on the decision theory.** For a coin of chance
`θ`, the Sunday-optimal policy for bets offered at every awakening accepts `u` iff
`θ u_H + 2 (1 - θ) u_T > 0`. The waking rule of an agent with credence `c` in heads is that
policy iff she is causal and `c = θ / (2 - θ)`, or evidential and `c = θ`. -/
theorem sundayPolicy_iff {θ : ℚ} (h0 : 0 < θ) (h1 : θ < 1) {G : Agent} (c0 : 0 < G.waking) :
    (∀ u : Bet, Accepts G.waking (G.wakingTails Wallet.oneBody) u ↔ Accepts θ (2 * (1 - θ)) u) ↔
      (G.rule = .causal ∧ G.waking = θ / (2 - θ)) ∨ (G.rule = .evidential ∧ G.waking = θ) := by
  have h2 : (0 : ℚ) < 2 - θ := by linarith
  obtain ⟨s, w, r⟩ := G
  cases r
  · rw [accepts_iff_iff c0 h0]
    simp only [Agent.wakingTails, reduceCtorEq, false_and, or_false, true_and]
    rw [eq_div_iff h2.ne']
    constructor
    · intro e; linear_combination e
    · intro e; linear_combination e
  · rw [accepts_iff_iff c0 h0]
    simp only [Agent.wakingTails, Wallet.oneBody, reduceCtorEq, false_and, false_or, true_and]
    constructor
    · intro e; linear_combination (1 / 2 : ℚ) * e
    · intro e; rw [e]; ring

/-! ## "It is now Monday" -/

section Monday

open ElgaLewis Bostrom.Hybrid

variable {θ : ℚ}

/-- **Option 3 as a bridge**: follow Beauty to Monday's "told" stage in both worlds; Tuesday's
awakening has no weight. -/
def mondayBridge : Bridge Coin Stage := ⟨fun _ s => if s = .monTold then 1 else 0⟩

theorem mondayBridge_nonneg : mondayBridge.Nonneg := by
  intro c s; simp only [mondayBridge]; split_ifs <;> norm_num

theorem mondayBridge_leafOnly : mondayBridge.LeafOnly (lewisExp θ) (lewisExp θ).memory := by
  intro c s _ hs
  simp only [mondayBridge]
  split_ifs with h
  · subst h
    exact absurd (by rw [threads_memory]; cases c <;> simp) hs
  · rfl

/-- The credence in heads is `θ` on Sunday, on waking and after "it is Monday". -/
theorem monday_values (h0 : 0 < θ) (h1 : θ < 1) :
    credAll (lewisExp θ) (lewisExp θ).memory mondayBridge {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory mondayBridge {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory mondayBridge {.H} hTold = θ :=
  (doubleHalfer_iff h0 h1 mondayBridge_nonneg (by simp [mondayBridge])).2
    ⟨by simp [mondayBridge], by simp [mondayBridge], by simp [mondayBridge]⟩

/-- **The damage on Tuesday**: on tails there is a Tuesday awakening, it remembers what Monday's
does, and the bridge gives it no weight; all the weight through an awakening goes on to be
told that it is Monday. -/
theorem monday_ignores_tuesday :
    Stage.tueWake ∈ (lewisExp θ).stages .T ∧ (lewisExp θ).recall .T .tueWake = hWake ∧
      mondayBridge.sel .T .tueWake = 0 ∧
      rhoAll (lewisExp θ) (lewisExp θ).memory mondayBridge Finset.univ hTold =
        rhoAll (lewisExp θ) (lewisExp θ).memory mondayBridge Finset.univ hWake := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values mondayBridge
  refine ⟨Finset.mem_univ _, rfl, by simp [mondayBridge], ?_⟩
  rw [rhoAll_eq, rhoAll_eq, Finset.sum_congr rfl fun c _ => ?_]
  cases c
  · rw [b1, c1]; simp [mondayBridge]
  · rw [b2, c2]; simp [mondayBridge]

end Monday

end SOA.Papers.Arntzenius
