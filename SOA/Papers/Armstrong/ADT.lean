import SOA.Stream.Experiment
import SOA.Problems.Betting

set_option autoImplicit false

/-!
# Anthropic decision theory on existence-relevant experiments (Armstrong 2011)

Stuart Armstrong, *Anthropic decision theory for self-locating beliefs*, arXiv:1110.6437
(v3, 2017), read at `source/armstrong/adt1110.6437.txt`. §4.4.4 "Copy-altruistic total
utilitarian Sleeping Beauty (SIA-like)" and §4.4.5 "Copy-altruistic average utilitarian Sleeping
Beauty (SSA-like)": with linked decisions, the total utilitarian bets like a thirder (SIA) and
the average utilitarian like a halfer (SSA).

The setting is an existence-relevant experiment `E : SOA.Stream.Experiment W O α` and a bridge
`b : E.Bridge`. Every existing observer is offered the same bet, a payoff `f w ∈ ℝ` to each
copy in world `w`, and the copies' decisions are linked. Before the outcome is seen, an observer
whose stream is output conditions on that fact: the posterior on world `w` is proportional to
`prior w · b.mass w`, whose total is the probability that the bridge's rule outputs anything
(`Bridge.sum_emit`). The **egoist** values the bet by its posterior expectation (`egoValue`).
A world-prior agent values it by the **total** payoff over existing copies (`totalValue`) or by
the **average** (`averageValue`).

## Main results

* `egoValue_addressBridge`: the address-bridge egoist's value is the total value, normalised
  by the expected number of copies; `egoAccepts_addressBridge_iff`: she accepts exactly the bets
  the total utilitarian accepts. **Address egoist ≡ total utilitarian.**
* `egoValue_censusBridge`, `egoAccepts_censusBridge_iff`: the census-bridge egoist's value is the
  average value. **Census egoist ≡ average utilitarian.**
* `incubator_totalValue`, `incubator_averageValue`: on the incubator these are the wallets of
  `SOA.Problems.Betting`: the total value of a coin bet is the mean over the coin of
  `utility Wallet.total`, the average value that of `utility Wallet.selfish`.
* `census_accepts_total_rejects`: "win `1` on heads, lose `3/4` on tails" in the incubator. The
  census egoist values it at `1/8` and accepts; the total utilitarian at `-1/4` and refuses; the
  address egoist at `-1/6`. Summed over all copies the halfers who all accept lose money, so the
  census egoist is not a total utilitarian (`not_forall_censusAccepts_iff_totalAccepts`). This
  answers, for these two bridges, the question Signer asked in the comments on Armstrong's SOA
  post, "how [should the] sailor's child and beauties bet?" (`source/comments.md`).

## Fidelity

* Armstrong's isomorphisms are stated for agents who know the world prior and the population;
  here they are theorems about the two bridges of `SOA.Stream.Experiment`, with the population
  and prior those of the experiment. Hypotheses: for the address bridge, some world with prior
  weight has a copy (otherwise nobody's stream is ever output); for the census bridge, every
  world has a copy (the average over no copies is undefined). The second is necessary:
  `censusBridge_needs_copies` shows that with an empty world of positive prior the census egoist
  conditions it away while the average value counts it.
* Excluded: Armstrong's mixed (selfish/altruistic) utilities and the non-linked case.
-/

open Finset
open scoped ENNReal

namespace SOA.Papers.Armstrong.ADT

open SOA.Stream SOA.Stream.Experiment

variable {W O α : Type*} [Fintype W] [Fintype O] {E : Experiment W O α}

/-- The real weight `prior w · b.mass w` of the egoist's posterior on world `w`. -/
noncomputable def egoWeight (b : E.Bridge) (w : W) : ℝ := (E.prior w * b.mass w).toReal

/-- **The egoist's value** of a bet paying `f w` to each copy in world `w`: its expectation
under the posterior of an observer whose stream the bridge outputs. -/
noncomputable def egoValue (b : E.Bridge) (f : W → ℝ) : ℝ :=
  (∑ w, egoWeight b w * f w) / ∑ w, egoWeight b w

/-- The total payoff over existing copies, under the world prior. -/
noncomputable def totalValue (E : Experiment W O α) (f : W → ℝ) : ℝ :=
  ∑ w, (E.prior w).toReal * (E.alive w).card * f w

/-- The average payoff over existing copies, under the world prior. -/
noncomputable def averageValue (E : Experiment W O α) (f : W → ℝ) : ℝ :=
  ∑ w, (E.prior w).toReal * f w

omit [Fintype O] in
theorem prior_ne_top (w : W) : E.prior w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (E.sum_prior ▸ single_le_sum (f := E.prior) (fun _ _ => zero_le) (mem_univ w))

omit [Fintype O] in
theorem sum_prior_toReal : ∑ w, (E.prior w).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun w _ => prior_ne_top w, E.sum_prior, ENNReal.toReal_one]

/-- The egoist's normaliser is the probability that the bridge's rule outputs anything. -/
theorem sum_egoWeight [Fintype α] [DecidableEq α] (b : E.Bridge) :
    ∑ w, egoWeight b w = (∑ a, b.emit a).toReal := by
  rw [Bridge.sum_emit, ENNReal.toReal_sum]
  · rfl
  · intro w _
    exact ENNReal.mul_ne_top (prior_ne_top w)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (b.sum_le_one w))

variable [DecidableEq O]

theorem egoWeight_addressBridge (w : W) :
    egoWeight E.addressBridge w = (E.prior w).toReal * (E.alive w).card / Fintype.card O := by
  rw [egoWeight, mass_addressBridge, ENNReal.toReal_mul, ENNReal.toReal_div]
  simp [mul_div_assoc]

/-- **The address-bridge egoist values a bet at its total value**, normalised by the expected
number of copies. -/
theorem egoValue_addressBridge (f : W → ℝ) :
    egoValue E.addressBridge f = totalValue E f / totalValue E 1 := by
  simp only [egoValue, egoWeight_addressBridge, totalValue, Pi.one_apply, mul_one, div_mul_eq_mul_div,
    ← Finset.sum_div]
  rcases eq_or_ne (Fintype.card O : ℝ) 0 with h0 | h0
  · have : IsEmpty O := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h0)
    simp [Finset.eq_empty_of_isEmpty]
  · rw [div_div_div_cancel_right₀ h0]

/-- **Address egoist ≡ total utilitarian**: whenever some world with prior weight has a copy,
the address-bridge egoist accepts exactly the bets with positive total value. -/
theorem egoAccepts_addressBridge_iff (hpos : 0 < totalValue E 1) (f : W → ℝ) :
    0 < egoValue E.addressBridge f ↔ 0 < totalValue E f := by
  rw [egoValue_addressBridge, div_pos_iff_of_pos_right hpos]

theorem egoWeight_censusBridge (hne : ∀ w, (E.alive w).Nonempty) (w : W) :
    egoWeight E.censusBridge w = (E.prior w).toReal := by
  rw [egoWeight, mass_censusBridge E (hne w), mul_one]

/-- **The census-bridge egoist values a bet at its average value.** -/
theorem egoValue_censusBridge (hne : ∀ w, (E.alive w).Nonempty) (f : W → ℝ) :
    egoValue E.censusBridge f = averageValue E f := by
  simp only [egoValue, egoWeight_censusBridge hne, sum_prior_toReal, div_one, averageValue]

/-- **Census egoist ≡ average utilitarian.** -/
theorem egoAccepts_censusBridge_iff (hne : ∀ w, (E.alive w).Nonempty) (f : W → ℝ) :
    0 < egoValue E.censusBridge f ↔ 0 < averageValue E f := by
  rw [egoValue_censusBridge hne]

/-! ## The incubator: wallets and Signer's bet -/

open SOA.Problems SOA.Problems.Betting

/-- The coin of an incubator world (`true` is heads). -/
def coinOf : Bool → Coin
  | true => .H
  | false => .T

theorem incubator_card_alive (w : Bool) :
    ((incubator.alive w).card : ℝ) = bif w then 1 else 2 := by
  cases w <;> simp [incubator]

theorem incubator_prior_toReal (w : Bool) : (incubator.prior w).toReal = 2⁻¹ := by
  simp [incubator]

/-- **The total utilitarian of the incubator holds `Wallet.total`**: the total value of a coin
bet `u` is the mean over the coin of `utility Wallet.total 0 u`. -/
theorem incubator_totalValue (u : Bet) :
    totalValue incubator (fun w => (u (coinOf w) : ℝ)) =
      ((utility Wallet.total 0 u .H + utility Wallet.total 0 u .T : ℚ) : ℝ) / 2 := by
  simp only [totalValue, Fintype.sum_bool, incubator_card_alive, incubator_prior_toReal, coinOf,
    utility, Wallet.total, Bool.cond_true, Bool.cond_false, Pi.zero_apply]
  push_cast
  ring

/-- **The census egoist of the incubator holds `Wallet.selfish`**: the average value of a coin
bet is the mean over the coin of `utility Wallet.selfish 0 u`. -/
theorem incubator_averageValue (u : Bet) :
    averageValue incubator (fun w => (u (coinOf w) : ℝ)) =
      ((utility Wallet.selfish 0 u .H + utility Wallet.selfish 0 u .T : ℚ) : ℝ) / 2 := by
  simp only [averageValue, Fintype.sum_bool, incubator_prior_toReal, coinOf, utility,
    Wallet.selfish, Pi.zero_apply]
  push_cast
  ring

theorem incubator_alive_nonempty (w : Bool) : (incubator.alive w).Nonempty := by
  cases w <;> simp [incubator]

theorem incubator_totalValue_one : totalValue incubator 1 = 3 / 2 := by
  simp only [totalValue, Fintype.sum_bool, incubator_card_alive, incubator_prior_toReal,
    Pi.one_apply]
  norm_num

/-- The disputed bet: win `1` on heads, lose `3/4` on tails. -/
noncomputable def disputedBet (w : Bool) : ℝ := bif w then 1 else -(3 / 4)

/-- **Where the census egoist and the total utilitarian part.** The census egoist values
`disputedBet` at `1/8` and accepts; summed over the copies the bet loses `1/4` per experiment,
so the total utilitarian refuses, and so does the address egoist (`-1/6`). -/
theorem census_accepts_total_rejects :
    egoValue incubator.censusBridge disputedBet = 1 / 8 ∧
      totalValue incubator disputedBet = -(1 / 4) ∧
      egoValue incubator.addressBridge disputedBet = -(1 / 6) := by
  have ht : totalValue incubator disputedBet = -(1 / 4) := by
    simp only [totalValue, Fintype.sum_bool, incubator_card_alive, incubator_prior_toReal,
      disputedBet]
    norm_num
  refine ⟨?_, ht, ?_⟩
  · rw [egoValue_censusBridge incubator_alive_nonempty]
    simp only [averageValue, Fintype.sum_bool, incubator_prior_toReal, disputedBet]
    norm_num
  · rw [egoValue_addressBridge, ht, incubator_totalValue_one]
    norm_num

/-- So the census egoist is not a total utilitarian. -/
theorem not_forall_censusAccepts_iff_totalAccepts :
    ¬ ∀ f : Bool → ℝ, (0 < egoValue incubator.censusBridge f ↔ 0 < totalValue incubator f) := by
  intro hall
  obtain ⟨h1, h2, -⟩ := census_accepts_total_rejects
  have := (hall disputedBet).1 (by rw [h1]; norm_num)
  rw [h2] at this
  norm_num at this

/-- One occupied world and one empty world, prior `1/2` each. -/
noncomputable def emptyWorld : Stream.Experiment Bool Unit Unit where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {()} else ∅
  reveal _ _ := ()

/-- The hypothesis of `egoValue_censusBridge` is necessary: in `emptyWorld` the census egoist
is certain of the occupied world and values the payoff `1` there and `0` in the empty world at
`1`; the average value is `1/2`. -/
theorem censusBridge_needs_copies :
    egoValue emptyWorld.censusBridge (fun w => bif w then 1 else 0) = 1 ∧
      averageValue emptyWorld (fun w => bif w then 1 else 0) = 1 / 2 := by
  have hw : ∀ w, egoWeight emptyWorld.censusBridge w = bif w then 2⁻¹ else 0 := fun w => by
    cases w
    · simp [egoWeight, Bridge.mass, censusBridge, emptyWorld]
    · rw [egoWeight, mass_censusBridge emptyWorld (by simp [emptyWorld]), mul_one]
      simp [emptyWorld]
  constructor
  · simp only [egoValue, Fintype.sum_bool, hw, Bool.cond_true, Bool.cond_false]
    norm_num
  · simp only [averageValue, Fintype.sum_bool]
    simp [emptyWorld]

#print axioms egoValue_addressBridge
#print axioms egoAccepts_addressBridge_iff
#print axioms egoValue_censusBridge
#print axioms egoAccepts_censusBridge_iff
#print axioms incubator_totalValue
#print axioms incubator_averageValue
#print axioms census_accepts_total_rejects
#print axioms censusBridge_needs_copies

end SOA.Papers.Armstrong.ADT
