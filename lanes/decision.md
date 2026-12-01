# Lane G: anthropic decision theory in bridge language

File: `SOA/Decision.lean` (imports `SOA`, hence `SOA.General`). Check: `lake env lean SOA/Decision.lean`.

## Model
- A bet is offered to every existing copy; decisions are linked (same situation, same action).
- Egoistic agent: posterior expectation of its own payoff under bridge `b`
  (`General.postExpect`, ℝ≥0∞, gain/loss split; `SOA.postEV`, ℚ, signed payoffs).
- World-prior agents: `totalValue`/`totalEV` (sum over existing copies), `averageValue`/`averageEV`
  (mean over existing copies), and the general `careValue`/`careEV` (copies weighted by `b.sel`).

## Results
General (`SOA.General`):
- `postExpect_indicator_one`: postExpect of an indicator is `post` (definition sanity).
- `postExpect_of_shared`: shared history (∀ o, K o h = k, 0<k<∞) ⇒ postExpect = careValue f / careValue 1.
  The bridge weights are the copy weights of a world-prior agent.
- `careValue_addressBridge` (= c·totalValue), `careValue_censusBridge` (= averageValue).
- `egoAccepts_{iff,addressBridge_iff,censusBridge_iff}_of_shared`.
- After the label: `postExpect_eq_labelExpect_of_exclusive`, `sum_lintegral_sel_mul`,
  `egoAccepts_iff_of_exclusive_of_symmetric` (needs: bet looks the same from every observer's
  position, for gain and loss), and the address/census specialisations `_of_exclusive`.
Incubator (`SOA`, ℚ):
- `postEV_eq_of_A_history` (any bridge), `postEV_eq_of_shared` (symmetric bridges):
  EV = p·u H + (1-p)·u T, p = labelPost b.
- `careEV_div_careEV_one`, `postEV_eq_careEV_div_of_A_history`: the utility making a symmetric
  bridge's probabilities the right odds is the b-weighted sum over copies;
  `careEV_slot` (= totalEV/2), `careEV_census` (= averageEV).
- `postEV_slot_of_A_history` (= 2/3·totalEV), `postEV_census_of_A_history` (= averageEV), `_of_shared`
  versions, order isos `postEV_slot_lt_iff`, `postEV_census_lt_iff`, accept iffs `zero_lt_postEV_*_iff`.
- `postEV_mix_slot_census_of_A_history`: mixture = 2(a·Total + 2c·Average)/(3a+4c).
- Signer: `zero_lt_postEV_ticket_iff` (buy heads ticket iff p < labelPost b), `ticket_census_slot`
  (1/2 Beauty, 1/3 child), `ticket_total_average` (1/3 total, 1/2 average),
  `totalEV_heads_div_totalEV_one` (= 1/3: fraction of copies seeing heads),
  `averageEV_heads_div_averageEV_one` (= 1/2).
- Disagreement: `census_accepts_total_rejects` (win 1 / lose 3/4: census EV 1/8, total -1/4, slot -1/6,
  average 1/8), `not_forall_census_iff_total`.
Incubator in General's own terms (ℝ≥0∞, uniform prior, occupants, plaque kernel):
- `incubator_egoAccepts_address_iff`, `incubator_egoAccepts_census_iff` (all coin bets): the general
  exclusive-history hypotheses (measurability, symmetry, 0<Z<∞) hold.
- `incubator_census_accepts_address_rejects` (win 4 / lose 3).

## Notes / limits
- Stuart's comment "if you are a sailor's child, you will see Heads 2/3 of the time" contradicts his own
  "1:2 on H:T" and the slot posterior 1/3; we prove 1/3 (`totalEV_heads_div_totalEV_one`). Likely a typo.
- The exclusive-history generalisation needs a symmetry hypothesis (bet looks the same from every
  observer's position). Without it, a labelled agent's EV is not determined by total/average utility
  alone; no general theorem claimed there.
- Payoffs depend on the world only (same bet to every copy), as in ADT's linked-decision setting.
- The ℚ layer and the ℝ≥0∞ layer are proved separately (signed payoffs in ℚ; gain/loss in ℝ≥0∞);
  they are connected by instantiating the General theorems at the incubator, not by a cast lemma.

## Verification
- `lake env lean SOA/Decision.lean`: clean, no warnings. `lake build SOA.Decision`: success.
- `#print axioms` on 25 headline theorems: all `[propext, Classical.choice, Quot.sound]`
  (log: lanes/decision-logs/lint-axioms.log).
- `linter.all` remaining: minImports/ppRoundtrip noise, "move declaration to SOA/General" suggestions,
  one `omit [Fintype O]`, `measurable_censusBridge_sel` could take `[Finite O]`, grind suggestions
  (slower than the existing proofs). Long lines and the one flexible simp were fixed.
