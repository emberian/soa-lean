import SOA.Agency.LogicalInduction.Basic
import SOA.Agency.LogicalInduction.Market
import SOA.Agency.LogicalInduction.Inductor
import SOA.Agency.LogicalInduction.Properties

set_option autoImplicit false

/-!
# Computable logical induction

`Basic` defines sentences, possible worlds and primitive recursive traders. `Market` clears
their orders by a computable search for dyadic prices, using Mathlib's rational encoding.
`Inductor` constructs a market that no primitive recursive trader can exploit and proves
its prices computable for every primitive recursive deductive process. `Properties` proves
deductive closure, limiting coherence, calibration and both bounds on trust in quoted future prices.

## References

* S. Garrabrant, T. Benson-Tilsen, A. Critch, N. Soares and J. Taylor,
  [Logical Induction](https://arxiv.org/abs/1609.03543).
-/

open SOA.Agency.LogicalInduction

#print axioms computable_evalPrim
#print axioms exists_evalPrim
#print axioms primrec_PC
#print axioms computable_primTrader
#print axioms exists_primTrader

#print axioms exists_clearing_distribution
#print axioms exists_dyadic_clearing
#print axioms marketMaker_clears
#print axioms computable_marketMaker
#print axioms OrderBook.computable_quotes
#print axioms OrderBook.clears_orders

#print axioms logicalInductor_clears
#print axioms logicalInductor_firm_wealth_le
#print axioms isLogicalInductor_logicalInductor
#print axioms continuous_budgeter
#print axioms budgeter_solvent
#print axioms normalized_capital_pos
#print axioms logicalInductor_mem_Icc
#print axioms computable_logicalInductor

#print axioms StagedBet.tendsto_positive_edge
#print axioms garrabrant_self_trust
#print axioms garrabrant_self_trust_ge
#print axioms logicalInductor_self_trust
#print axioms reflectionWedgeGE_payoff_nonneg
#print axioms Calibration.frequently_calibrated
#print axioms Calibration.frequently_in_price_interval
#print axioms Calibration.provable_calibration
#print axioms tendsto_one_of_provable
#print axioms coherence_not_and_or
#print axioms primrec_Defer
#print axioms primrec_D_eval
#print axioms consistent_D_eval
#print axioms complete_D_eval
#print axioms quotePriceLt_decided
#print axioms tendsto_quotePriceLt
#print axioms reflectionWedge_payoff_nonneg
