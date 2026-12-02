import SOA.Agency.LogicalInduction.Basic
import SOA.Agency.LogicalInduction.Market
import SOA.Agency.LogicalInduction.Inductor
import SOA.Agency.LogicalInduction.Properties
import SOA.Agency.LogicalInduction.Bridge

set_option autoImplicit false

/-!
# Computable logical induction

`Basic` defines sentences, possible worlds and primitive recursive traders. `Market` clears
their orders by a computable search for dyadic prices, using Mathlib's rational encoding.
`Inductor` constructs a market that no primitive recursive trader can exploit and proves
its prices computable for every primitive recursive deductive process. `Properties` proves
deductive closure, limiting coherence, calibration and both bounds on trust in quoted future prices.
`Bridge` proves recurring calibration and convergence with feedback on recognizable dates. It gives
an interior-interval example, constructs coherent price cluster points, and relates halting
forecasts and fixed-day diagonal sentences to reflective oracle queries.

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

#print axioms CoherentProbability.le_of_provable_imp
#print axioms CoherentProbability.add_of_disjoint
#print axioms exists_price_clusterPt
#print axioms coherentProbability_of_clusterPt
#print axioms exists_coherent_price_clusterPt
#print axioms CoherentProbability.eq_of_equiv
#print axioms CoherentProbability.top
#print axioms CoherentProbability.eq_zero_of_disprovable
#print axioms tendsto_zero_of_disprovable
#print axioms halting_limit_coherence
#print axioms halting_limit_eq_reflective_query
#print axioms fixed_day_diagonal_limit
#print axioms reflective_liar_no_deterministic_limit
#print axioms Calibration.eventually_decided_bias_need_not_tendsto_zero
#print axioms Calibration.ExpressibleWeight.const
#print axioms Calibration.ExpressibleWeight.id
#print axioms Calibration.ExpressibleWeight.mul
#print axioms Calibration.ExpressibleWeight.one_sub
#print axioms Calibration.weightedMean
#print axioms Calibration.weightedMean_sub
#print axioms Calibration.weightedMean_const
#print axioms Calibration.frequently_expressible_weighted_calibration
#print axioms Calibration.frequently_dynamic_weighted_calibration
#print axioms Calibration.expressible_dynamic_weighted_calibration.onDay
#print axioms Calibration.expressible_dynamic_weighted_calibration
#print axioms Calibration.dynamic_weighted_calibration
#print axioms Calibration.trapezoidWeight
#print axioms Calibration.trapezoidWeight_mem_Icc
#print axioms Calibration.trapezoidWeight_one
#print axioms Calibration.trapezoidWeight_pos_iff
#print axioms Calibration.trapezoidWeight_eq_zero_iff
#print axioms Calibration.trapezoidWeightExpr
#print axioms Calibration.frequently_dynamic_interval_calibration
#print axioms Calibration.dynamic_interval_calibration
#print axioms Calibration.exists_nonvacuous_dynamic_interval_calibration
#print axioms Calibration.eventually_decided_interval_need_not_converge
