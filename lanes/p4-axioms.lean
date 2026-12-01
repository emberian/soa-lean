import SOA.Papers.Armstrong.Impossibility
import SOA.Papers.Neal.FNC
import SOA.Papers.Bostrom.Canon

/-! Axiom check for lane P4. Run: `lake env lean lanes/p4-axioms.lean`. -/

open SOA.Papers

-- Armstrong
#print axioms Armstrong.Impossibility.sum_occurs_mul_multiplier_eq_one
#print axioms Armstrong.Impossibility.Setup.sia_eq_bayes
#print axioms Armstrong.Impossibility.DSB.forced
#print axioms Armstrong.Impossibility.DSB.no_desiderata
#print axioms Armstrong.Impossibility.DSB.monday_values
#print axioms Armstrong.Impossibility.DSB.outsider_pair
#print axioms Armstrong.Impossibility.DSB.roomA_pair
#print axioms Armstrong.Impossibility.DSB.census_pair
#print axioms Armstrong.Impossibility.DSB.forward_pair
#print axioms Armstrong.Impossibility.DSB.no_theory_with_sia_conditionals
#print axioms Armstrong.Impossibility.DSB.count_eq_stageCount
#print axioms Armstrong.Impossibility.DSB.sia_eq
#print axioms Armstrong.Impossibility.DSB.sureTheory_eq_streamTheory
#print axioms Armstrong.Impossibility.DSB.totalProbability_sureTheory
#print axioms Armstrong.Impossibility.DSB.regular_sureTheory
#print axioms Armstrong.Impossibility.DSB.not_simpleBayes_sureTheory
#print axioms Armstrong.Impossibility.DSB.sureTheory_div
#print axioms Armstrong.Impossibility.DSB.census_tuesday
#print axioms Armstrong.Impossibility.DSB.census_sunday
#print axioms Armstrong.Impossibility.DSB.address_sunday
#print axioms Armstrong.Impossibility.DSB.totalProbability_haltTheory_iff
#print axioms Armstrong.Impossibility.DSB.haltTheory_forward_monday
#print axioms Armstrong.Impossibility.DSB.not_desiderata_haltTheory
#print axioms Armstrong.Impossibility.ofReal_rhoAll_eq_mixture
#print axioms Armstrong.Impossibility.Setup.desiderata_siaStream
#print axioms Armstrong.Impossibility.Setup.siaStream_cond
#print axioms Armstrong.Impossibility.desiderata_birth
#print axioms Armstrong.Impossibility.Setup.desiderata_census_ofSplit
#print axioms Armstrong.Impossibility.desiderata_symmetric
#print axioms Armstrong.Impossibility.desiderata_inert
#print axioms Armstrong.Impossibility.inert_constraint
#print axioms Armstrong.Impossibility.inert_not_three_quarters
#print axioms Armstrong.Impossibility.inert_census_values
#print axioms Armstrong.Impossibility.chosen_sia_strictAnti
#print axioms Armstrong.Impossibility.chosen_sia_billion

-- Neal
#print axioms Neal.FNC.pi_someMatch
#print axioms Neal.FNC.fncJoint_eq
#print axioms Neal.FNC.fncPost_eq_fncPostOf
#print axioms Neal.FNC.fncPostOf_one
#print axioms Neal.FNC.fncPost_univ
#print axioms Neal.FNC.fncPostOf_of_le_one
#print axioms Neal.FNC.tendsto_fncPostOf
#print axioms Neal.FNC.tendsto_fncPostOf_countPost
#print axioms Neal.FNC.tendsto_fncPostOf_pow
#print axioms Neal.FNC.fncPostOf_beauty
#print axioms Neal.FNC.fncPost_beauty
#print axioms Neal.FNC.tendsto_fncPostOf_beauty
#print axioms Neal.FNC.fncPostOf_beauty_one
#print axioms Neal.FNC.fncPostOf_beauty_ne_third
#print axioms Neal.FNC.fncPost_sailor
#print axioms Neal.FNC.fncPost_sailor_told
#print axioms Neal.FNC.fncPost_beauty_lt_of_lt
#print axioms Neal.FNC.fncPost_beauty_lt_half
#print axioms Neal.FNC.beauty_not_lawOfTotalProbability
#print axioms Neal.FNC.beauty_predictive_mass
#print axioms Neal.FNC.one_lt_beauty_predictive_mass

-- Bostrom
#print axioms Bostrom.threads_pop
#print axioms Bostrom.rho_label
#print axioms Bostrom.predict_eq_cred
#print axioms Bostrom.cred_div_cred
#print axioms Bostrom.doomsday_census
#print axioms Bostrom.doomsday_address
#print axioms Bostrom.doomsday_code
#print axioms Bostrom.doomsday_address_cred
#print axioms Bostrom.doomsday_historyClass
#print axioms Bostrom.doomsday_mix
#print axioms Bostrom.one_lt_mixFactor_iff
#print axioms Bostrom.rho_census_eq_rho_address_div
#print axioms Bostrom.doomsday_bostrom
#print axioms Bostrom.doomsday_bostrom_cred
#print axioms Bostrom.doomsday_bostrom_census_ne_address
#print axioms Bostrom.presumptuous_address
#print axioms Bostrom.presumptuous_census
#print axioms Bostrom.presumptuous_mix
#print axioms Bostrom.presumptuous_code
#print axioms Bostrom.le_odds_code
#print axioms Bostrom.presumptuous_bostrom
#print axioms Bostrom.plan_census_cred
#print axioms Bostrom.plan_predict
#print axioms Bostrom.plan_census_zero
#print axioms Bostrom.lt_plan_census_cred
#print axioms Bostrom.plan_address_cred
#print axioms Bostrom.tendsto_plan_census
#print axioms Bostrom.lazyAdam_census
#print axioms Bostrom.eveCard_census
#print axioms Bostrom.eve_census_lt
#print axioms Bostrom.unpp_census_odds
#print axioms Bostrom.unpp_census
#print axioms Bostrom.unpp_address
#print axioms Bostrom.tendsto_unpp_census
