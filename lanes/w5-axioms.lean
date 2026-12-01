import SOA.Papers.Grace.GreatFilter
import SOA.Papers.Sandberg.Drake
import SOA.Papers.Sandberg.Anthropic
import SOA.Papers.Muller.Exotic

open SOA.Stream SOA.Fermi

-- Olum / population
#print axioms kernel_chebyshev
#print axioms tilt_kernel_ge
#print axioms sum_le_tiltProb
#print axioms sum_mul_mul_le_of_antivary
#print axioms Experiment.Bridge.posterior_obs_singleton
#print axioms Experiment.posterior_obs_mix
#print axioms PopulationModel.posterior_address
#print axioms PopulationModel.posterior_census
#print axioms PopulationModel.posterior_mix
#print axioms PopulationModel.normalizedRule_address
#print axioms PopulationModel.normalizedRule_census
#print axioms PopulationModel.tilt_ssa_total
#print axioms PopulationModel.sia_of_pop_const
#print axioms PopulationModel.sia_birthRank
#print axioms PopulationModel.ssa_birthRank
#print axioms godsCoinToss_sia
#print axioms godsCoinToss_ssa
-- Grace
#print axioms FilterModel.sia_eq
#print axioms FilterModel.sia_div_sia
#print axioms FilterModel.sum_prior_le_siaProb_fixed
#print axioms FilterModel.sum_prior_le_siaProb_kernel
#print axioms FilterModel.sum_prior_le_siaProb_minFilter
#print axioms FilterModel.siaProb_eq_of_indep
#print axioms FilterModel.sum_prior_le_ssaProb_indep
#print axioms FilterModel.sum_prior_le_mixProb_indep
#print axioms FilterModel.ssaWeight_eq_of_scale
#print axioms blog_sia
#print axioms blog_siaProb_lateFilter
#print axioms counter_siaProb_lt
#print axioms pairModel_shift
#print axioms indepModel_ssa_shift
-- Sandberg–Drexler–Ord
#print axioms exp_neg_integral_le_emptyProb
#print axioms exp_neg_mul_measureReal_le_emptyProb
#print axioms emptyProb_le_measureReal_add
#print axioms exp_le_one_sub_div_pow
#print axioms not_emptyProb_le_exp_neg_integral
#print axioms tendsto_measure_logScale
#print axioms tendsto_emptyProb_logScale
#print axioms tendsto_lintegral_logScale_top
#print axioms tendsto_emptyProb_logNormal
#print axioms measure_le_bayes_of_antitone
#print axioms bayes_le_measure_of_monotone
#print axioms measure_le_bayes_poisson
#print axioms bayes_printedPoisson_le
#print axioms bayes_fallible
#print axioms le_fallibleWeight
#print axioms fallibleWeight_le_div
#print axioms GalaxyModel.sia_alone_eq
#print axioms GalaxyModel.ssa_alone_eq
#print axioms GalaxyModel.sia_alone_le_inv_mean
#print axioms GalaxyModel.sia_alone_le_ssa_alone
#print axioms GalaxyModel.sia_eq_ssa_alone
#print axioms GalaxyModel.sum_sia_alone
#print axioms GalaxyModel.sia_alone_ofSites
#print axioms GalaxyModel.sia_alone_ofSites_le
#print axioms exampleSites_sia
-- Müller §6
#print axioms cond_mixture_of_split
#print axioms cond_mixture_hosted
#print axioms posterior_hosted
#print axioms sum_posterior_hosted_le
#print axioms sum_mul_twoPowNeg_KP_le
#print axioms cond_mixture_shutDown
#print axioms normPred_mixture_shutDown
#print axioms shutDown_factor_lt_one
#print axioms normPred_M
#print axioms cond_mixture_openSimulation
#print axioms ae_tendsto_posterior_host
#print axioms isSemimeasure_after
#print axioms cond_mixture_boltzmann
#print axioms half_le_boltzmann_weight
#print axioms boltzmann_example
#print axioms ae_tendsto_posterior_planet
#print axioms SOA.Solomonoff.Universal.exists_M_eq_bare_add_hosted
#print axioms share_hosted_div_share
