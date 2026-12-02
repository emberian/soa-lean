import SOA.Selection.GaltonWatson.Basic
import SOA.Selection.GaltonWatson.KestenStigumL2
import SOA.Selection.GaltonWatson.KestenStigumLLogL
import SOA.Selection.GaltonWatson.Extinction
import SOA.Selection.GaltonWatson.Spine

set_option autoImplicit false

/-!
# Stochastic Multitype Galton–Watson Processes and the $L^2$ and $L \log L$ Kesten–Stigum Theorems

For a multitype Galton–Watson process, the offspring matrix governs the expected population
and its Perron vectors determine the limiting type proportions. The connection to the deterministic
cosmological model is `MultitypeGW.integral_Z_eq_genR` in `SOA.Selection.TimelessDAG`.

## Main results

* `SOA.Selection.GaltonWatson.Basic`: $L^2$/Paley–Zygmund helpers, multitype PGF and minimal
  extinction fixed point (`pgf`, `extinctProb`), canonical construction on `Measure.infinitePi`
  (`gwMeasure`, `gwZ`), filtered `MultitypeGW`/`BoundedVarianceGW` interfaces, mean evolution
  (`integral_Z_eq_vecMul`), and subcritical extinction
  (`extinctProb_eq_one_of_perronRoot_lt_one`).
* `SOA.Selection.GaltonWatson.KestenStigumL2`: the nonnegative Perron martingale
  (`martingale_perronMartingale`), $L^2$ multitype Kesten–Stigum theorem
  (`BoundedVarianceGW.ae_tendsto_galtonWatson_perron`), and supercritical survival under finite
  second moments (`extinctProb_lt_one_of_supercritical`).
* `SOA.Selection.GaltonWatson.KestenStigumLLogL`: level-dependent truncation at `A * r ^ n` for the
  weak-moment $L \log L$ multitype Kesten–Stigum theorem (`tendsto_l1_perronMartingale_llogL`,
  `extinctProb_lt_one_of_supercritical_llogL`, `ae_tendsto_gwZ_perron_llogL`,
  `ae_tendsto_gwZ_proportions_llogL`), plus concrete non-vacuity and infinite-variance sharpness
  witnesses (`GaltonWatsonExample`).
* `SOA.Selection.GaltonWatson.Extinction` proves the branching law on offspring arrays,
  uniqueness of the nontrivial PGF fixed point, positive survival probability under first
  moments, and convergence of type proportions on survival under the $L \log L$ condition.
* `SOA.Selection.GaltonWatson.Spine` proves finite-horizon size bias, almost-sure collapse
  when the log moment fails, and the four equivalent conditions in `kesten_stigum_multitype_iff`.
  `GaltonWatsonExample.not_llogL_collapse_witness` realizes survival with almost-sure collapse.

## Convention Alignment with `SOA.LinearAlgebra.PerronFrobenius`

The `measureReal_*` theorems report real-valued probabilities under the canonical law `gwMeasure p`.

Throughout `SOA`, `M.IsPerronTriple r v w` means `M *ᵥ v = r • v` (`v > 0`, reproductive value),
`w ᵥ* M = r • w` (`w > 0`, asymptotic type proportions), and `w ⬝ᵥ v = 1`.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966) 1211–1223.
* T. G. Kurtz, *Inequalities for the law of large numbers*, Ann. Math. Statist. 43 (1972)
  1874–1883; R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of $L \log L$ criteria for mean
  behavior of branching processes*, Ann. Probab. 23 (1995) 1125–1138 (truncation at `A · r^n`).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Ch. V.
* H.-O. Georgii, E. Baake, *Supercritical multitype branching processes: the ancestral types of
  typical individuals*, Adv. Appl. Probab. 35 (2003) 1090–1110, §2.
-/

#print axioms SOA.Selection.pgf_extinctProb_eq
#print axioms SOA.Selection.extinctProb_le_of_fixedPoint
#print axioms SOA.Selection.gwMeasure_single_eq_extinctSeq
#print axioms SOA.Selection.gwMeasure_eventually_eq_zero
#print axioms SOA.Selection.canonical_multitypeGW
#print axioms SOA.Selection.canonical_boundedVarianceGW
#print axioms SOA.Selection.MultitypeGW.integral_Z_eq_vecMul
#print axioms SOA.Selection.extinctProb_eq_one_of_perronRoot_lt_one
#print axioms SOA.Selection.extinctProb_lt_one_of_supercritical
#print axioms SOA.Selection.extinctProb_lt_one_of_supercritical_llogL
#print axioms SOA.Selection.MultitypeGW.martingale_perronMartingale
#print axioms SOA.Selection.MultitypeGW.ae_tendsto_perronMartingale
#print axioms SOA.Selection.BoundedVarianceGW.tendsto_l2_perronMartingale
#print axioms SOA.Selection.BoundedVarianceGW.integral_perronLimit_eq
#print axioms SOA.Selection.BoundedVarianceGW.measureReal_perronLimit_pos_ge
#print axioms SOA.Selection.BoundedVarianceGW.ae_tendsto_galtonWatson_perron
#print axioms SOA.Selection.BoundedVarianceGW.ae_tendsto_proportions_on_pos
#print axioms SOA.Selection.tendsto_l1_perronMartingale_llogL
#print axioms SOA.Selection.integral_perronLimit_eq_llogL
#print axioms SOA.Selection.measureReal_perronLimit_pos_llogL
#print axioms SOA.Selection.ae_tendsto_gwZ_perron_llogL
#print axioms SOA.Selection.ae_tendsto_gwZ_proportions_llogL
#print axioms SOA.Selection.GaltonWatsonExample.supercritical_kesten_stigum_witness
#print axioms SOA.Selection.GaltonWatsonExample.subcritical_martingale_collapse_witness
#print axioms SOA.Selection.GaltonWatsonExample.llogL_infinite_variance_witness

#print axioms SOA.Selection.measurePreserving_gwShift
#print axioms SOA.Selection.indepFun_gwShift
#print axioms SOA.Selection.gwZ_single_succ_gwShift
#print axioms SOA.Selection.gwZ_gwSplice
#print axioms SOA.Selection.measurableSet_zeroGrowth
#print axioms SOA.Selection.preimage_zeroGrowth_gwSplice
#print axioms SOA.Selection.measurePreserving_gwSplice
#print axioms SOA.Selection.measureReal_zeroGrowth
#print axioms SOA.Selection.pgf_zeroGrowthProb_eq
#print axioms SOA.Selection.perronLimit_zero_ae_eq_zeroGrowth
#print axioms SOA.Selection.eq_extinctProb_of_pgf_fixedPoint
#print axioms SOA.Selection.measureReal_eventual_extinction
#print axioms SOA.Selection.measureReal_perronLimit_eq_zero
#print axioms SOA.Selection.ae_iff_perronLimit_pos_survival
#print axioms SOA.Selection.ae_tendsto_gwZ_proportions_on_survival
#print axioms SOA.Selection.extinctProb_lt_one_of_supercritical_firstMoment

#print axioms SOA.Selection.initSpinePMF
#print axioms SOA.Selection.spineStepPMF
#print axioms SOA.Selection.spineStepPMF_map_snd
#print axioms SOA.Selection.spineStepPMF_child_pos
#print axioms SOA.Selection.spineMeasure
#print axioms SOA.Selection.spineMeasure_eq_prod
#print axioms SOA.Selection.ae_spineZ_eq_nonSpineZ_add_single
#print axioms SOA.Selection.lintegral_spineZ_history
#print axioms SOA.Selection.spineMeasure_exists_perronMartingale_gt
#print axioms SOA.Selection.perronLimit_ae_eq_zero_of_not_hasLLogLMoment
#print axioms SOA.Selection.kesten_stigum_multitype_iff
#print axioms SOA.Selection.GaltonWatsonExample.not_llogL_collapse_witness
