# Depth review: `SOA/Papers/` (26 modules, 13,715 lines)

Read-only review. I judged depth from the code: the statements, how long the proofs are, and what they use. I ignored the lanes' own assessments. `SOA/Bell/` is not covered.
Counts are over the **headline** theorems, meaning the ones each module docstring advertises, not every helper lemma.
D = deep, S = standard but shallow, R = renaming, definitional or a numeric instance, V = vacuous-ish.

## Overall picture

The cluster has three layers.

1. **A few real hubs.**
   - `DeSe/Rules`: the CC + Sync ⇒ Elga characterisation.
   - `Olum/Population`: a Chebyshev inequality for reverse regular (RR2) kernels.
   - `Grace/GreatFilter`: SIA and SSA filter shifts proved from Olum's inequality, plus a counterexample.
   - `Neal/FNC`: product-measure FNC and its dominated-convergence limit.
   - `Sandberg/Drake`: Jensen bounds and log-scale limits.
   - `Autodidactic/PrecedenceLimit`: Pólya martingale, almost-sure limit, variance of the limit.
   - `Autodidactic/LearningDynamics`: a conserved operator and the convergence counterexample.

   These contain proofs that are not forced by the definitions.
2. **Paper satellites that re-check a paper's numbers on a 3–4 centre Sleeping Beauty model.** These are Dorr, Titelbaum, Meacham, Bostrom/Hybrid, Arntzenius and most of Halpern. Almost every proof is `linear_combination`, `nlinarith` or `decide` on a hand-built finite model, or it applies a `DeSe.Rules` theorem to one instance. Dorr, Titelbaum, Meacham and Hybrid are about 1,700 lines between them, plus most of Halpern's 520. As stand-alone modules they add little beyond the instances.
3. **The same SIA/SSA-on-a-population result built several times over.** Doomsday and the Presumptuous Philosopher appear in Bostrom/Canon (ℚ bridges) and again in Olum (ℝ≥0∞ `PopulationModel`). The address/census world posteriors appear in Olum and again in Mariven. SIA itself is defined three times (`Armstrong.Impossibility.Setup.sia`, `Problems.Temporal.sia`, `Olum.PopulationModel.sia`). The FNC core is copied between `SOA/FNC.lean` and `Papers/Neal/FNC.lean`.

**Genuine source errors found.** These justify keeping the modules even where they are shallow.

| Module | Error found | Material? |
|---|---|---|
| Armstrong/Impossibility | `inert_not_three_quarters`: the footnote numbers 3/4, 1/4, 1/4 sum to 5/4 and are inconsistent with the desiderata | yes (internal inconsistency) |
| Armstrong/Impossibility | `chosen_sia_billion`: heads and tails swapped in "a billion" | slip |
| Armstrong/DSIA | `sum_qObs_mul_inv_anchorRatio_example`: post III's claim is about `E[1/D]`, the footnote proves `E[D] = 1`, and `E[1/D] = 9/8` | likely slip; the module itself only says "possibly" |
| Halpern | `r2_untold`: the arXiv text says 1/2; the correct value is `(1-α)/(2-α)` | slip, conclusion unaffected |
| Bostrom/Hybrid | `highRoller_source`: note 13's `2/1,000,002` is off by a factor of 2 | immaterial |
| DraperPust | `footnote5_table`: note 5's modified book fails for the evidential valuation of their own §3 | **material gap** |
| Sandberg/Drake | `bayes_printedPoisson_le`: the §4.0.2 likelihood is misprinted (detection instead of non-detection) | misprint, moves the update the wrong way |
| Grace | `counter_siaProb_lt`: with a dependent prior the SIA shift reverses | qualifies the claim; not a slip |
| Autodidactic | the literal Precedence rule locks in on its first outcome; Eq. 79 leaves so(N) | substantive critique of the paper |

## Per-module table

| Module | lines | D/S/R/V | Verdict | One-line reason |
|---|---|---|---|---|
| Armstrong/Impossibility | 1573 | 0/6/8/0 | **KEEP core, DEEPEN, trim** | `no_desiderata` follows in 4 lines from `forced`, which solves 2 linear equations. `sum_occurs_mul_multiplier_eq_one` is the real general obstruction. About 600 lines are DSB `count_*` `decide` lemmas plus the `haltTheory`/bridge glue to `Temporal`. Two real slips. |
| Armstrong/DSIA | 262 | 0/5/5/0 | **MERGE → `SOA/Infinite.lean`** (its only importer) | Simpson-index identities of 4–10 lines each. The anchor examples are numerals. Keep the 9/8 witness of the post III slip. |
| Arntzenius/Reflections | 191 | 0/3/2/0 | **MERGE → Betting / Hybrid** | `variable_stakes` is `1/2·(-2)+1/2·2=0`. `accepts_iff_iff` is 2-D linear algebra. `monday_values` is an instance of `Hybrid.doubleHalfer_iff`. |
| Autodidactic/CubicLoop | 121 | 0/2/0/0 | **MERGE** into one Autodidactic file | Correct and honest, a few lines of matrix transposition. The finding about the paper (Eq. 79 leaves so(N)) is worth keeping as a lemma. |
| Autodidactic/LearningDynamics | 335 | 1/4/0/0 | **KEEP, DEEPEN** | `tendsto_of_norm_lt_one` (77 lines: conserved operator, exponential decay, limit, distance from isometries) is real. Existence of trajectories from the open set is assumed through `IsRBMFlow`. |
| Autodidactic/Precedence | 280 | 0/3/2/0 | **MERGE → PrecedenceLimit** | `seqProbFrom_eq` (exchangeable rising-factorial formula) is S. `exploreRule_not_exchangeable` is a counterexample. |
| Autodidactic/PrecedenceLimit | 500 | 3/3/0/0 | **KEEP, DEEPEN** | Martingale, a.s. convergence, exact variance of the limit, not a.e. constant. Genuine. It stops short of the actual theorem, the Beta limit law. |
| Autodidactic/Variety | 288 | 0/3/2/0 | **MERGE/trim** | `variety_eq_max_iff` is engineered: distinguishability is ≤ 1 with = 1 iff distinguishable at radius 1, so "max iff all pairs distinguishable" is `sum_eq_sum_iff_of_le`. `example6` is `decide`. |
| Bostrom/Canon | 929 | 0/6/10/0 | **MERGE general part → Olum; keep numerals as examples** | `doomsday_census` and `doomsday_address` are `simp; ring` on ℚ bridges, twins of `Olum.ssa_birthRank` and `sia_birthRank`. Presumptuous Philosopher, flatCode and UN++ are numeric. `one_lt_mixFactor_iff`, `tendsto_plan_census` and `tendsto_unpp_census` are S. |
| Bostrom/Hybrid | 506 | 0/5/5/0 | **MERGE → DeSe instances file** | `doubleHalfer_iff`, `told_prob_le_half` and `halting_ge_tuesday` are linear algebra on a 4-stage model. Note-13 slip (immaterial). |
| Briggs/DutchBooksGeneral | 253 | 0/3/3/0 | **DEEPEN** | `exists_dutchBook_iff`: ⇒ is linearity of expectation, ⇐ is a one-bet construction. The module itself names the missing deep part: a Farkas converse for general W. |
| DeSe/Rules | 884 | 2/8/6/0 | **KEEP (hub)** | `world_eq_elga_of_CC_of_sync` and `not_CC_RL_of_regular` are real characterisations. `world_eq_ht_of_RL_of_sync` is near-R, because `SyncPrinciple` is defined as "agrees with `ht` on synchronous sets", so `ht_sync` is true by construction. `cc_CC` and the `*_apply`/`*_world` lemmas are R. |
| DeSe/Tagging | 256 | 0/4/3/0 | **KEEP (or fold into Rules)** | `world_tagged_of_sync` and `sureThing_fails_of_not_uniform` are general, but short consequences of Rules. |
| Dorr/Variant | 389 | 0/3/5/0 | **MERGE → DeSe instances** | `pentad` is the same inequality as `Titelbaum.lt_of_LC` (twin). `dorr_argument` is `linear_combination` on 4 weights. `lewis_not_supervenient` is the one interesting observation. |
| DraperPust/DutchBook | 288 | 0/5/4/0 | **KEEP (finding), MERGE into a betting-literature file** | Everything goes through `Betting.exists_book_iff`. `causal_value`, `evidential_value` and `footnote5_bet` are `norm_num`. Keep it for the note-5 gap. |
| Grace/GreatFilter | 580 | 2/4/4/0 | **KEEP** | `sum_prior_le_siaProb_kernel` (via Olum's RR2 Chebyshev inequality) and `sum_prior_le_ssaProb_indep` (53 lines) carry real content. `counter_siaProb_lt` earns its place. The blog/pair/indep models are instances. |
| Halpern/Asynchrony | 520 | 0/5/5/0 | **KEEP slim, MERGE instances** | Lemma 3.1 is proved twice (`elgaCred_eq_htCred_iff` here and `DeSe.elga_world_eq_ht_world_iff`). Theorems 4.2/4.3 are S. The R₂ slip is genuine (`r2_untold`). The books duplicate `Betting`. |
| Incubator/Machine | 739 | 0/4/8/1 | **DEEPEN/trim** | The `Primrec` and `M_eq_sum` engineering is S. The `M_wake_*` table is 7 near-copies. `universal_thirder_and_halfer` is V for SB purposes; the README says it carries no SB content. `inc_*` tape lemmas duplicate `Measure.lean` (README flags this). |
| Mariven/MultiplicityPumping | 717 | 0/8/4/0 | **KEEP slim; MERGE bridges → Olum/SizeBias** | Every result is an instance of `SizeBias`. `worldPosterior_address`/`census` twin Olum's `posterior_address`/`census`. `abs_address_shift_le` (a Cauchy–Schwarz-type bound) is the best of it. The worked example is numerals. |
| Meacham/Compartmentalized | 642 | 0/6/8/0 | **MERGE → DeSe instances** | `meacham_account`, `elga_account` and `lewis_account` are instances. The Many-Brains, Sadistic and Up-and-Down limits are `pn/(pn+1-p) → 1` with `exists_nat_gt`. `upDown_lewis` is a telescoping induction (S). |
| Muller/Exotic | 633 | 0/5/6/0 | **DEEPEN or trim** | `cond_mixture_hosted` and `posterior_hosted` hold by construction, as the module admits: every hypothesis is a multiple of φ. `ae_tendsto_posterior_host` is a one-line wrapper of `Kernel.ae_tendsto_posterior_one`. `share_hosted_div_share` is a `ring` identity. |
| Neal/FNC | 841 | 2/6/5/0 | **KEEP; delete twin `SOA/FNC.lean`** | `pi_someMatch`/`fncJoint_eq` (product measure) and `tendsto_fncPostOf` (dominated convergence to SSA+SIA) are real. The Beauty and Sailor values are instances. About 450 of its first 640 lines are copied verbatim in `SOA/FNC.lean` (diff: 182 differing lines). |
| Olum/Population | 828 | 2/8/3/0 | **KEEP (hub for SIA/SSA)** | `kernel_chebyshev` (78 lines, symmetrised double sum) and `tilt_kernel_ge` are D. `sia_birthRank`/`ssa_birthRank` are S. `godsCoinToss_*` are numerals. |
| Sandberg/Anthropic | 344 | 0/4/3/0 | **MERGE → Olum (or Drake)** | `sia_alone_le_inv_mean` is a 4-line instance of `normalizedRule_address`. The binomial sums are S. |
| Sandberg/Drake | 503 | 3/6/2/0 | **KEEP** | `tendsto_emptyProb_logScale`, `tendsto_lintegral_logScale_top` and `tendsto_emptyProb_logNormal` are genuine limit arguments. The Jensen bound and its sharpness counterexample are S. Misprint found. |
| Titelbaum/Technicolor | 313 | 0/4/4/0 | **MERGE → DeSe/Tagging** | `titelbaum_14`/`16` are arithmetic on 4 valuations. `lt_of_LC` is Dorr's `pentad` (twin). `technicolor_of_sync`, `t05_of_CC_of_sync` and `relevanceLimiting_false` are one-line applications of Rules and Tagging. |

Totals over headlines: **D 17, S 128, R 109, V 1.** The V is Incubator's `universal_thirder_and_halfer`. Roughly 60% of the D's sit in four files: Olum, Grace, Drake and PrecedenceLimit.

## Duplicated constructions and twin definitions

1. **FNC core.** `SOA/FNC.lean` (807 lines) and `SOA/Papers/Neal/FNC.lean` (841 lines) share `matchProb`, `pi_someMatch`, `fncJoint_eq`, `fncPost_eq_fncPostOf`, `tendsto_fncPostOf`, `tendsto_fncPostOf_pow` and more, almost verbatim. The README says the toy stays "until `Infinite` is ported"; `Infinite.lean` is its only importer.
2. **Doomsday / SIA–SSA cancellation.**
   - Bostrom/Canon: `doomsday_census`, `doomsday_address`, `doomsday_address_cred`, on ℚ `Bridge` + `Lineage` populations.
   - Olum: `ssa_birthRank`, `sia_birthRank`, on an ℝ≥0∞ `PopulationModel`. Same theorem, different number system and framework.
3. **The address/census world posterior.** Olum `posterior_address`/`posterior_census` and Mariven `worldPosterior_address`/`worldPosterior_census`. Separately, Olum's `tilt` and `Stream.SizeBias.sizeBiased`, bridged after the fact by `Mariven.tilt_eq_sizeBiased`.
4. **SIA defined three times**:
   - `Armstrong.Impossibility.Setup.sia`, inside its own `Setup` framework with `count`/`life`/`present`;
   - `Problems.Temporal.sia`;
   - `Olum.PopulationModel.sia`.

   Impossibility then spends ~400 lines (`sia_eq`, `sureTheory_eq_streamTheory`, `haltTheory_*`, `ofReal_rhoAll_eq_mixture`) bridging its `Setup` back to `Temporal`.
5. **Presumptuous Philosopher / many brains.** Bostrom `presumptuous_address` and Meacham `alts_elga`/`manyBrains` are both "SIA multiplies odds by the population ratio" on two worlds.
6. **Lemma 3.1.** `DeSe.elga_eq_ht_iff` / `elga_world_eq_ht_world_iff` and `Halpern.elgaCred_eq_htCred_iff`.
7. **The pentad inequality.** `Dorr.pentad` and `Titelbaum.lt_of_LC`. Titelbaum's own docstring says so.
8. **Dutch-book criteria.**
   - The engine: `Problems.Betting.exists_book_iff`, two worlds.
   - Its users: `DraperPust.ddb_iff`, `DraperPust.conditional_*_iff`, `Arntzenius.sundayPolicy_iff`/`accepts_iff_iff`, and Halpern's `FairBook` books.
   - A separate general-W characterisation: `Briggs.exists_dutchBook_iff`.

   Four modules restate the same 2-world linear criterion.
9. **Incubator tape lemmas.** The `inc_*` lemmas duplicate `Measure.lean`; the README already flags this.

## Top 10 deepen-or-delete actions, ranked by value

1. **Delete `SOA/FNC.lean`.** Port `SOA/Infinite.lean` to `SOA.Papers.Neal.FNC`, or lift the shared FNC core into one module both import. That removes about 800 duplicated lines in one step, and the Neal file already carries the D results.
2. **Make Olum's `PopulationModel` (+ `SizeBias`) the single home for SIA/SSA on populations.**
   - Restate Bostrom/Canon's `doomsday_census`/`doomsday_address`/`presumptuous_*` as corollaries of `ssa_birthRank`/`sia_birthRank` and keep only the numeric instances (1000/19, 10⁻¹², UN++).
   - Prove the address/census world posterior once, so that Mariven's `worldPosterior_*` and `tilt_eq_sizeBiased` collapse.
   - Fold Sandberg/Anthropic into it.

   Expect about 1,000 fewer lines and no loss of content.
3. **DEEPEN PrecedenceLimit: prove the limit law is `Beta(a true, a false)`.** The current headline is the variance, which is only the second moment of the theorem that should be there. All moments of the limit follow from the martingale already in place (`seqProb` gives the rising-factorial moments), so moment determinacy on [0,1] pins the law. This turns "converges to a random law" into "converges to exactly this law", the content of the Pólya/de Finetti theorem.
4. **DEEPEN Armstrong/Impossibility into an iff, then trim.**
   - The theorem: for a `Setup` with a Sunday history `g` and an exclusive, exhaustive, non-anthropic family `F`, the Desiderata are satisfiable **iff** the multiplier system `∑_{f∈F, f occurs in w} x_f = 1` (for every w) has a strictly positive solution.
   - `sum_occurs_mul_multiplier_eq_one` is already the ⇒ direction, and the ⇐ direction is `Theory.ofWeights`.
   - `no_desiderata`, `desiderata_census_ofSplit`, `desiderata_symmetric`, `desiderata_birth` and `inert_constraint` all become instances.
   - Then delete the DSB `count_*` `decide` lemmas that the iff makes redundant, and move the `haltTheory`/bridge section (≈ lines 740–1240) into `Problems/ElgaLewis`/`Temporal`, where the bridge framework lives.
   - Keep both slip theorems.
5. **DEEPEN Briggs with the Farkas converse for finite W, then merge the betting satellites.**
   - The theorem: for each state `s`, a linear acceptance rule `d · u > 0` is immune at thirder odds iff `d` is a nonnegative multiple of the thirder vector `(cr w · n w s)_w`.
   - The module itself names this as the missing step. Mathlib has the finite-dimensional Farkas lemma.
   - Then `Problems.Betting.exists_book_iff`, `Arntzenius.sundayPolicy_iff`, `DraperPust.ddb_iff` and `DraperPust.conditional_*_iff` become instances.
   - Merge Arntzenius, DraperPust, Briggs and Halpern's books into one betting-literature file. Keep `footnote5_table` (the note-5 gap), delete `variable_stakes`.
6. **Collapse the DeSe satellites into `DeSe/Rules` + `DeSe/Tagging` + one `DeSe/SleepingBeautyInstances` file.**
   - Dorr, Titelbaum, Meacham, Bostrom/Hybrid and the instance half of Halpern are each 300–650 lines of finite-model arithmetic or one-line applications.
   - Delete the twins: `Titelbaum.lt_of_LC` (keep `Dorr.pentad`) and `Halpern.elgaCred_eq_htCred_iff` (derive it from `DeSe.elga_world_eq_ht_world_iff`).
   - Keep the slips as named examples: `r2_untold`, `highRoller_source`.
   - Estimated ~2,500 → ~1,100 lines with no theorem lost.
7. **Fix the engineered definition in `DeSe/Rules`.** `SyncPrinciple` is defined as "agrees with `ht` on synchronous sets", which makes `ht_sync` a tautology and `world_eq_ht_of_RL_of_sync` near-definitional.
   - Restate it as Bayes on worlds for any Sync information set: the prior conditioned on `K.worlds`, with no reference to `htMass`.
   - Prove `ht_sync` as a lemma.
   - Strengthen `elga_reflection`/`ht_reflection` to the nested-or-disjoint case of Halpern's Theorem 4.3. That is the D result the module currently stops short of, as its own fidelity note says.
8. **Incubator: remove the V headline and dedupe.**
   - Demote `universal_thirder_and_halfer`. It is the generic `universal_cond_unconstrained` applied to a 3-symbol machine and says nothing about Sleeping Beauty.
   - Replace the seven `M_wake_*` near-copies with one lemma through `M_eq_sum`.
   - Delete the `inc_*` tape lemmas in favour of `Measure.lean`.
   - What should remain as the headline is `cond_eq_labelPost` plus `M_incubator_eq_joint`.
9. **DEEPEN LearningDynamics.** Prove that a solution of Eqs. 16–17 exists (local Picard–Lindelöf, then global via the conserved operator and the decay bound) for every initial datum in the open set `{‖C‖ < 1}`. That discharges the `IsRBMFlow` hypothesis and closes the gap the module admits: "existence from the whole set not formalised". Then merge Precedence, Variety and CubicLoop into one Autodidactic file. `variety_eq_max_iff` is S because of how distinguishability is defined; keep it as a lemma, not a headline.
10. **Muller/Exotic and DSIA: trim to what is not true by construction.**
    - Muller: delete or demote the by-construction results and the one-line wrapper (`cond_mixture_hosted`, `posterior_hosted`, `share_hosted_div_share`, `ae_tendsto_posterior_host`). Keep `sum_posterior_hosted_le` + `sum_mul_twoPowNeg_KP_le` (the Kraft bound on counting simulations) and the Boltzmann `ae_tendsto_posterior_planet`.
    - DSIA: fold into `Infinite.lean`, its only importer, keeping `dsiaPost_errors`, `simpson_tsum_*` and the 9/8 witness.

**Keep untouched:** Olum's `kernel_chebyshev`/`tilt_kernel_ge`, Grace's RR2 and SSA-independence shifts and its counterexample, Drake's log-scale limits, Neal's `tendsto_fncPostOf`, and DeSe's `world_eq_elga_of_CC_of_sync`/`not_CC_RL_of_regular`. These are where the cluster's depth actually is.
