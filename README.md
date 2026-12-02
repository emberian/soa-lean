# SOA: Algorithmic Probability, Embedded Agency, Quantum Boundaries, and Anthropics in Lean 4

[![build](https://github.com/emberian/soa-lean/actions/workflows/build.yml/badge.svg)](https://github.com/emberian/soa-lean/actions/workflows/build.yml)

`soa` is a machine-checked Lean 4 development (`v4.36.0`, Mathlib `v4.36.0`, 125 modules) of **algorithmic probability and Kolmogorov complexity** built from scratch on fair-coin monotone and prefix machines, together with applications to **universal agency (AIXI, Joint AIXI, Reflective Oracles)**, **embedded agency and infra-Bayesian physicalism**, **computational boundedness (epiplexity, CEGIS, Koppel sophistication)**, **quantum observer boundaries and shared-record geometry**, **branching cosmological selection**, and **anthropic reasoning**.

Every module compiles without `sorry` or `native_decide`, and every `#print axioms` check across the library depends solely on `[propext, Classical.choice, Quot.sound]`. Full proof-omitted declaration signatures are indexed in [`STATEMENTS.md`](STATEMENTS.md), and layer dependency rules are documented in [`ARCHITECTURE.md`](ARCHITECTURE.md).

## Building

```bash
lake exe cache get
lake build SOA
```

---

## Overview by Layer

### 1. Algorithmic Probability, Complexity & Automation (`SOA/Solomonoff/`)

Mathlib currently contains `Nat.Partrec` and `Primrec` but no Kolmogorov complexity or Solomonoff induction. `SOA/Solomonoff/` develops the theory from first principles:

| Module | Main Formalised Results |
|---|---|
| `Basic.lean`, `Universal.lean`, `Measure.lean`, `Combinators.lean` | Monotone machines (`MonoMachine α`) on fair-coin Cantor space, Solomonoff's semimeasure `M`, explicit `Primrec` universal machine (`exists_universal`) from `Nat.Partrec.Code.evaln`, invariance (`Universal.mutual_dominance`), `switch` combinators, equivalence with prefix-free program sums (`M_eq_tsum_of_programMachine`) |
| `Tactic.lean` | Custom `TacticM` elaborators `primrec_tac` and `computable_tac` automating `Primrec`/`Primrec₂`/`Computable`/`Computable₂` synthesis over products, arithmetic, `List`/`Option`/`Sum` operations, and context hypotheses |
| `Levin.lean`, `Semicomputable.lean`, `KmStandard.lean` | **Levin's semimeasure theorem for any `Primcodable` alphabet** (`exists_monoMachine_M_eq_iff_tsum_le`); equivalence of `LowerSemicomputable` with standard rational approximations; equivalence of cylinder complexity `Km` with textbook r.e. monotone complexity up to $O(1)$ (`Universal.Km_le_and_le`) |
| `KraftChaitin.lean`, `Coding.lean`, `Complexity.lean`, `PrefixUniversal.lean` | Online computable **Kraft–Chaitin allocator** (`exists_code`, `computable_code`); **Levin's coding theorem** (`Universal.twoPowNeg_KP_le_M_and_M_le`) and `KP = KU + O(1)` (`Universal.KP_le_KU_and_KU_le_KP`); why program-then-stream machines cannot be monotone-universal |
| `DiscreteSemimeasure.lean`, `ConditionalComplexity.lean`, `SymmetryOfInformation.lean`, `Prefix/*` | Conditional prefix complexity; conditional coding theorem (Gács 1.6.13); **symmetry of information** $K(x,y) = K(x) + K(y \mid x, K(x)) + O(1)$ in both directions (`symmetry_of_information`); Gács's description-count theorem $2^{n - K(x,n)}$ (`Prefix/DescriptionCount.lean`); algorithmic mutual information |
| `Pinsker.lean`, `Convergence.lean`, `Merging/*`, `LDependence.lean` | Binary and finite-alphabet Pinsker inequalities; **$k$-step Solomonoff convergence** $\sum_n \mathbb{E}[d_{\mathrm{TV}}^2] \le 2k\ln(1/c)$ (`sum_expectedSqBlockDist_le`) and sharp 1-step bound $\ln(1/c)/2$ (`sum_expectedSqError_le`); **Blackwell–Dubins merging** under $P \ll Q$ (`ae_tendsto_condVariation`); Leike–Hutter one-shot $L$-dependence (`cond_switch_error`) |
| `Randomness/*` | Universal Martin-Löf tests; **Levin–Schnorr theorem** (ML-random $\iff K(\omega_{1..n}) \ge n - O(1) \iff Km \ge n - O(1)$); **Chaitin's $\Omega$** for every maximal semimeasure (`OmegaSemimeasure.lean`); quantitative Chaitin incompleteness (`QuantIncompleteness.lean`); Hutter–Muchnik off-sequence and **on-sequence non-convergence** along ML-random streams (`OnSequence.lean`) |
| `Muller.lean`, `Muller/*`, `Search/Levin.lean` | Müller's *Law without law* (*Quantum* 2020): persistence of regularities, encoding invariance, algorithmic prior measure `algPriorMeasure`, and emergence of objective reality (`Muller/Emergence.lean`); **Levin universal search** (`levin`, `levinSearch_partrec`) |

---

### 2. Universal Agency, Joint AIXI & Reflective Oracles (`SOA/Agency/`)

Extends passive sequence prediction to chronological action-percept interaction, selected-bit prediction, embedded joint action-percept priors, and reflective game-theoretic equilibrium:

| Module | Main Formalised Results |
|---|---|
| `Chronological.lean` | Wood–Sunehag–Hutter (2011) **chronological semimeasure duality** (`dual`, `dualSeq`, `env`) factoring interaction probabilities into environment $\nu$ and policy $\pi$; **chronological Levin theorem** (`exists_chronMachine_chronM_eq`); universal chronological prior `ξAI` dominance (`ξAI_dominates`); finite-horizon Bellman `value`/`optPolicy` (`policyValue_optPolicy`), optimality under stochastic policies (`policyValue_le_optPolicy_of_measure`) or nonnegative rewards, and defective-policy self-termination pathology under negative rewards (`defective_policy_beats_measure_of_neg_reward`) |
| `SelectedBits.lean` | **Lempp–Miller–Ng–Turetsky theorem** (`Universal.tendsto_discrete_div_M_zero`): $D(x)/M_U(x) \to 0$ along every infinite stream for every discrete LSC semimeasure $D$, proved via a bounded-credit cascade semimeasure; **Lattimore–Hutter–Gavane / Wyeth–Hutter Thm 10** (`Universal.tendsto_normPred_selected_bits`): normalized Solomonoff prediction converges to $1$ on any computably selected subsequence of computably predictable bits (with non-computable failure witness `not_tendsto_normPred_one_without_computable_predictor`) |
| `JointAIXI.lean` | **Wyeth & Hutter (2025, arXiv:2505.17882) *Joint AIXI***: `jointEnv`, `normJointEnv`, and `envMixture`; **Thm 11** (`Universal.tendsto_normJointEnv_det_env`: deterministic action-dependent environments learned along *all* action sequences $a : \mathbb{N} \to \mathrm{Bool}$); **Thms 6–8** (`exists_echo_not_tendsto_cond`, `exists_mlRandom_tendsto_jointEnv_echo_zero`, `not_chronDominates_jointEnv_ξAI`); **Footnote 2** (`exists_monoMachine_not_lowerSemicomputable_env_M`: $\mathrm{env}(M_T)$ need not be LSC); Twin Prisoner's Dilemma embedded vs decoupled separation (`twin_prisoners_dilemma_separation`) and self-dogmatic grain-of-truth trap (`self_dogmatic_grain_of_truth_trap`) |
| `Reflective.lean` | Combinatorial **Kuhn–Sperner lemma** (`odd_card_panchromatic_kuhnSimplex`) and **$m$-dimensional Brouwer fixed-point theorem** (`exists_fixedPoint_iccCube`, `exists_fixedPoint_pi_icc` for `[Fintype ι]`), lifted via Tychonoff compactness to **Fallenstein–Taylor–Vamplew (2015) Reflective Oracles** (`exists_reflectiveOracle`, liar fixed point `reflective_liar_eq_half`, lossless universal reflective measure `reflectiveM` and chronological `reflectiveChronM_dominates`, incomplete-model interval KL projection bound `sum_expectedSqIntervalDist_le`); computable Grain-of-Truth impossibility (`no_computable_symmetric_grain_of_truth`); **Nash's theorem** (`exists_nashEquilibrium`), mutually quined embedded Nash (`reflective_agents_play_nash`, `exists_reflective_nash`), and **Leike–Taylor–Fallenstein (2016) Multi-Agent Reflective Grain of Truth & Kalai–Lehrer Regret** (`grain_of_truth_in_reflectiveGrainPrior`, `kalai_lehrer_repeated_game_regret_le`, `reflective_grain_of_truth`, `ae_mergesAlong_reflective_game`) |

---

### 3. Embedded Worlds, Causal Self-Location & Infra-Bayesian Physicalism (`SOA/Embedded/`)

| Module | Main Formalised Results |
|---|---|
| `OntologicalWorld.lean` | **Müller & Riedel (2025, arXiv:2508.16245) *How can there be a shared world?***: multi-observer world sharing (`ae_joint_world_sharing`), probabilistic zombie & complexity bounds (`probabilistic_zombie_lower_bound`, `complexity_lower_bound_of_agreement`, `horizon_zombie_breakdown`); interactive **`PublicChannel`** intersubjective convergence (`ae_intersubjective_public_prediction`); general $L^2$ martingale filtration convergence (`tendsto_l2_condExp_filtration`) yielding **bounded-precision & refining-report Bayesian agreement** (`l2_disagreement_le_of_bounded_precision_reports`, `ae_no_i_o_disagreement_of_refining_reports`) |
| `CausalSelfLocation.lean` | Coordinate-free causal `SiteWorld` (`coneMachine`): permutation invariance of slot and census emission (`M_coneMachine_swap`, `credHeads_coneMachine_eq`), cloned `[1/3, 1/2]` machine-dependence (`cloned_regime_cred_bounds`, `exists_cloned_machine_strictly_between`) vs **complexity-enriched Sailor's Child separation** (`sailor_cred_sub_third_le`, `sailor_strictly_lt_cloned_beauty`), unified with `SOA.Problems.BeautySailor` (`siteEmit_sailor_eq_beautyEarly`, `beautySailor_bare_tokens_cloned_regime`, `beautySailor_enriched_cones_thirder_limit`) |
| `InfraPhysicalism.lean` | **Kosoy & Appel Infra-Bayesian Physicalism**: concave monotone `InfraDist` over `World → ℝ`, nirvana non-equivariance (`nirvana_not_shift_equivariant`), **Legendre–Fenchel dual representation** (`eval_eq_iInf_dualPenalty`), bridge pushforward (`Bridge.transform`) achieving **dominance without $2^{-K(\text{locator})}$ penalty** (`dominance_without_locator_cost` vs `cartesian_locator_penalty_contrast`), **multiplicity-pumping immunity** (`pumping_zero_leverage`, contrasted directly with SIA pumping on `SOA.Stream.Example.pumped` in `sia_pumping_vs_infra_immunity`), and CDT vs UDT in Newcomb (`newcomb_udt_strictly_beats_cdt`) |

---

### 4. Bounded Induction, Epiplexity, CEGIS & Sophistication (`SOA/Bounded/`, `SOA/Papers/Autodidactic/`)

| Module | Main Formalised Results |
|---|---|
| `Bounded/TimeBoundedMDL.lean` | **Finzi, Qiu, Jiang, Izmailov, Kolter & Wilson (2026, arXiv:2601.03220) *From Entropy to Epiplexity***: two-part time-bounded MDL separating structural `epiplexity` from random `timeEntropy`; `Dist.equivPMF : Dist α ≃ PMF α`, `pinsker_klDiv2`, and `progKP_equiv_KP` bridging `ProgramSpace` with Mathlib `PMF` and `Solomonoff.Coding`; subadditivity (`epiplexity_add_timeEntropy_le`); explicit length-doubling parity PRG creating emergent structure (`isTapePRG_parityPRG`, `timeEntropy_prg_sub_uniform_gt`); one-way permutation breakdown of order-invariant symmetry of information (`owp_breaks_symmetry_of_information`); Koppel sophistication and Bennett logical depth (`card_deep_seeds_lt`) |
| `Bounded/SporeFrontier.lean` | Prefix-machine `basinMass` strictly dominating shortest-program $2^{-KP}$ (`basinMass_univPrefix_bool_strict`); partial-recursive **CEGIS synthesizer** (`cegisSearch_partrec`, `cegisSearch_sound`) achieving exponential speedup over path-locked Levin `kt` (`cegis_exponential_separation`); resource-bounded physics takeover under `kt` and Schmidhuber's speed prior (`physics_takeover_kt`, `physics_takeover_speedPrior`); `Consequencer` mutual-information retention (`consequencer_mutualInfo_ge`) |
| `Papers/Autodidactic/Variety.lean` | **Barbour–Smolin neighborhood variety** (*The Autodidactic Universe*, arXiv:2104.03902 Eq. 109): maximal variety forces graph asymmetry (`isAsymmetric_of_variety_eq_max`), yet **$G(n, 1/2)$ random graphs asymptotically maximize variety with probability $\to 1$** (`tendsto_maxVarietyFraction_one`) while remaining algorithmically incompressible and **Koppel-unsophisticated ($\le O(\log N)$)** under both untyped (`soph_encodeGraph_le_nine_of_incompressible`, `eventually_maxVariety_low_soph_fraction_gt`) and parameter-free typed total graph models (`eventually_maxVariety_low_typedGraphSoph_fraction_gt`) |

---

### 5. Quantum Boundaries, Friendliness & Shared-Record Geometry (`SOA/Quantum/`, `SOA/Bell/`)

| Module | Main Formalised Results |
|---|---|
| `Bell/*` | **Fine's theorem** (`Fine.lean`: global joint $\iff$ 8 CHSH inequalities), **Tsirelson's $2\sqrt{2}$ bound** (`Tsirelson.lean`), **Hall's $2+3M$ measurement-dependence bound** (`MeasurementDependence.lean`), **Hall–Branciard $D(q \parallel 3/4)$ minimal setting information** (`SettingInformation.lean`), and **algorithmic Bell independence** via Kolmogorov mutual information (`Algorithmic.lean`: `infoAbout_ge_of_extractor`, `exists_optimal_envStream`) |
| `Quantum/Instrument.lean` | Finite-dimensional density states, POVMs, **Naimark dilation** (`naimarkPVM_isProjective`, `naimark_bornProb_eq`), bipartite POVM Tsirelson bound (`abs_chsh_bipartitePOVM_le`, `prBox_not_bipartitePOVM`), Kraus/Davies–Lewis **quantum instruments** inducing Solomonoff stream semimeasures (`isSemimeasure_streamProb`, `normPred_streamProb_eq`), and Lüders measurement decoherence |
| `Quantum/LocalFriendliness.lean` | **Bong et al. (*Nature Physics* 2020) Local Friendliness** (`strict_hierarchy_localFriendliness`: Bell-local $\subsetneq$ LF$_{3,2}$ $\subsetneq$ No-Signalling; Extended Wigner's Friend quantum violation `quantum_violates_localFriendliness` at $2\sqrt{2} > 2$) and **Cavalcanti–Wiseman Noncontextual Friendliness** (`quantum_violates_noncontextualFriendliness`) |
| `Quantum/SelfEvidence.lean` | **Sandved-Smith, Fields, Doctor, Laukkonen & Hohwy (2026) *There is no self-evidence***: QRF boundary gauge invariance (`no_self_evidence_quantum`, with concrete $2\otimes 2$ entangling witness `entangling_boundary_witness`), **fixed-agent Stinespring bulk-isometry indistinguishability** (`fixed_agent_bulk_isometry_indistinguishability`) and **mixed-vs-pure cosmos indistinguishability** (`mixed_vs_pure_cosmos_indistinguishable`), classical Markov blankets, multi-step `DynamicalBlanket` sensory indistinguishability, `variationalFreeEnergy`, and cosmological post-selection signalling (`cosmological_detection_loophole`) |
| `Quantum/BlanketChronologicalBridge.lean` | Cross-pillar bridge proving `SelfEvidence.variationalFreeEnergy` (in bits) equals `Bounded.klDiv2` minus log model evidence (`variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb`) and embedding `DynamicalBlanket` into `Agency.Chronological` (`blanket_traj_eq_chronological_dual`, `policyValue_blanket_sensory_indistinguishability`) |
| `Quantum/SpectralGeometry.lean` | **Shared-record tensor geometry** (*Euclidean geometry in the asymptotic spectrum of tensors*, 2026, Part I): multipartite `PartyTensor`, GHZ/broadcast `sharedRecord` restriction preorder, Strassen `SpectralPoint` (`flatteningRank_isSpectralPoint`), 4-site square cut-rank direct-sum failure & CAT(0) violation (`cut_geomMean_not_additive`, `cut_metric_violates_cat0`), exterior-algebra CAR operators (`extContract_mul_extWedge_add`), Euclidean Gaussian mean width (`meanWidth_pair`, `meanWidth_triangle`), flat record-cost rigidity (`flatRecordCost_triangle_eq_half_perim`), and **convex-hull record duplication dichotomy** (`meanWidth_insert_eq_iff_mem_convexHull`: copying a record to observer $z$ has zero marginal geometric cost iff $z \in \mathrm{conv}(I)$) |

---

### 6. Branching Cosmological Selection & Anthropic Reasoning (`SOA/Selection/`, `SOA/Stream/`, `SOA/Problems/`, `SOA/Papers/`)

| Module | Main Formalised Results |
|---|---|
| `LinearAlgebra/PerronFrobenius*.lean` | **Perron–Frobenius** for primitive and irreducible nonnegative matrices (Collatz–Wielandt, strict spectral dominance, algebraic & geometric simplicity, geometric convergence $A^m / r^m \to v w^\top$, primitive stochastic ergodicity) |
| `Selection/GaltonWatson.lean` | Canonical measure-theoretic **multitype Galton–Watson branching processes**: extinction fixed points (`extinctProb_eq_one_of_perronRoot_lt_one`), Perron martingale $W_n = r^{-n} Z_n \cdot u$, **$L^2$ Kesten–Stigum**, and **weak-moment $L \log L$ Kesten–Stigum** (`extinctProb_lt_one_of_supercritical_llogL`, `ae_tendsto_gwZ_proportions_llogL`) via generation-dependent truncation $c r^n$ + Borel–Cantelli, with explicit infinite-variance witness (`llogL_infinite_variance_witness`) |
| `Selection/TimelessDAG.lean` | Resolvent $(I - \beta M)^{-1}$ vs finite-cutoff measures on branching observer DAGs, **Guth–Linde–Vanchurin youngness paradox** (`tendsto_youngness_age_ratio`), **Page–Garriga–Vilenkin metastability non-commutativity** (`metastable_limits_noncommuting`), and **sample-path stochastic timeless & youngness convergence** under both $L^2$ and $L \log L$ (`ae_tendsto_samplePath_timelessLaw_llogL`, `ae_tendsto_samplePath_type_youngness_ratio_llogL`) |
| `Selection/CosmologicalSelection*.lean`, `SpeedPrior.lean` | Smolin cosmological natural selection (parent-law size bias, spammer takeover bound $1 - N^*/\lambda$, mutation-vanishing concentration on fitness maxima); Schmidhuber's speed prior $S(x) \le 2\cdot 2^{-Kt(x)}$ |
| `Stream/*` | Anthropic stream semimeasure foundations: **frozen posterior odds** (`posterior_div_posterior_of_eq`), `Validates` and total-variation validation, `componentWeight` vs hypothesis complexity (`HypothesisWeight.lean`, `EncodedBridge.lean`), size-bias covariance identity & Harris/FKG (`SizeBias.lean`, `Association.lean`), **Solomonoff normalization as next-step survival** (`Death.lean`: `normPred_mixture`, `normCond_eq_tsum`), single-observer existence filter equivalence (`Experiment.lean`), and **asymptotic frequency-forcing dichotomy** (`Dichotomy.lean`) |
| `Problems/*` | Temporal/forking observer stages (`Temporal.lean`, `Duplication.lean`, `Forgetful.lean`), Elga–Lewis `(E7)` incompatibility (`ElgaLewis.lean`), Dutch-book criteria (`Betting.lean`), `BeautySailor.lean`, `WorldReadingBridge.lean`, `ContentTestMixture.lean`, and equivalence with `Stream.posterior` (`StreamMixture.lean`: `ofReal_cred_eq_sum_posterior`) |
| `Papers/Armstrong/*`, `Briggs/*`, `Bostrom/*`, `Neal/*`, `DeSe/*`, `Olum/*`, `Grace/*`, `Sandberg/*`, `Mariven/*`, `Muller/*`, `Incubator/*`, `Autodidactic/*` | **Armstrong's impossibility theorem** (`Impossibility.lean`) & **Stiemke duality characterisation** (`Stiemke.lean`), anthropic decision theory (`ADT.lean`), infinite-world D-SIA (`InfiniteWorlds.lean`); **Briggs general Dutch-book iff** for linear/CDT (`no_dutchBook_linear_iff_thirder`) and evidential/EDT (`no_dutchBook_evidential_iff_halfer`, plus impossible-world counterexample `edt_impossible_world_immune_ne_halfer`); Bostrom canon & simulation trilemma; Neal finite & infinite FNC (`infinitePi_someMatch`); Halpern/Dorr/Titelbaum/Meacham/Draper–Pust/Arntzenius *de se* updating; Olum/Grace/Sandberg/Mariven/Müller population & Boltzmann-brain models; Pólya-urn Precedence & Picard–Lindelöf learning dynamics (`Autodidactic/*`) |

---

## License

Released under the [Apache-2.0 License](LICENSE).
