# SOA: Algorithmic Probability, Embedded Agency, Quantum Boundaries, and Anthropics in Lean 4

[![build](https://github.com/emberian/soa-lean/actions/workflows/build.yml/badge.svg)](https://github.com/emberian/soa-lean/actions/workflows/build.yml)

`soa` is a machine-checked Lean 4 development (`v4.36.0`, Mathlib `v4.36.0`, 146 modules, package-wide `autoImplicit = false`) of **algorithmic probability and Kolmogorov complexity** built from scratch on fair-coin monotone and prefix machines, together with applications to **universal agency (AIXI, Joint AIXI, Reflective Oracles, active-inference Markov blankets)**, **embedded agency and infra-Bayesian physicalism**, **computational boundedness (epiplexity, CEGIS, Koppel sophistication)**, **quantum observer boundaries, Quantum Darwinism, and shared-record spectral geometry**, **branching cosmological selection**, and **anthropic reasoning**.

Every module compiles with `0` `sorry`, `0` `native_decide`, and `0` non-`module` warnings, and every `#print axioms` check across the library depends solely on `[propext, Classical.choice, Quot.sound]`. Full proof-omitted declaration signatures are indexed in [`STATEMENTS.md`](STATEMENTS.md), and layer dependency rules are documented in [`ARCHITECTURE.md`](ARCHITECTURE.md).

## Building

```bash
lake exe cache get
lake build SOA
```

---

## Overview by Layer

### 1. Foundations: Linear Algebra, Topology, & Algorithmic Probability (`SOA/LinearAlgebra/`, `SOA/Topology/`, `SOA/Solomonoff/`)

| Module | Main Formalised Results |
|---|---|
| `LinearAlgebra/PerronFrobenius*.lean`, `RankFactorization.lean` | **Perron–Frobenius** for primitive and irreducible nonnegative matrices (Collatz–Wielandt, strict spectral dominance, algebraic & geometric simplicity, geometric convergence $A^m / r^m \to v w^\top$, primitive stochastic ergodicity); field-agnostic `exists_rank_factorization`, `rank_kronecker`, `rank_fromBlocks_zero`, and projector rank additivity |
| `Topology/Brouwer.lean` | Mathlib-only combinatorial **Kuhn–Sperner lemma** (`odd_card_panchromatic_kuhnSimplex`), **$m$-dimensional Brouwer fixed-point theorem** (`exists_fixedPoint_iccCube`, `exists_fixedPoint_pi_icc` for `[Fintype ι]`), and probability-simplex retraction (`cubeToSimplex_retract`) |
| `Solomonoff/{Basic,Universal,Measure,Combinators}.lean` | Monotone machines (`MonoMachine α`) on fair-coin Cantor space, Solomonoff's semimeasure `M`, explicit `Primrec` universal machine (`exists_universal`) from `Nat.Partrec.Code.evaln`, invariance (`Universal.mutual_dominance`), `switch` combinators, equivalence with prefix-free program sums (`M_eq_tsum_of_programMachine`) |
| `Solomonoff/Tactic.lean` | Structural `TacticM` elaborators `primrec_tac` and `computable_tac` (deployed at 165+ sites across 35 modules), plus `primrec_of_fintype` and `computable_of_fintype` |
| `Solomonoff/{Levin,Semicomputable,KmStandard,KraftChaitin,Coding,Complexity,PrefixUniversal}.lean` | **Alphabet-general Levin semimeasure theorem** (`exists_monoMachine_M_eq_iff_tsum_le`); equivalence of `LowerSemicomputable` with rational approximations; equivalence of `Km` with textbook r.e. monotone complexity (`Universal.Km_le_and_le`); online computable **Kraft–Chaitin allocator** (`exists_code`, `computable_code`); **Levin coding theorem** (`Universal.twoPowNeg_KP_le_M_and_M_le`) and `KP = KU + O(1)` |
| `Solomonoff/{DiscreteSemimeasure,ConditionalComplexity,SymmetryOfInformation}.lean`, `Prefix/*` | Conditional prefix complexity; conditional coding theorem (Gács 1.6.13); **symmetry of information** $K(x,y) = K(x) + K(y \mid x, K(x)) + O(1)$ (`symmetry_of_information`); Gács's description-count theorem $2^{n - K(x,n)}$ (`Prefix/DescriptionCount.lean`); algorithmic mutual information |
| `Solomonoff/{Pinsker,Convergence,LDependence}.lean`, `Merging/*` | Binary and finite-alphabet Pinsker inequalities; **$k$-step Solomonoff convergence** $\sum_n \mathbb{E}[d_{\mathrm{TV}}^2] \le 2k\ln(1/c)$ (`sum_expectedSqBlockDist_le`) and sharp 1-step bound $\ln(1/c)/2$; **finite-alphabet Blackwell–Dubins merging** (`ae_tendsto_condVariation_of_ac`, `ae_mergesAlong_seq` over arbitrary `[Fintype α]`); Leike–Hutter one-shot $L$-dependence (`cond_switch_error`) |
| `Solomonoff/Randomness/*`, `Muller/*`, `Search/{Levin,CodeSpace}.lean` | Universal Martin-Löf tests; **Levin–Schnorr theorem**; **Chaitin's $\Omega$** for every maximal semimeasure; quantitative Chaitin incompleteness; Hutter–Muchnik on-sequence non-convergence (`OnSequence.lean`); Müller's *Law without law* (`Muller/Emergence.lean`); **Levin universal search** (`levin`, `levinSearch_partrec`) and prefix-code `CodeSpace` |

---

### 2. Universal Agency, Joint AIXI, Reflective Oracles, & Active Inference (`SOA/Agency/`)

| Module | Main Formalised Results |
|---|---|
| `Chronological/{Basic,Levin,Universal,Value}.lean` (umbrella `Chronological.lean`) | Wood–Sunehag–Hutter (2011) **chronological semimeasure duality** (`dual`, `dualSeq`, `env`), **chronological Levin theorem** (`exists_chronMachine_chronM_eq`), universal chronological prior `ξAI` dominance (`ξAI_dominates`), finite-horizon Bellman `value`/`optPolicy` (`policyValue_optPolicy`), and defective-policy self-termination pathology under negative rewards |
| `SelectedBits.lean` | **Lempp–Miller–Ng–Turetsky theorem** (`Universal.tendsto_discrete_div_M_zero`) via bounded-credit cascade; **Lattimore–Hutter–Gavane / Wyeth–Hutter Thm 10** (`Universal.tendsto_normPred_selected_bits`: normalized Solomonoff prediction converges to $1$ on computably selected predictable bits, with non-computable failure witness) |
| `JointAIXI.lean` | **Wyeth & Hutter (2025, arXiv:2505.17882) *Joint AIXI***: `jointEnv`, `normJointEnv`, `envMixture`; **Thm 11** (`tendsto_normJointEnv_det_env` along all action sequences $a : \mathbb{N} \to \mathrm{Bool}$); **Thms 6–8** (`exists_echo_not_tendsto_cond`, `exists_mlRandom_tendsto_jointEnv_echo_zero`, `not_chronDominates_jointEnv_ξAI`); **Footnote 2** (`exists_monoMachine_not_lowerSemicomputable_env_M`); Twin Prisoner's Dilemma separation and self-dogmatic grain-of-truth trap |
| `Nash.lean`, `ReflectiveOracle.lean`, `GrainOfTruth.lean` (umbrella `Reflective.lean`) | **Nash's (1951) theorem** (`exists_nashEquilibrium`, importing only `Topology.Brouwer`); **Fallenstein–Taylor–Vamplew (2015) Reflective Oracles** (`exists_reflectiveOracle`, `reflective_liar_eq_half`, lossless `reflectiveM`/`reflectiveChronM`, incomplete-model interval KL projection `sum_expectedSqIntervalDist_le`); computable Grain-of-Truth impossibility; mutually quined embedded Nash (`reflective_agents_play_nash`, `exists_reflective_nash`); and **Leike–Taylor–Fallenstein (2016) Multi-Agent Reflective Grain of Truth & Kalai–Lehrer Regret** (`grain_of_truth_in_reflectiveGrainPrior`, `kalai_lehrer_repeated_game_regret_le`, `reflective_grain_of_truth`, `ae_mergesAlong_reflective_game`) |
| `MarkovBlanket.lean`, `BlanketChronologicalBridge.lean` | Classical Markov blankets, `GenerativeEnv`/`GenerativeAgent` multi-step `DynamicalBlanket` sensory indistinguishability, and `variationalFreeEnergy`—bridged directly to `Bounded.Dist` (`variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb`) and `Agency.Chronological` (`blanket_traj_eq_chronological_dual`, `policyValue_blanket_sensory_indistinguishability`) with zero quantum dependencies |

---

### 3. Embedded Worlds, Causal Self-Location & Infra-Bayesian Physicalism (`SOA/Embedded/`)

| Module | Main Formalised Results |
|---|---|
| `OntologicalWorld.lean` | **Müller & Riedel (2025, arXiv:2508.16245)**: multi-observer world sharing (`ae_joint_world_sharing`), zombie probability & complexity bounds (`probabilistic_zombie_lower_bound`, `horizon_zombie_breakdown`), interactive **`PublicChannel`** intersubjective convergence (`ae_intersubjective_public_prediction`), and $L^2$ / a.s. refining-report Bayesian agreement (`tendsto_l2_condExp_filtration`, `l2_disagreement_le_of_bounded_precision_reports`, `ae_no_i_o_disagreement_of_refining_reports`) |
| `CausalSelfLocation.lean` | Coordinate-free causal `SiteWorld` (`coneMachine`): permutation invariance (`M_coneMachine_swap`, `credHeads_coneMachine_eq`), cloned `[1/3, 1/2]` machine-dependence vs **complexity-enriched Sailor's Child $1/3 + O(2^{-K})$ separation** (`sailor_cred_sub_third_le`, `sailor_strictly_lt_cloned_beauty`), unified with `SOA.Problems.BeautySailor` (`BeautySailorUnification`) |
| `InfraPhysicalism.lean` | **Kosoy & Appel Infra-Bayesian Physicalism**: concave monotone `InfraDist`, nirvana non-equivariance, **Legendre–Fenchel dual** (`eval_eq_iInf_dualPenalty`), locator-cost-free `dominance_without_locator_cost`, **multiplicity-pumping immunity** (`pumping_zero_leverage`, contrasted directly with SIA pumping on `SOA.Stream.Example.pumped`), and CDT vs UDT in Newcomb |

---

### 4. Bounded Induction, Epiplexity, CEGIS & Graph Sophistication (`SOA/Bounded/`, `SOA/Papers/Autodidactic/`)

| Module | Main Formalised Results |
|---|---|
| `Bounded/Dist.lean` | Finite-alphabet distributions (`Dist.equivPMF : Dist α ≃ PMF α`), Shannon/cross entropy, `klDiv2`, `pinsker_klDiv2`, marginals, `Dist.prodMarginal`, and `mutualInfo2` |
| `Bounded/TimeBoundedMDL.lean` | **Finzi, Qiu, Jiang, Izmailov, Kolter & Wilson (2026, arXiv:2601.03220) *From Entropy to Epiplexity***: two-part time-bounded MDL separating structural `epiplexity` from `timeEntropy`; subadditivity; explicit 3-bit parity PRG emergent structure (`isTapePRG_parityPRG`, `timeEntropy_prg_sub_uniform_gt`, sharpness `not_isTapePRG_parityPRG_four`); one-way permutation breakdown of symmetry of information (`owp_breaks_symmetry_of_information`) |
| `Bounded/SophisticationDepth.lean` | Koppel sophistication (`soph`, `timeSoph`, Lemma 29 collapse), dual-mode prefix-trimmed `progPrefixMachine` achieving bidirectional $O(1)$ equivalence `progKP_equiv_KP` with `SOA.Solomonoff.PrefixMachine.Optimal`, and Bennett's seeded slow-growth law (`card_deep_seeds_lt`) |
| `Bounded/SporeFrontier.lean` | Prefix-machine `basinMass` strictly dominating $2^{-KP}$; partial-recursive **CEGIS synthesizer** (`cegisSearch_partrec`, `cegis_exponential_separation`); resource-bounded physics takeover under `kt` and speed prior; `Consequencer` mutual-information retention (`consequencer_mutualInfo_ge`) |
| `Papers/Autodidactic/Variety.lean` | **Barbour–Smolin neighborhood variety** (`arXiv:2104.03902` Eq. 109): maximal variety forces asymmetry (`isAsymmetric_of_variety_eq_max`), yet **$G(n, 1/2)$ random graphs asymptotically maximize variety with probability $\to 1$** (`tendsto_maxVarietyFraction_one`) while remaining incompressible and **Koppel-unsophisticated ($\le O(\log N)$)** under both untyped (`soph_encodeGraph_le_nine_of_incompressible`) and parameter-free typed total graph models (`eventually_maxVariety_low_typedGraphSoph_fraction_gt`) |

---

### 5. Bell Nonlocality, Quantum Boundaries, Fermionic Fock Geometry, & Quantum Darwinism (`SOA/Bell/`, `SOA/Quantum/`)

| Module | Main Formalised Results |
|---|---|
| `Bell/*` (`Behaviour`, `Fine`, `HiddenVariable`, `MeasurementDependence`, `Tsirelson`, `SettingInformation`, `Algorithmic`, `PostSelection`) | **Fine's theorem**, **Tsirelson's $2\sqrt{2}$ bound**, **Hall's $2+3M$ measurement-dependence bound**, **Hall–Branciard $D(q \parallel 3/4)$ minimal setting information**, **algorithmic Bell independence** (`infoAbout_ge_of_extractor`), and classical hidden-variable **post-selection signalling** (`PostSelection.lean`: `cosmological_detection_loophole`) |
| `Quantum/{Instrument,QubitGates,LocalFriendliness,SelfEvidence}.lean` | Density states, `ProbWeights`, POVMs, **Naimark dilation**, bipartite POVM Tsirelson bound, Kraus quantum instruments inducing Solomonoff stream semimeasures; **Bong et al. Local Friendliness** & **Cavalcanti–Wiseman Noncontextual Friendliness** quantum violations; **Sandved-Smith et al. QRF boundary gauge invariance** (`no_self_evidence_quantum`), **fixed-agent Stinespring bulk-isometry indistinguishability** (`fixed_agent_bulk_isometry_indistinguishability`), and **mixed-vs-pure cosmos indistinguishability** (`mixed_vs_pure_cosmos_indistinguishable`) |
| `Quantum/{GaussianMeanWidth,FermionicFock,SpectralGeometry,QuantumDarwinism}.lean` | **Shared-record tensor geometry** (*Euclidean geometry in the asymptotic spectrum of tensors*, 2026, Part I): Euclidean Gaussian mean width (`meanWidth_pair`, `meanWidth_triangle`, `flatRecordCost_triangle_eq_half_perim`, convex-hull duplication dichotomy `meanWidth_insert_eq_iff_mem_convexHull`), CAR exterior-algebra & $2^d \times 2^d$ Fock-space orthogonal projectors (`rank_fockOccProj`, Malus's law `bornProb_fockModeState_true`), Strassen `flatteningRank_isSpectralPoint`, 4-site square CAT(0) failure (`cut_metric_violates_cat0`), and **Quantum Darwinism** pointer-basis decoherence (`partialTraceRight_broadcastState_eq_pointerMixture`), intersubjective `POVM` consensus (`bornProb_broadcastState_joint`), and zero-cost convex-hull observer duplication (`euclidean_quantum_darwinism_duplication`) |

---

### 6. Branching Cosmological Selection & Anthropic Reasoning (`SOA/Selection/`, `SOA/Stream/`, `SOA/Problems/`, `SOA/Papers/`)

| Module | Main Formalised Results |
|---|---|
| `Selection/GaltonWatson/{Basic,KestenStigumL2,KestenStigumLLogL}.lean` (umbrella `GaltonWatson.lean`) | Canonical measure-theoretic **multitype Galton–Watson branching processes**: extinction fixed points, Perron martingale, **$L^2$ Kesten–Stigum**, and **weak-moment $L \log L$ Kesten–Stigum** (`extinctProb_lt_one_of_supercritical_llogL`, `ae_tendsto_gwZ_proportions_llogL`) via generation-dependent truncation + Borel–Cantelli, with explicit infinite-variance witness (`llogL_infinite_variance_witness`) |
| `Selection/{TimelessDAG,CosmologicalSelection*,SpeedPrior}.lean` | Resolvent vs cutoff measures on branching DAGs, **Guth–Linde–Vanchurin youngness paradox**, **Page–Garriga–Vilenkin metastability non-commutativity**, and **sample-path stochastic timeless & youngness convergence** under $L^2$ and $L \log L$; Smolin cosmological natural selection; Schmidhuber's speed prior |
| `Stream/*`, `Problems/*`, `Papers/*` | Anthropic stream semimeasure foundations (frozen odds, validation, `componentWeight`, size-bias/FKG, Solomonoff survival normalization, frequency-forcing dichotomy); temporal/forking observer stages (`BeautySailor`, `ElgaLewis`, `Betting`, `StreamMixture`); and literature formalisations (Armstrong impossibility + Stiemke duality + ADT + D-SIA; Briggs general Dutch-book iff for CDT & EDT; Bostrom canon & simulation; Neal finite & infinite FNC; Halpern/Dorr/Titelbaum/Meacham/Draper–Pust/Arntzenius *de se* updating; Olum/Grace/Sandberg/Mariven/Müller population models; Pólya-urn Precedence & Picard–Lindelöf learning dynamics) |

---

## License

Released under the [Apache-2.0 License](LICENSE).
