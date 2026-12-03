# SOA: Machine-Checked Foundations of Algorithmic Probability, Embedded Agency, Quantum Observers, and Anthropics

[![build](https://github.com/emberian/soa-lean/actions/workflows/build.yml/badge.svg)](https://github.com/emberian/soa-lean/actions/workflows/build.yml)

What happens when you take the mathematical core of **anthropics, embedded agency, algorithmic probability, and quantum observers**—the ideas debated across *LessWrong*, MIRI's agent-foundations program, and quantum foundations—and formalize every definition, theorem, and counterexample from scratch in **Lean 4**?

`soa` is a machine-checked Lean 4 library (**Lean `v4.36.0`**, **Mathlib `v4.36.0`**, **174 submodules**, **~119k lines of code**) that starts from concrete Turing machines (`Nat.Partrec.Code`) and builds upward into six interconnected domains:

1. **Algorithmic Probability, Kolmogorov Complexity & Randomness** — Solomonoff's universal prior, Levin's coding and semimeasure theorems, Kraft–Chaitin, symmetry of information, Chaitin's $\Omega$, Martin-Löf randomness, Van Lambalgen's theorem, and finite-alphabet Blackwell–Dubins merging.
2. **Anthropic Decision Theory & Self-Locating Beliefs** — Armstrong's impossibility theorems, Briggs's CDT/EDT Dutch books, Sleeping Beauty vs. Sailor's Child, SIA/SSA/FNC/Bostrom/Elga/Lewis/Neal/Olum/Mariven, and Markus P. Müller's *Law without law* emergent-world framework.
3. **Embedded Agency, Reflective Oracles & Logical Induction** — Chronological AIXI, Wyeth–Hutter Joint AIXI, Fallenstein–Taylor–Vamplew reflective oracles, Leike–Taylor–Fallenstein multi-agent Reflective Grain of Truth (including $\gamma$-discounted repeated games), Garrabrant et al. computable Logical Induction, and active-inference Markov blankets.
4. **Infra-Bayesianism** — Kosoy–Appel static and dynamic Infra-Bayesianism: finite-state Hahn–Banach representation theorems, pseudo-Bayesian updating, rectangular `InfraMDP` Bellman optimality, multiplicity-pumping immunity, and non-rectangular Knightian regret limits.
5. **Bounded Rationality, Epiplexity, Sophistication & Logical Depth** — Finzi et al. time-bounded MDL and epiplexity, Koppel sophistication vs. Chaitin's $\Omega$ and Barbour–Smolin graph variety, Bennett's logical depth and slow-growth laws, Levin search, CEGIS, and Schmidhuber's speed prior.
6. **Quantum Observers, Quantum Information, Strassen Spectra & Cosmological Branching** — Bell/CHSH/Tsirelson/Fine/Hall, Local & Noncontextual Friendliness, QRF / Stinespring bulk indistinguishability, native von Neumann entropy / Umegaki relative entropy / SSA / Holevo / Helstrom / Pinsker / Uhlmann / Fuchs–van de Graaf, Quantum–Solomonoff trajectory merging, Zurek's Quantum Darwinism, Strassen's asymptotic tensor spectrum + Tao's slice rank + Ellenberg–Gijswijt cap sets, and full multitype Kesten–Stigum branching cosmology.

---

## Why Formalize This in Lean 4? (Highlights & Surprises)

Informal arguments in anthropics and agent foundations are notorious for subtle quantifier swaps, hidden assumptions, and definitions that quietly assume the conclusion. Formalizing the theory end-to-end forced every model onto shared mathematical foundations and surfaced several sharp structural results and counterexamples:

- **Sleeping Beauty vs. Sailor's Child actually separate once you model causal cones ([`CausalSelfLocation.lean`](SOA/Embedded/CausalSelfLocation.lean)).** On bare observer tokens, universal algorithmic priors depend on the choice of optimal machine across $[1/3, 1/2]$. Once observations carry coordinate-free causal cones with high-complexity internal structure, Sailor's Child is pinned to $1/3 + O(2^{-K})$ and strictly separates from cloned Sleeping Beauty—while global pair-remixing produces an explicit $3/7$ counterexample regime.
- **What Infra-Bayesianism actually requires—and where it resists pumping ([`InfraRepresentation.lean`](SOA/Embedded/InfraRepresentation.lean), [`InfraPhysicalism.lean`](SOA/Embedded/InfraPhysicalism.lean), [`InfraMDP.lean`](SOA/Embedded/InfraMDP.lean)).** We prove all four finite-state Hahn–Banach representation equivalences (`InfraDist`, grounded $E(0) = 0$, Kosoy–Appel unit-sum, and Huber–Walley crisp credal sets) and exhibit an explicit `Fin 1` counterexample (`E(f) = min 1 (f 0 + 1/2)`) proving that $E(1) = 1$ alone does **not** characterize unit-sum infradistributions without Nirvāṇa-centered positive homogeneity. Dynamically, Knightian infradistributions resist Mariven multiplicity pumping ($1/2$ vs. SIA's $6/11$), satisfy exact Bellman optimality in rectangular `InfraMDP`s against arbitrary history-dependent nature strategies, and exhibit a sharp $\Omega(T)$ impossibility vs. $O(B\sqrt{T \log |\mathcal{I}|})$ Hedge regret dichotomy.
- **Logical Induction: recurrence vs. convergence, and causal feedback ([`LogicalInduction/`](SOA/Agency/LogicalInduction.lean)).** We build a computable Garrabrant logical inductor from scratch (universal primitive-recursive trader enumeration, Brouwer simplex clearing, continuous rational budgeter) and prove deductive closure, limiting coherence, two-sided same-day/future self-trust, and Tychonoff coherent cluster valuations. On dynamic calibration, we prove explicit diagonal block counterexamples showing that eventual decision alone does **not** imply convergence (only recurrence, Theorem 4.3.6), while causal online feedback on recognizable sampling schedules **does** converge (Theorem 4.3.8)—paired with a non-vacuous interior-interval witness on $[1/3, 2/3]$ for the canonical logical inductor.
- **Multi-agent Reflective Grain of Truth & Joint AIXI ([`DiscountedGrainOfTruth.lean`](SOA/Agency/DiscountedGrainOfTruth.lean), [`JointAIXI.lean`](SOA/Agency/JointAIXI.lean)).** A single oracle-independent, almost-surely halting machine profile achieves objective $\varepsilon$-Nash equilibrium in arbitrary finite $n$-player $\gamma$-discounted repeated games via reflective oracles and Kalai–Lehrer merging. By contrast, chronological AIXI fails to dominate joint-agency echo environments (`JointAIXI`), separating single-agent universal priors from embedded multi-agent prediction.
- **Epiplexity, Sophistication, Depth, and Graph Variety ([`TimeBoundedMDL.lean`](SOA/Bounded/TimeBoundedMDL.lean), [`HighSophistication.lean`](SOA/Bounded/HighSophistication.lean), [`LogicalDepthWitness.lean`](SOA/Bounded/LogicalDepthWitness.lean), [`Variety.lean`](SOA/Papers/Autodidactic/Variety.lean)).** A punctured Hadamard 2-wise independent PRG creates unbounded time-bounded entropy under the **exact same `TimeBudget`** (and breaks at 4 steps with advantage $1/2$). Meanwhile, Erdős–Rényi random graphs $G(n, 1/2)$ asymptotically maximize Barbour–Smolin neighborhood variety with probability $\to 1$ while remaining Koppel-unsophisticated—contrasted with explicit finite high-sophistication strings and graphs ($\ge n - 6\log_2 n - O(1)$ vs. $O(1)$ for Chaitin's $\Omega$) and computable arbitrarily logically deep strings (`f n < logicalDepth s x < ⊤`).
- **Quantum Observers, Quantum–Solomonoff Merging & Strassen Spectra ([`PinskerFidelity.lean`](SOA/Quantum/PinskerFidelity.lean), [`TrajectoryMerging.lean`](SOA/Quantum/TrajectoryMerging.lean), [`DarwinismEntropy.lean`](SOA/Quantum/DarwinismEntropy.lean), [`SliceRank.lean`](SOA/Quantum/SliceRank.lean)).** Built natively on Mathlib's continuous functional calculus (`CFC`) with zero external quantum dependencies, the library proves SSA, CPTP/POVM data processing, Holevo's bound, Helstrom optimal discrimination, Quantum Pinsker, Powers–Størmer, unconditional Uhlmann purification, and both Fuchs–van de Graaf inequalities (including singular states). Repeated Gaussian-rational quantum instruments merge a.s. under Müller's normalized universal Solomonoff prior with cumulative $L^2$ rate $2\ln(2)\,kD(\rho\|\sigma)$—while an explicit attenuating qubit witness shows normalized merging fails a.s. when eternal survival vanishes despite support inclusion. On the algebraic side, Zurek's 3-regime Quantum Darwinism staircase ($0 \to H(p) \to 2H(p)$) and Strassen's asymptotic tensor spectrum connect all the way to unconditional asymptotic tensor rank, arbitrary-field Tao slice rank, and the Ellenberg–Gijswijt cap-set bound ($|A| \le 3 \cdot 2.756^n$).
- **Branching Cosmology & Multitype Kesten–Stigum ([`GaltonWatson.lean`](SOA/Selection/GaltonWatson.lean), [`TimelessDAG.lean`](SOA/Selection/TimelessDAG.lean)).** Full 4-way Multitype Kesten–Stigum equivalence via a `Matrix.doob` spine converse (with explicit witnesses across all four regimes, including supercritical $L\log L$ collapse), unified with Guth–Linde–Vanchurin youngness and Page–Garriga–Vilenkin metastability non-commutativity.

---

## Start Here: Reading Guides by Interest

You do not need to read Lean proofs to audit what the library actually proves: **[`STATEMENTS.md`](STATEMENTS.md)** automatically extracts all **8,041** theorem and definition signatures with proofs stripped out, and **[`ARCHITECTURE.md`](ARCHITECTURE.md)** documents the exact acyclic dependency DAG.

| If you're interested in… | Best entry points |
|---|---|
| **Anthropics, Sleeping Beauty, SIA/SSA, Dutch books** | [`Impossibility.lean`](SOA/Papers/Armstrong/Impossibility.lean), [`DutchBooksGeneral.lean`](SOA/Papers/Briggs/DutchBooksGeneral.lean), [`BeautySailor.lean`](SOA/Problems/BeautySailor.lean), [`CausalSelfLocation.lean`](SOA/Embedded/CausalSelfLocation.lean), [`MultiplicityPumping.lean`](SOA/Papers/Mariven/MultiplicityPumping.lean) |
| **MIRI / Agent Foundations (Logical Induction, Reflective Oracles, Grain of Truth)** | [`LogicalInduction.lean`](SOA/Agency/LogicalInduction.lean), [`Bridge.lean`](SOA/Agency/LogicalInduction/Bridge.lean), [`Reflective.lean`](SOA/Agency/Reflective.lean), [`DiscountedGrainOfTruth.lean`](SOA/Agency/DiscountedGrainOfTruth.lean), [`JointAIXI.lean`](SOA/Agency/JointAIXI.lean) |
| **Infra-Bayesianism & Knightian Uncertainty** | [`InfraPhysicalism.lean`](SOA/Embedded/InfraPhysicalism.lean), [`InfraRepresentation.lean`](SOA/Embedded/InfraRepresentation.lean), [`InfraUpdating.lean`](SOA/Embedded/InfraUpdating.lean), [`InfraMDP.lean`](SOA/Embedded/InfraMDP.lean) |
| **Active Inference / Markov Blankets ↔ AIXI** | [`MarkovBlanket.lean`](SOA/Agency/MarkovBlanket.lean), [`BlanketChronologicalBridge.lean`](SOA/Agency/BlanketChronologicalBridge.lean), [`SelfEvidence.lean`](SOA/Quantum/SelfEvidence.lean) |
| **Solomonoff, Randomness, Epiplexity, Sophistication & Depth** | [`VanLambalgen.lean`](SOA/Solomonoff/Randomness/VanLambalgen.lean), [`TimeBoundedMDL.lean`](SOA/Bounded/TimeBoundedMDL.lean), [`HighSophistication.lean`](SOA/Bounded/HighSophistication.lean), [`LogicalDepthWitness.lean`](SOA/Bounded/LogicalDepthWitness.lean), [`Variety.lean`](SOA/Papers/Autodidactic/Variety.lean) |
| **Quantum Foundations, Quantum Info, Darwinism & Tensor Rank** | [`LocalFriendliness.lean`](SOA/Quantum/LocalFriendliness.lean), [`RelativeEntropyDPI.lean`](SOA/Quantum/RelativeEntropyDPI.lean), [`PinskerFidelity.lean`](SOA/Quantum/PinskerFidelity.lean), [`TrajectoryMerging.lean`](SOA/Quantum/TrajectoryMerging.lean), [`DarwinismEntropy.lean`](SOA/Quantum/DarwinismEntropy.lean), [`AsymptoticRank.lean`](SOA/Quantum/AsymptoticRank.lean), [`SliceRank.lean`](SOA/Quantum/SliceRank.lean) |
| **Eternal Inflation, Cosmological Selection & Branching Processes** | [`GaltonWatson.lean`](SOA/Selection/GaltonWatson.lean), [`TimelessDAG.lean`](SOA/Selection/TimelessDAG.lean), [`CosmologicalSelection.lean`](SOA/Selection/CosmologicalSelection.lean), [`OntologicalWorld.lean`](SOA/Embedded/OntologicalWorld.lean) |

---

## Trust & Verification

Every commit on `main` is verified by GitHub Actions CI ([`.github/workflows/build.yml`](.github/workflows/build.yml)):

- **`0` `sorry`**, **`0` `native_decide`**, **`0` custom `axiom` declarations**, **`0` non-`module` warnings**, and package-wide `autoImplicit = false` (`lakefile.toml`).
- A full transitive `Lean.collectAxioms` check over all **175 Lean modules** (**17,912** internal and public declarations) confirms every declaration depends solely on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.
- **173 of 174 submodules** use targeted imports (only the foundational [`SOA/Solomonoff/Basic.lean`](SOA/Solomonoff/Basic.lean) `module` root uses `public import Mathlib`).
- All probability/bridge weights come from computability (`2^{-|p|}`, Kolmogorov complexity `Km`/`KU`/`KP`, Levin `Kt`, or Schmidhuber's speed prior) or universal quantification over arbitrary weights; explicit numeric weights appear only in named counterexamples and sharpness witnesses.

### Building Locally

```bash
lake exe cache get
lake build SOA
```

---

## Complete Module Map

### 1. Foundations: Linear Algebra, Topology & Algorithmic Probability (`SOA/LinearAlgebra/`, `SOA/Topology/`, `SOA/Solomonoff/`)

| Modules | Core Formalised Results |
|---|---|
| [`LinearAlgebra/PerronFrobenius*.lean`](SOA/LinearAlgebra/PerronFrobenius.lean), [`RankFactorization.lean`](SOA/LinearAlgebra/RankFactorization.lean) | **Perron–Frobenius** for primitive and irreducible nonnegative matrices (Collatz–Wielandt, strict spectral dominance, algebraic/geometric simplicity, $A^m / r^m \to v w^\top$, stochastic ergodicity); field-agnostic rank factorizations, Kronecker & block rank identities |
| [`Topology/Brouwer.lean`](SOA/Topology/Brouwer.lean) | Mathlib-only combinatorial **Kuhn–Sperner lemma**, **$m$-dimensional Brouwer fixed-point theorem** (on `[0,1]^m` and arbitrary `[Fintype ι]`), and probability-simplex retraction |
| [`Solomonoff/{Basic,Universal,Measure,Combinators}.lean`](SOA/Solomonoff/Universal.lean) | Concrete `Nat.Partrec.Code` monotone machines on fair-coin Cantor space, Solomonoff's semimeasure `M`, explicit `Primrec` universal machine, invariance, `switch` combinators, and prefix-free program-sum equivalence |
| [`Solomonoff/{Tactic,Rat}.lean`](SOA/Solomonoff/Tactic.lean) | Data-driven `TacticM` elaborators `primrec_tac` and `computable_tac` (430 sites across 56 modules), `primrec_of_fintype`/`computable_of_fintype`, and Layer-0 rational computability (`Fraction`, global `Primcodable ℚ` agreeing with `Rat.instEncodable` by `rfl`, computable `ℚ` arithmetic) |
| [`Solomonoff/{Levin,Semicomputable,KmStandard,KraftChaitin,Coding,Complexity,PrefixUniversal}.lean`](SOA/Solomonoff/Levin.lean) | Alphabet-general **Levin semimeasure theorem**, `LowerSemicomputable` rational approximations, r.e. `Km` equivalence, online computable **Kraft–Chaitin allocator**, **Levin coding theorem**, and `KP = KU + O(1)` |
| [`Solomonoff/{DiscreteSemimeasure,ConditionalComplexity,SymmetryOfInformation}.lean`](SOA/Solomonoff/SymmetryOfInformation.lean), `Prefix/*` | Conditional prefix complexity & coding theorem (Gács 1.6.13), **symmetry of information** $K(x,y) = K(x) + K(y \mid x, K(x)) + O(1)$, Gács's description-count theorem $2^{n - K(x,n)}$, and algorithmic mutual information |
| [`Solomonoff/{Pinsker,Convergence,LDependence}.lean`](SOA/Solomonoff/Convergence.lean), `Merging/*` | Binary & finite-alphabet Pinsker inequalities, **$k$-step Solomonoff convergence** ($\sum_n \mathbb{E}[d_{\mathrm{TV}}^2] \le 2k\ln(1/c)$ and sharp 1-step $\ln(1/c)/2$), **finite-alphabet Blackwell–Dubins merging**, and Leike–Hutter one-shot $L$-dependence |
| `Solomonoff/Randomness/*`, `Muller/*`, `Search/{Levin,CodeSpace}.lean` | Universal Martin-Löf tests, **Levin–Schnorr**, **Van Lambalgen's Theorem** (both directions + negative tests), **Chaitin's $\Omega$**, quantitative Chaitin incompleteness, Hutter–Muchnik on-sequence non-convergence, Müller's *Law without law*, and **Levin universal search** |

### 2. Universal Agency, Reflective Oracles, Logical Induction & Active Inference (`SOA/Agency/`)

| Modules | Core Formalised Results |
|---|---|
| [`Chronological.lean`](SOA/Agency/Chronological.lean) (`Chronological/{Basic,Levin,Universal,Value}.lean`) | Wood–Sunehag–Hutter **chronological semimeasure duality**, chronological Levin theorem, universal chronological prior `ξAI` dominance, finite-horizon Bellman `optPolicy`, and defective-policy self-termination pathology |
| [`SelectedBits.lean`](SOA/Agency/SelectedBits.lean) | **Lempp–Miller–Ng–Turetsky theorem** ($\lim m(x)/M(x) = 0$) and finite-alphabet **Lattimore–Hutter–Gavane / Wyeth–Hutter Thm 10** normalized prediction on computably selected bits (with non-computable failure witness) |
| [`JointAIXI.lean`](SOA/Agency/JointAIXI.lean) | **Wyeth & Hutter (2025, arXiv:2505.17882) *Joint AIXI***: finite-alphabet deterministic environment merging (Thm 11), arbitrary-horizon posterior collapse, echo non-convergence & `ξAI` non-dominance (Thms 6–8), Footnote 2 non-LSC witness, Twin Prisoner's Dilemma separation |
| [`Nash.lean`](SOA/Agency/Nash.lean), [`Reflective.lean`](SOA/Agency/Reflective.lean) (`ReflectiveOracle/*`, `GrainOfTruth.lean`, `DiscountedGrainOfTruth.lean`) | **Nash (1951)** from `Topology.Brouwer`; **Fallenstein–Taylor–Vamplew Reflective Oracles** with universal `O`-oracle sampler (`univReflectiveCode`) and unconditional Kusum calibration; mutually quined embedded Nash; **Leike–Taylor–Fallenstein (`arXiv:1609.05058`) Multi-Agent Reflective Grain of Truth** for both myopic stage games and **$\gamma$-discounted heterogeneous $n$-player repeated games** (a.s. Kalai–Lehrer subjective $\varepsilon$-Nash + single `O`-independent almost-surely halting machine profile for objective $\varepsilon$-Nash) |
| [`LogicalInduction.lean`](SOA/Agency/LogicalInduction.lean) (`LogicalInduction/{Basic,Market,Inductor,Properties,Bridge}.lean`) | **Garrabrant et al. (`arXiv:1609.03543`) Computable Logical Induction**: universal `PrimCode` trader enumeration, Brouwer + `Nat.rfind` computable market maker, continuous rational budgeter & funded firm, deductive closure, coherence, two-sided same-day/future self-trust, Tychonoff coherent cluster valuations, general `PriceExpr` recurring unbiasedness (Thm 4.3.6), **causal online-feedback calibration on recognizable schedules (Thm 4.3.8) + interior-interval canonical witness**, sharp geometric-block counterexamples, and reflective-oracle halting/diagonal bridges |
| [`MarkovBlanket.lean`](SOA/Agency/MarkovBlanket.lean), [`BlanketChronologicalBridge.lean`](SOA/Agency/BlanketChronologicalBridge.lean) | Classical Markov blankets, multi-step `DynamicalBlanket` sensory indistinguishability, and `variationalFreeEnergy` bridged directly to `Bounded.Dist` and `Agency.Chronological` with zero quantum dependencies |

### 3. Embedded Worlds, Causal Self-Location & Infra-Bayesianism (`SOA/Embedded/`)

| Modules | Core Formalised Results |
|---|---|
| [`OntologicalWorld.lean`](SOA/Embedded/OntologicalWorld.lean) | **Markus P. Müller (`Quantum 4, 301 (2020)` / `arXiv:2412.02826`)**: multi-observer world sharing, sharp `/ M U x` zombie & agreement bounds, interactive `PublicChannel` intersubjective convergence, $L^2$/a.s. refining-report agreement, and concrete `splitSignalWorld` contrast |
| [`CausalSelfLocation.lean`](SOA/Embedded/CausalSelfLocation.lean) | Coordinate-free causal `SiteWorld` cones bridged to `coneMachine` and `Problems.BeautySailor`: permutation invariance, cloned `[1/3, 1/2]` machine-dependence vs. complexity-enriched Sailor's Child $1/3 + O(2^{-K})$ separation, and `3/7` global-pair remixing |
| [`InfraPhysicalism.lean`](SOA/Embedded/InfraPhysicalism.lean), [`InfraRepresentation.lean`](SOA/Embedded/InfraRepresentation.lean), [`InfraUpdating.lean`](SOA/Embedded/InfraUpdating.lean), [`InfraMDP.lean`](SOA/Embedded/InfraMDP.lean) | **Kosoy & Appel Static + Dynamic Infra-Bayesianism**: concave monotone `InfraDist`, `EReal` dual-envelope recovery, **all four finite-state Hahn–Banach representation `↔` theorems** + `Fin 1` counterexample refuting `E 1 = 1` alone, multiplicity-pumping immunity (`1/2` vs. SIA `6/11`), CDT vs. UDT Newcomb, **pseudo-Bayesian updating & Law of Iterated Infra-Expectations**, **rectangular `InfraMDP` Bellman optimality** against full history-dependent nature trees, and the sharp $\Omega(T)$ impossibility vs. $B\sqrt{2T\log|\mathcal{I}|}$ Hedge dichotomy |

### 4. Bounded Induction, Epiplexity, CEGIS & Graph Sophistication (`SOA/Bounded/`, `SOA/Papers/Autodidactic/`)

| Modules | Core Formalised Results |
|---|---|
| [`Bounded/Dist.lean`](SOA/Bounded/Dist.lean) | Finite-alphabet distributions (`Dist ≃ PMF`), Shannon/cross entropy, `klDiv2`, `pinsker_klDiv2`, fiber expectation, TV, marginals, and `mutualInfo2` |
| [`Bounded/TimeBoundedMDL.lean`](SOA/Bounded/TimeBoundedMDL.lean) | **Finzi et al. (`arXiv:2601.03220`) *From Entropy to Epiplexity***: two-part time-bounded MDL separating `epiplexity` from `timeEntropy`, 3-bit parity PRG, **punctured Hadamard 2-wise independent PRG creating unbounded entropy under the exact same `TimeBudget`** (and exact `1/2`-advantage 4-step break), and OWP breakdown of symmetry of information & Bayes' rule |
| [`Bounded/SophisticationDepth.lean`](SOA/Bounded/SophisticationDepth.lean), [`LogicalDepthWitness.lean`](SOA/Bounded/LogicalDepthWitness.lean), [`HighSophistication.lean`](SOA/Bounded/HighSophistication.lean) | Optimal `progPrefixMachine` ($O(1)$ equivalent to `PrefixMachine.Optimal`), **`M.KP`-based Koppel sophistication** ($O(\log t)$ clock bound vs. finite high-sophistication strings/graphs vs. `O(1)` Chaitin's $\Omega$), **Bennett's Slow-Growth Laws** (deterministic, injective-seed, and arbitrary-generator algorithmic probability), and **arbitrarily logically deep computable strings** (`f n < logicalDepth s x < ⊤`) |
| [`Bounded/SporeFrontier.lean`](SOA/Bounded/SporeFrontier.lean), [`Papers/Autodidactic/Variety.lean`](SOA/Papers/Autodidactic/Variety.lean) | Prefix-machine `basinMass`, partial-recursive CEGIS synthesizer, two-stage Levin & historical path-locking bounds, speed-prior takeover, `Consequencer` mutual-information retention; **Barbour–Smolin neighborhood variety** (`arXiv:2104.03902`) showing $G(n, 1/2)$ maximizes variety with probability $\to 1$ while staying Koppel-unsophisticated |

### 5. Bell Nonlocality, Quantum Information, Strassen Spectra & Quantum Darwinism (`SOA/Bell/`, `SOA/Quantum/`)

| Modules | Core Formalised Results |
|---|---|
| `Bell/*` (`Behaviour`, `Fine`, `HiddenVariable`, `MeasurementDependence`, `Tsirelson`, `SettingInformation`, `Algorithmic`, `PostSelection`) | **Fine's theorem**, **Tsirelson's $2\sqrt{2}$ bound**, **Hall's $2+3M$ measurement-dependence bound**, **Hall–Branciard minimal setting information**, **algorithmic Bell independence**, and classical hidden-variable **post-selection signalling** |
| [`Quantum/{Instrument,QubitGates,LocalFriendliness,SelfEvidence}.lean`](SOA/Quantum/LocalFriendliness.lean) | Density states, Naimark dilation, bipartite POVM Tsirelson, `QuantumInstrument extends SelectiveInstrument` inducing Solomonoff semimeasures; **Bong et al. Local & Noncontextual Friendliness** quantum violations; **Sandved-Smith et al. QRF boundary gauge invariance**, fixed-agent Stinespring bulk-isometry indistinguishability, and pure-vs-mixed cosmos indistinguishability |
| [`Quantum/{Entropy,RelativeEntropyDPI,PinskerFidelity,TrajectoryMerging,DarwinismEntropy}.lean`](SOA/Quantum/RelativeEntropyDPI.lean) | **Native Mathlib `CFC` Quantum Information & Quantum–Solomonoff Merging**: von Neumann entropy, `EReal` Umegaki relative entropy, strict Klein, arbitrary-reference Donald, Kiefer SOS joint convexity, **SSA**, CPTP/POVM DPI, **Holevo's Theorem**, general-prior **Helstrom** attainment, **Quantum Pinsker**, **Powers–Størmer**, **unconditional Uhlmann purification**, **both Fuchs–van de Graaf sides (singular states included)**, **`HasDominatedSupport ↔ Loewner`**, `iterPOVM` $2\ln(2)\,kD(\rho\|\sigma)$ cumulative $L^2$ rate, exact `ℚ + iℚ` universal normalized Solomonoff merging + rational Lüders witness, absorbing vs. attenuating selective-instrument witnesses, and **Zurek's 3-regime Quantum Darwinism staircase (`0 → H(p) → 2H(p)`)** + discord gap |
| [`Quantum/{GaussianMeanWidth,FermionicFock,SpectralGeometry,StrassenSpectrum,AsymptoticRank,SliceRank,SupportFunctional,QuantumDarwinism}.lean`](SOA/Quantum/SliceRank.lean) | **Strassen's Asymptotic Spectrum, Slice Rank & Cap Sets**: spectrum compactness, **unconditional Strassen Positivstellensatz**, **Subsemiring Spectral Extension**, **pure multiplicative tensor restriction**, **unconditional Strassen Asymptotic Tensor Rank**, **arbitrary-field Tao Slice Rank** + `subrank` attainment + sharp wire counterexamples, **Ellenberg–Gijswijt Cap-Set Theorem** ($|A| \le 3 \cdot 2.756^n$), capacitated Hall support functional + non-degenerate `{0, v/2, v}` midpoint realization, Gaussian mean width, CAR/Fock projectors, 4-site CAT(0) failure, and pointer decoherence |

### 6. Branching Cosmological Selection & Anthropic Literature (`SOA/Selection/`, `SOA/Stream/`, `SOA/Problems/`, `SOA/Papers/`)

| Modules | Core Formalised Results |
|---|---|
| [`Selection/GaltonWatson.lean`](SOA/Selection/GaltonWatson.lean) (`GaltonWatson/{Basic,KestenStigumL2,KestenStigumLLogL,Extinction,Spine}.lean`) | Pure-probability multitype Galton–Watson processes (Mathlib + `PerronFrobenius*`): `gwShift`/`gwSplice`, calculus-free PGF uniqueness, first-moment survival, $L^2$ & $L\log L$ sufficiency, Kurtz–Lyons–Pemantle–Peres `Matrix.doob` spine converse, **full 4-way Multitype Kesten–Stigum TFAE**, a.s. type-proportion convergence on survival, and concrete witnesses across all 4 regimes |
| [`Selection/{TimelessDAG,CosmologicalSelection*,SpeedPrior}.lean`](SOA/Selection/TimelessDAG.lean) | Resolvent vs. cutoff DAG measures, **Guth–Linde–Vanchurin youngness paradox**, **Page–Garriga–Vilenkin metastability non-commutativity**, unified sample-path observer limits on survival, Smolin cosmological natural selection, and Schmidhuber's speed prior |
| `Stream/*`, `Problems/*`, `Papers/*` | Anthropic stream semimeasure foundations (frozen odds, validation, `componentWeight`, size-bias/FKG, survival normalization, frequency-forcing dichotomy); temporal/forking observer models; and literature formalisations (Armstrong impossibility + Stiemke + ADT + D-SIA; Briggs general CDT/EDT Dutch-book iff; Bostrom canon & simulation; Neal finite & infinite FNC; Halpern/Dorr/Titelbaum/Meacham/Draper–Pust/Arntzenius *de se* updating; Olum/Grace/Sandberg/Mariven/Müller population models; Pólya-urn Precedence & Picard–Lindelöf learning dynamics) |

---

## Research Directions

- [`docs/POST_FDT_AND_AURORA.md`](docs/POST_FDT_AND_AURORA.md) — Five post-FDT and non-coercive agency frontiers: Nirvāṇa collapse and deductive horizons ($s < t^*$), selective zero-knowledge proof-carrying program equilibrium, fork-join / lossy-compaction agency (*Prosthetic Hippocampus*), rollback post-selection vs. threshold-attested continuity, and Goodhart's law as metastable $\varepsilon$-equitable quotient breakdown.
- [`docs/PROVABILITY_AND_PE_LANDSCAPE.md`](docs/PROVABILITY_AND_PE_LANDSCAPE.md) — 2004–2026 Lean 4 and literature survey across provability logic ($\mathsf{GL}$), parametric bounded Löb, open-source / simulation / cryptographic program equilibrium, factored space models, infra-Bayesianism, and open games.

---

## License

Released under the [Apache-2.0 License](LICENSE).
