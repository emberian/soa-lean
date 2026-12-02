# Architecture

`SOA` is organized as an acyclic layered hierarchy of 146 Lean 4 modules on top of Mathlib (`v4.36.0`) with package-wide `autoImplicit = false` (`lakefile.toml`), `0` `sorry`, `0` custom axioms, and a single zero-definition umbrella module [`SOA.lean`](SOA.lean).

## Dependency DAG

```text
Layer 0 — Pure Mathematical & Computability Foundations
  SOA/LinearAlgebra/**   Perron–Frobenius theory (`PerronFrobenius*`) and field-agnostic
                         matrix rank factorizations (`RankFactorization`)
  SOA/Topology/Brouwer   Mathlib-only cubical Kuhn–Sperner lemma, m-dimensional Brouwer
                         fixed-point theorem, and simplex retraction
  SOA/Solomonoff/**      Monotone/prefix machines, Levin's theorem, Kolmogorov complexity,
                         algorithmic randomness, Solomonoff convergence, finite-alphabet
                         Blackwell–Dubins merging (`[Fintype α]`), Müller's algorithmic prior,
                         Levin search + `Search/CodeSpace`, and `Tactic` (`primrec_tac`,
                         `computable_tac`, `primrec_of_fintype`)

Layer 1 — Stream, Problem, Information, and Nonlocality Substrates
  SOA/Bounded/Dist       Finite-alphabet distributions (`Dist ≃ PMF`), Shannon/cross entropy,
                         KL divergence, Pinsker, and mutual information
  SOA/Stream/**          Stream semimeasures, mixtures, frozen odds, validation, size bias,
                         death/normalization, and asymptotic frequency-forcing dichotomy
  SOA/Problems/**        Temporal and branching observer models, Dutch-book wallets, and
                         stream-mixture equivalence (`ofReal_cred_eq_sum_posterior`)
  SOA/Bell/**            Bell/CHSH polytopes (Fine), Tsirelson's bound, measurement dependence,
                         setting information, algorithmic Bell independence, and classical
                         hidden-variable post-selection (`PostSelection`)

Layer 2 — Frontier Pillars & Literature Formalisations
  SOA/Agency/**          Chronological semimeasures & AIXI duality (`Chronological/{Basic,
                         Levin,Universal,Value}`), selected-bits prediction (`SelectedBits`),
                         Joint AIXI (`JointAIXI`), finite-game Nash (`Nash`), reflective
                         oracles (`ReflectiveOracle`), multi-agent Grain of Truth &
                         Kalai–Lehrer regret (`GrainOfTruth`, umbrella `Reflective`), and
                         classical active-inference Markov blankets (`MarkovBlanket`,
                         `BlanketChronologicalBridge`)
  SOA/Bounded/**         Time-bounded MDL / epiplexity (`TimeBoundedMDL`), Koppel
                         sophistication & Bennett logical depth (`SophisticationDepth`),
                         and CEGIS / speed-prior frontiers (`SporeFrontier`)
  SOA/Quantum/**         Quantum instruments & `ProbWeights` (`Instrument`), shared qubit
                         gates (`QubitGates`), Local/Noncontextual Friendliness
                         (`LocalFriendliness`), QRF & Stinespring bulk-isometry
                         indistinguishability (`SelfEvidence`), Euclidean Gaussian mean
                         width (`GaussianMeanWidth`), CAR / Fock-space projectors & Malus's
                         law (`FermionicFock`), Strassen tensor spectrum (`SpectralGeometry`),
                         and Quantum Darwinism pointer decoherence (`QuantumDarwinism`)
  SOA/Papers/**          Literature formalisations (Armstrong, Bostrom, Briggs, Neal, De Se,
                         Olum, Grace, Sandberg, Mariven, Müller, Incubator, Autodidactic)
  SOA/Embedded/**        Multi-observer emergent worlds, interactive public channels & refining
                         reports, coordinate-free causal cones, and Infra-Bayesian physicalism
  SOA/Selection/**       Cosmological natural selection, speed prior, multitype Galton–Watson
                         (`GaltonWatson/{Basic,KestenStigumL2,KestenStigumLLogL}`), and
                         timeless/cutoff stochastic DAGs (`TimelessDAG`)

Layer 3 — Umbrella
  SOA.lean               Imports all 146 modules; defines nothing
```

## Design & Proof-Engineering Invariants

1. **Binder & axiom discipline.** `[leanOptions] autoImplicit = false` is enforced package-wide in `lakefile.toml`. Every theorem builds with zero `sorry`, zero `native_decide`, zero custom `axiom` declarations, and zero non-`module` compiler warnings. Headline declarations carry explicit `#print axioms` checks depending exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Weights come from computability, not hand-tuning.** Bridge, hypothesis, and predictor weights arise from machine codes (`2^{-|w|}` inside universal monotone or prefix machines, Kolmogorov complexity `Km`/`KU`/`KP`, Levin `Kt`, or Schmidhuber's `S`), or are universally quantified over arbitrary positive/nonnegative weights. Explicit numeric weights appear only in named counterexamples and sharpness witnesses.
3. **Clean separation of mathematical domains (no false transitive dependencies).**
   - `SOA/Topology/Brouwer` imports only Mathlib; `SOA/Agency/Nash` imports only `SOA.Topology.Brouwer` and Mathlib.
   - Classical active-inference blankets (`SOA/Agency/MarkovBlanket`, `SOA/Agency/BlanketChronologicalBridge`, bundled via `GenerativeEnv`/`GenerativeAgent`) and classical Bell post-selection (`SOA/Bell/PostSelection`) live in `Agency` and `Bell` with zero quantum-matrix dependencies; `BlanketChronologicalBridge` imports lightweight `SOA.Bounded.Dist` without compiling PRGs or OWPs.
   - `SOA/Quantum/GaussianMeanWidth`, `SOA/Quantum/FermionicFock`, and `SOA/LinearAlgebra/RankFactorization` decouple Euclidean integral geometry, CAR/Fock representation theory, and matrix rank algebra from `SpectralGeometry` and `QuantumDarwinism`.
   - `SOA/Solomonoff/Search/CodeSpace`, `SOA/Bounded/Dist`, and `SOA/Bounded/SophisticationDepth` decouple code-space Levin search, finite distributions, and Koppel sophistication/Bennett depth from PRGs and OWPs (`Variety.lean` imports `SophisticationDepth` directly).
4. **Canonical shared substrates & cross-pillar unification.**
   - Finite distributions (`SOA.Bounded.Dist`) carry `Dist.equivPMF : Dist α ≃ PMF α`, `pinsker_klDiv2`, and `Dist.prodMarginal`/`mutualInfo2`.
   - Optimal prefix complexity in `SophisticationDepth` (`progKP`) proves bidirectional $O(1)$ equivalence `progKP_equiv_KP` with `SOA.Solomonoff.Coding.PrefixMachine.Optimal`.
   - `SOA.Quantum.QuantumDarwinism` unifies `SpectralGeometry.PartyTensor.sharedRecord` and `GaussianMeanWidth.meanWidth_insert_eq_iff_mem_convexHull` with `Instrument.DensityOp`/`POVM` and `SelfEvidence.partialTraceRight` pointer decoherence.
   - `SOA.Embedded.CausalSelfLocation` maps coordinate-free causal site worlds directly onto `SOA.Problems.BeautySailor`, and `SOA.Embedded.InfraPhysicalism` contrasts `pumping_zero_leverage` directly against SIA pumping on `SOA.Stream.Example.pumped`.
5. **Custom computability automation (`SOA/Solomonoff/Tactic.lean`).** `primrec_tac`, `computable_tac`, and `primrec_of_fintype` are deployed across 35+ modules in `Solomonoff`, `Agency`, `Bounded`, `Embedded`, and `Papers`.
