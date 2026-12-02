# Architecture

`SOA` is organized as an acyclic layered hierarchy of **174 Lean 4 modules** (~119k LoC) on top of Mathlib (`v4.36.0`) with package-wide `autoImplicit = false` (`lakefile.toml`), `0` `sorry`, `0` `native_decide`, `0` custom axioms, `0` non-`module` warnings, and a single zero-definition umbrella module [`SOA.lean`](SOA.lean). 173 of 174 modules use targeted imports; only the foundational `SOA/Solomonoff/Basic.lean` (`module`) root uses `public import Mathlib`.

## Dependency DAG

```text
Layer 0 — Pure Mathematical & Computability Foundations
  SOA/LinearAlgebra/**   Perron–Frobenius theory (`PerronFrobenius*`) and field-agnostic
                         matrix rank factorizations (`RankFactorization`)
  SOA/Topology/Brouwer   Mathlib-only cubical Kuhn–Sperner lemma, m-dimensional Brouwer
                         fixed-point theorem, and simplex retraction
  SOA/Solomonoff/**      Monotone/prefix machines, Levin's theorem, Kolmogorov complexity,
                         algorithmic randomness (including `Randomness/VanLambalgen`),
                         Solomonoff convergence, finite-alphabet Blackwell–Dubins merging
                         (`Merging/*`), Müller's algorithmic prior, Levin search +
                         `Search/CodeSpace`, rational computability (`Rat`: `Fraction`,
                         `Primcodable ℚ`), and data-driven `Tactic` (`primrec_tac`,
                         `computable_tac`, `primrec_of_fintype`)

Layer 1 — Stream, Problem, Information, and Nonlocality Substrates
  SOA/Bounded/Dist       Finite-alphabet distributions (`Dist ≃ PMF`), Shannon/cross entropy,
                         KL divergence, Pinsker, fiber expectation, TV, and mutual information
  SOA/Stream/**          Stream semimeasures, mixtures, frozen odds, validation, size bias,
                         death/normalization, and asymptotic frequency-forcing dichotomy
  SOA/Problems/**        Temporal and branching observer models, Dutch-book wallets, and
                         stream-mixture equivalence (`ofReal_cred_eq_sum_posterior`)
  SOA/Bell/**            Bell/CHSH polytopes (Fine), Tsirelson's bound, measurement dependence,
                         setting information, algorithmic Bell independence, and classical
                         hidden-variable post-selection (`PostSelection`)

Layer 2 — Frontier Pillars & Literature Formalisations
  SOA/Agency/**          Chronological semimeasures & AIXI duality (`Chronological/{Basic,
                         Levin,Universal,Value}`), finite-alphabet selected-bits prediction
                         (`SelectedBits`), finite-alphabet Joint AIXI (`JointAIXI`), finite-game
                         Nash (`Nash`), reflective oracles (`ReflectiveOracle/{Machine,
                         Completion,Sampling}`, `ReflectiveOracle`), multi-agent Grain of Truth
                         & Kalai–Lehrer regret (`GrainOfTruth`, `DiscountedGrainOfTruth`,
                         umbrella `Reflective`), computable Logical Induction
                         (`LogicalInduction/{Basic,Market,Inductor,Properties,Bridge}`), and
                         classical active-inference Markov blankets (`MarkovBlanket`,
                         `BlanketChronologicalBridge`)
  SOA/Bounded/**         Time-bounded MDL / epiplexity & Hadamard PRG (`TimeBoundedMDL`),
                         unified optimal Koppel sophistication & Bennett logical depth
                         (`SophisticationDepth`, `LogicalDepthWitness`, `HighSophistication`),
                         and CEGIS / speed-prior frontiers (`SporeFrontier`)
  SOA/Quantum/**         Quantum instruments (`Instrument`), shared qubit gates (`QubitGates`),
                         Local/Noncontextual Friendliness (`LocalFriendliness`), QRF &
                         Stinespring bulk-isometry indistinguishability (`SelfEvidence`),
                         native `CFC` quantum entropy, DPI, SSA, Holevo, Helstrom, Pinsker,
                         Uhlmann & Fuchs–van de Graaf (`Entropy`, `RelativeEntropyDPI`,
                         `PinskerFidelity`), Quantum–Solomonoff trajectory merging
                         (`TrajectoryMerging`), Euclidean Gaussian mean width
                         (`GaussianMeanWidth`), CAR / Fock-space projectors (`FermionicFock`),
                         Strassen tensor spectrum, Positivstellensatz, asymptotic rank,
                         Tao slice rank & Ellenberg–Gijswijt cap sets (`SpectralGeometry`,
                         `StrassenSpectrum`, `AsymptoticRank`, `SliceRank`,
                         `SupportFunctional`), and Quantum Darwinism decoherence + Zurek
                         entropy curve (`QuantumDarwinism`, `DarwinismEntropy`)
  SOA/Papers/**          Literature formalisations (Armstrong, Bostrom, Briggs, Neal, De Se,
                         Olum, Grace, Sandberg, Mariven, Müller, Incubator, Autodidactic)
  SOA/Embedded/**        Multi-observer emergent worlds (`OntologicalWorld`), coordinate-free
                         causal cones (`CausalSelfLocation`), and static + dynamic + finite
                         Hahn–Banach Infra-Bayesianism (`InfraPhysicalism`,
                         `InfraRepresentation`, `InfraUpdating`, `InfraMDP`)
  SOA/Selection/**       Cosmological natural selection (`CosmologicalSelection*`), speed prior,
                         multitype Galton–Watson (`GaltonWatson/{Basic,KestenStigumL2,
                         KestenStigumLLogL,Extinction,Spine}`), and timeless/cutoff stochastic
                         DAGs (`TimelessDAG`)

Layer 3 — Umbrella
  SOA.lean               Imports all 174 modules; defines nothing
```

## Design & Proof-Engineering Invariants

1. **Binder, import, & axiom discipline.** `[leanOptions] autoImplicit = false` is enforced package-wide in `lakefile.toml`; 173 of 174 modules use targeted imports (with only the foundational `SOA/Solomonoff/Basic.lean` `module` root using `public import Mathlib`). Every theorem builds with zero `sorry`, zero `native_decide`, zero custom `axiom` declarations, and zero non-`module` compiler warnings. All declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.
2. **Weights come from computability, not hand-tuning.** Bridge, hypothesis, and predictor weights arise from machine codes (`2^{-|w|}` inside universal monotone or prefix machines, Kolmogorov complexity `Km`/`KU`/`KP`, Levin `Kt`, or Schmidhuber's `S`), or are universally quantified over arbitrary positive/nonnegative weights. Explicit numeric weights appear only in named counterexamples and sharpness witnesses.
3. **Clean separation of mathematical domains (no false transitive dependencies).**
   - `SOA/Topology/Brouwer` imports only targeted Mathlib modules; `SOA/Agency/Nash` imports only `SOA.Topology.Brouwer` and Mathlib.
   - Classical active-inference blankets (`SOA/Agency/MarkovBlanket`, `SOA/Agency/BlanketChronologicalBridge`, bundled via `GenerativeEnv`/`GenerativeAgent`) and classical Bell post-selection (`SOA/Bell/PostSelection`) live in `Agency` and `Bell` with zero quantum-matrix dependencies; `BlanketChronologicalBridge` imports lightweight `SOA.Bounded.Dist` without compiling PRGs or OWPs.
   - `SOA/Selection/GaltonWatson/{Basic,KestenStigumL2,KestenStigumLLogL,Extinction,Spine}` depend solely on Mathlib and Layer-0 `SOA/LinearAlgebra/PerronFrobenius*`, decoupled from cosmological selection and literature modules.
   - `SOA/Quantum/QubitGates`, `SOA/Quantum/LocalFriendliness`, and `SOA/Quantum/SelfEvidence` have zero transitive dependency on `SOA/Quantum/SpectralGeometry`, and `SOA/Quantum/TrajectoryMerging` imports Layer-0 `SOA/Solomonoff/Rat` with zero cross-pillar dependency on `SOA/Agency/*`.
   - `SOA/Quantum/GaussianMeanWidth`, `SOA/Quantum/FermionicFock`, and `SOA/LinearAlgebra/RankFactorization` decouple Euclidean integral geometry, CAR/Fock representation theory, and matrix rank algebra from `SpectralGeometry` and `QuantumDarwinism`.
   - `SOA/Solomonoff/Search/CodeSpace`, `SOA/Bounded/Dist`, and `SOA/Bounded/SophisticationDepth` decouple code-space Levin search, finite distributions, and Koppel sophistication/Bennett depth from PRGs and OWPs (`Variety.lean` imports `SophisticationDepth` directly).
4. **Canonical shared substrates & cross-pillar unification.**
   - Finite distributions (`SOA.Bounded.Dist`) carry `Dist.equivPMF : Dist α ≃ PMF α`, `pinsker_klDiv2`, `expect_eq_sum_fiber`, `two_mul_probSet_sub_le_l1`, and `Dist.prodMarginal`/`mutualInfo2`, and are reused across `TimeBoundedMDL`, `SporeFrontier`, `BlanketChronologicalBridge`, and `Quantum/Instrument`.
   - Optimal prefix complexity in `SophisticationDepth` (`progPrefixMachine`, `progKP`) proves bidirectional $O(1)$ equivalence `progKP_equiv_KP` with `SOA.Solomonoff.PrefixMachine.Optimal` and carries deterministic, injective-seed, and arbitrary-generator algorithmic-probability slow growth on one machine, while `M.KP`-based `soph`/`timeSoph` unify `SophisticationDepth`, `LogicalDepthWitness`, `HighSophistication`, and `Papers/Autodidactic/Variety`.
   - `SOA.Agency.ReflectiveOracle.Sampling` constructs a single `univReflectiveCode` generating `reflectiveM O` for every `IsReflectiveOracle O`, directly grounding unconditional Kusum calibration (`sum_expectedSqIntervalDist_reflectiveM_le`) and `GrainOfTruth` opponent priors.
   - `SOA.Quantum.QuantumDarwinism` unifies `SpectralGeometry.SpectralPoint.recordPrice`, `GaussianMeanWidth.meanWidth_insert_eq_iff_mem_convexHull`, `Instrument.DensityOp`/`POVM`, `Bounded.Dist.mutualInfo2`, and `SelfEvidence.partialTraceRight` pointer decoherence.
   - `SOA.Embedded.CausalSelfLocation` maps coordinate-free `SiteWorld` cones directly onto `coneMachine` and `SOA.Problems.BeautySailor`, and `SOA.Embedded.InfraPhysicalism` contrasts Knightian-action `marivenPumpedInfra_eval = 1/2` directly against SIA `6/11` pumping on `SOA.Stream.Example.pumped`.
5. **Custom computability automation (`SOA/Solomonoff/Tactic.lean`).** Data-driven `primrec_tac`, `computable_tac`, and `primrec_of_fintype` are deployed at 430 sites across 56 modules in `Solomonoff`, `Agency`, `Bounded`, `Embedded`, `Quantum`, and `Papers`.
