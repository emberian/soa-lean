# Architecture

`SOA` is organized as an acyclic six-layer hierarchy of 125 Lean 4 modules on top of Mathlib (`v4.36.0`), with a single zero-definition umbrella module [`SOA.lean`](SOA.lean).

## Dependency DAG

```text
Layer 0 — Foundations
  SOA/LinearAlgebra/**   Perron–Frobenius theory for primitive and irreducible nonnegative matrices
  SOA/Solomonoff/**      Monotone/prefix machines, Levin's theorem, Kolmogorov complexity,
                         algorithmic randomness, Solomonoff convergence, Blackwell–Dubins merging,
                         Müller's algorithmic prior, Levin search, and `primrec_tac`/`computable_tac`

Layer 1 — Stream, Problem, and Nonlocality Substrates
  SOA/Stream/**          Stream semimeasures, mixtures, frozen odds, validation, size bias,
                         death/normalization, and asymptotic frequency-forcing dichotomy
  SOA/Problems/**        Temporal and branching observer models, Dutch-book wallets, and
                         stream-mixture equivalence (`ofReal_cred_eq_sum_posterior`)
  SOA/Bell/**            Bell/CHSH polytopes (Fine), Tsirelson's bound, measurement dependence,
                         setting information, and algorithmic Bell independence

Layer 2 — Frontier Pillars & Literature Formalisations
  SOA/Agency/**          Chronological semimeasures & AIXI duality, selected-bits prediction,
                         Joint AIXI, Kuhn–Brouwer–Tychonoff fixed points, reflective oracles, and
                         multi-agent reflective Grain of Truth & Kalai–Lehrer regret
  SOA/Bounded/**         Time-bounded MDL (`epiplexity`, `timeEntropy`), `Dist ≃ PMF`, Pinsker,
                         program-basin mass, total-verifier CEGIS, and Consequencer retention
  SOA/Quantum/**         Quantum instruments & Naimark dilation, Local/Noncontextual Friendliness,
                         QRF & Stinespring bulk-isometry indistinguishability, Markov blankets,
                         active inference, and Strassen/Gaussian shared-record spectral geometry
  SOA/Papers/**          Literature formalisations (Armstrong, Bostrom, Briggs, Neal, De Se,
                         Olum, Grace, Sandberg, Mariven, Müller, Incubator, Autodidactic)
  SOA/Embedded/**        Multi-observer emergent worlds, interactive public channels & refining
                         reports, coordinate-free causal cones, and Infra-Bayesian physicalism
  SOA/Selection/**       Cosmological natural selection, speed prior, multitype Galton–Watson
                         (`L²` and `L log L` Kesten–Stigum), and timeless/cutoff stochastic DAGs

Layer 3 — Cross-Pillar Unification Bridges & Umbrella
  SOA/Quantum/BlanketChronologicalBridge.lean
                         Connects `Quantum.SelfEvidence.DynamicalBlanket` and `variationalFreeEnergy`
                         to `Agency.Chronological` (`dual`, `policyValue`) and `Bounded` (`klDiv2`)
  SOA.lean               Imports all 125 modules; defines nothing
```

## Design & Proof-Engineering Invariants

1. **Axiom discipline.** Every theorem in the repository builds with zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations. Headline declarations carry explicit `#print axioms` checks depending exclusively on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Weights come from computability, not hand-tuning.** Bridge, hypothesis, and predictor weights arise from machine codes (`2^{-|w|}` inside universal monotone or prefix machines, Kolmogorov complexity `Km`/`KU`/`KP`, Levin `Kt`, or Schmidhuber's `S`), or are universally quantified over arbitrary positive/nonnegative weights. Explicit numeric weights appear only in named counterexamples and sharpness witnesses.
3. **Canonical shared substrates instead of siloed duplicates.**
   - Lower semicomputability (`SOA.Solomonoff.LowerSemicomputable` and `SOA.Solomonoff.Prefix.LowerSemicomputableReal`) is shared across `Solomonoff`, `Stream`, and `Agency`.
   - Finite-alphabet distributions in `SOA.Bounded.TimeBoundedMDL` (`Dist`) carry a direct equivalence `Dist.equivPMF : Dist α ≃ PMF α`, connect to `SOA.Solomonoff.Pinsker` via `pinsker_klDiv2`, and prove invariance (`progKP_equiv_KP`) between optimal prefix machines in `ProgramSpace` and `SOA.Solomonoff.Coding.PrefixMachine.Optimal`.
   - Active-inference Markov blankets (`SOA.Quantum.SelfEvidence.DynamicalBlanket`) embed directly into chronological environment/policy pairs (`SOA.Agency.Chronological`) via `SOA.Quantum.BlanketChronologicalBridge`, equating active-inference trajectory laws with Wood–Sunehag–Hutter `dual` measures and variational free energy (in bits) with `Bounded.klDiv2` and `crossEntropy`.
   - Coordinate-free causal site worlds (`SOA.Embedded.CausalSelfLocation`) map onto `SOA.Problems.BeautySailor` (`BeautySailorUnification`), proving why bare arousal tokens collapse Beauty and the Sailor's Child into `[1/3, 1/2]` while complexity-enriched past lightcones force the `1/3 + O(2^{-K})` Sailor limit.
   - Infra-Bayesian bridge transforms (`SOA.Embedded.InfraPhysicalism`) instantiate directly on `SOA.Solomonoff.Bridge` and `SOA.Stream.Example.pumped` (`AnthropicBridgeComparison`), contrasting SIA multiplicity pumping (`SOA.Papers.Mariven.MultiplicityPumping`) with infra-physicalist `pumping_zero_leverage`.
4. **Custom proof automation for computability (`SOA/Solomonoff/Tactic.lean`).** Recursive `TacticM` elaborators `primrec_tac` and `computable_tac` synthesize `Primrec`, `Primrec₂`, `Computable`, and `Computable₂` proofs across tuple projections, arithmetic, option/list/sum eliminators, bounded folds, and local context hypotheses, replacing verbose manual combinator chains.
5. **Single canonical statement per theorem.** Frozen posterior odds (`Stream.posterior_div_posterior_of_eq`), alphabet-general Levin's theorem (`Solomonoff.exists_monoMachine_M_eq_iff_tsum_le`), $k$-step Solomonoff convergence (`Solomonoff.sum_expectedSqBlockDist_le`), Solomonoff death/survival normalization (`Stream.normPred_mixture`, `normCond_eq_tsum`), and size-biased tilting (`Papers.Olum.Experiment.tilt_eq_sizeBiased`) are each proved once in full generality and instantiated downstream.
