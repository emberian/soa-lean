import SOA.Solomonoff.Muller.Prior
import SOA.Solomonoff.Muller.Encoding
import SOA.Solomonoff.Muller.Persistence
import SOA.Solomonoff.Muller.AlmostSure
import SOA.Solomonoff.Muller.Emergence

/-!
# Müller's *Law without law*: the core theorems

Markus P. Müller, *Law without law: from observer states to physics via algorithmic information
theory*, Quantum 4, 301 (2020), arXiv:1712.01826, takes algorithmic probability over the finite
bit strings ("observer states") as fundamental. This directory formalises the theorems of his
Sections 3–5 on top of `SOA.Solomonoff`. The list below maps his numbered statements to this
development.

Two differences of setting run through everything.

* Müller's computable measures `μ` appear here as *machine-computed* measures: `M T` for a
  monotone machine `T` with `IsBitMeasure fun x => (M T x).toReal`. His constant `2^{-K(μ)}` is
  `2⁻¹ ^ w.length` for a program `w` with `Simulates U T w`. That every computable measure is
  `M T` for some `T` (part of his Theorem 2.4) is not proved here.
* His postulates use the *algorithmic prior* `P`, the Solomonoff normalisation of `M`. Here it is
  `algPrior U` as a function on strings, with its transition probabilities `normCond`. It is not
  constructed as a measure on infinite sequences, so events of infinite sequences are measured
  on the fair-coin tape, the probability space on which `M U` is defined.

## Müller's numbered statements

* **Def. 2.1, 2.2** (`M_T`, `Km`, (semi)measures). Earlier files: `M`, `Km`, `IsBitMeasure`,
  `IsBitSemimeasure`, `cond`.
* **Thm 2.3** (universal monotone machine). Earlier file: `universalMachine_universal`.
* **Thm 2.4** (`M_T` enumerable; `M_U ≥ 2^{-K} m`). Earlier files, for `m = M T` only:
  `lowerSemicomputable_M`, `Simulates.dominates`. That every enumerable semimeasure is some `M_T`
  is not attempted.
* **Def. 2.5, Lemma 2.6** (universal mixtures). Not attempted.
* **Solomonoff normalisation**, `P ≥ M`, `P(y | x) ≥ M(y | x)`. Proved, for one-letter `y`:
  `algPrior`, `M_le_algPrior`, `cond_singleton_le_normCond`,
  `Universal.sum_algPrior_append_singleton`.
* **Thm 3.3** (encoding invariance). Proved, over any alphabet for `M` and any finite alphabet
  for `P`: `Reencoding`, `Universal.reencode`, `M_reencode`, `algPrior_reencode`,
  `image_algPrior_universal_eq`, `image_M_universal_eq`. `Reencoding.ofChildren` and
  `Reencoding.range_map_append_singleton` show that `Reencoding` is his notion of
  structure-preserving map.
* **Def. 4.1** (sustainable computable test). `IsSustainableTest`, with the instance
  `isSustainableTest_allTrue`.
* **Thm 4.2** (persistence of regularities). Proved for `P`, for `M`, and for every semimeasure
  dominating `M`, with his bound `K log 2`: `Universal.sum_one_sub_passCond_le`,
  `Universal.tendsto_passCond`, `Universal.summable_failCond`,
  `Universal.tendsto_passCond_algPrior`, `Universal.tendsto_cond_replicate_true`,
  `Universal.tsum_cond_replicate_false_le`.
* **Lemma 4.3** (Solomonoff induction, asymptotic normalisation; he cites it). Proved from
  `sum_expectedSqError_le`: `ae_tendsto_condBit_sub`, `ae_tendsto_sum_condBit`,
  `ae_tendsto_normCondBit_sub`, `Universal.ae_law_predictsAlong_M`,
  `Universal.ae_law_predictsAlong_algPrior`, `Universal.ae_law_tendsto_sum_condBit_M`.
* **Thm 4.4** (asymptotic computability of statistics). Partial:
  `Simulates.exists_measurableSet_predictsAlong`, `Universal.exists_measure_predictsAlong_ge`.
  The convergence event, for the conditionals of `M` and of `P`, has probability at least
  `2^{-K}` under the fair-coin input measure of `U`, not under `P` as a measure on sequences.
* **Def. 4.5, Obs. 4.6** (computational ontological models). Only the machine model that he
  gives as his example: a `MonoMachine` with `IsBitMeasure`, and `MonoMachine.law`. General
  countable Markov processes are not formalised.
* **Assumption 5.1, Thm 5.2** (emergence of objective reality). Proved for one-bit
  continuations, with the third-person process a coin-driven monotone machine:
  `emergence_of_objective_reality`, `isBitMeasure_of_outputsForever`.
* **Obs. 5.3** (probabilistic zombies). Not attempted.
* **Obs. 5.4** (subjective immortality). See `SOA/Shadow.lean`.

Not available, and what each would need:

* Theorem 4.4 under `P`: a `Measure Tape` with cylinder function `algPrior U` (a Kolmogorov or
  Ionescu-Tulcea extension), and the transfer of `M ≤ P` from cylinders to the convergence
  event, which Müller calls "elementary measure theory".
* Theorem 5.2 for an arbitrary computational ontological model: that every computable Markov
  process on a countable state space with a computable read-out is the output law of a
  coin-driven monotone machine.
* Lemma 4.3 and Theorem 5.2 for continuations `y` longer than one bit.
-/
