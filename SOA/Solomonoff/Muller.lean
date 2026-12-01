import SOA.Solomonoff.Muller.Prior
import SOA.Solomonoff.Muller.Encoding
import SOA.Solomonoff.Muller.Persistence
import SOA.Solomonoff.Muller.AlmostSure
import SOA.Solomonoff.Muller.Emergence
import SOA.Solomonoff.Muller.PriorMeasure
import SOA.Solomonoff.Levin
import SOA.Solomonoff.Merging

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
  `2⁻¹ ^ w.length` for a program `w` with `Simulates U T w`. Every lower semicomputable (in
  particular every computable) measure is `M T` for some `T` by Levin's theorem
  (`SOA.Solomonoff.Levin`), so this loses no generality.
* His postulates use the *algorithmic prior* `P`, the Solomonoff normalisation of `M`. Here it is
  `algPrior U` as a function on strings, with its transition probabilities `normCond`, and as a
  measure on infinite sequences, `algPriorMeasure U` (`SOA.Solomonoff.Muller.PriorMeasure`).

## Müller's numbered statements

* **Def. 2.1, 2.2** (`M_T`, `Km`, (semi)measures). Earlier files: `M`, `Km`, `IsBitMeasure`,
  `IsBitSemimeasure`, `cond`.
* **Thm 2.3** (universal monotone machine). Earlier file: `universalMachine_universal`.
* **Thm 2.4** (`M_T` enumerable; `M_U ≥ 2^{-K} m`). Earlier files, for `m = M T` only:
  `lowerSemicomputable_M`, `Simulates.dominates`. Conversely, every enumerable semimeasure is some
  `M_T` (Levin): `exists_monoMachine_M_eq_iff`.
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
* **Thm 4.4** (asymptotic computability of statistics). Proved under `P` as a measure on
  sequences, for every lower semicomputable measure: `Universal.algPriorMeasure_predictsAlong_ge`
  (and the tape-measure version `Simulates.exists_measurableSet_predictsAlong`).
* **Def. 4.5, Obs. 4.6** (computational ontological models). Only the machine model that he
  gives as his example: a `MonoMachine` with `IsBitMeasure`, and `MonoMachine.law`. General
  countable Markov processes are not formalised.
* **Assumption 5.1, Thm 5.2** (emergence of objective reality). Proved for continuations of
  every length, uniformly in the horizon, with the third-person process a coin-driven monotone
  machine: `emergence_of_objective_reality` (one bit), `emergence_of_objective_reality_mergesAlong`
  (all lengths, via Blackwell–Dubins in `SOA.Solomonoff.Merging`), `isBitMeasure_of_outputsForever`.
* **Obs. 5.3** (probabilistic zombies). Not attempted.
* **Obs. 5.4** (subjective immortality). See `SOA/Shadow.lean`.

Not available, and what each would need:

* Theorem 5.2 for an arbitrary computational ontological model: that every computable Markov
  process on a countable state space with a computable read-out is the output law of a
  coin-driven monotone machine.
* A convergence *rate* for k-step predictions (merging is proved without a rate).
-/
