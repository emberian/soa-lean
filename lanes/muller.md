# Lane H: Müller, *Law without law* (Quantum 4, 301, 2020)

Source read: `source/muller/muller2020.txt`, Sections 2–5 (Defs 2.1–2.5, Lemma 2.6, Thm 3.3,
Def 4.1, Thm 4.2, Lemma 4.3, Thm 4.4, Def 4.5, Obs 4.6, Assumption 5.1, Thm 5.2, Obs 5.3).

## Files

- `SOA/Solomonoff/Muller.lean`: imports, and the list mapping his numbered results to ours.
- `SOA/Solomonoff/Muller/Prior.lean`: Solomonoff normalisation `algPrior` (his `P`), `normCond`.
- `SOA/Solomonoff/Muller/Encoding.lean`: Thm 3.3.
- `SOA/Solomonoff/Muller/Persistence.lean`: Def 4.1, Thm 4.2.
- `SOA/Solomonoff/Muller/AlmostSure.lean`: almost-sure form of the convergence theorem (Lemma 4.3)
  for any probability measure on sequences.
- `SOA/Solomonoff/Muller/Emergence.lean`: output streams of machines, Lemma 4.3 for `M`/`P`,
  Thm 4.4 (fair-coin version), Assumption 5.1 and Thm 5.2.

No existing file was edited.

## Design decisions

- His computable measures `μ` are machine-computed measures: `M T` with
  `IsBitMeasure fun x => (M T x).toReal`. `K(μ)` is the length of a `w` with `Simulates U T w`.
- `P` is defined on strings only (`algPrior`). Events about infinite sequences are measured on
  the tape space. So Thm 4.4 is proved for the fair-coin measure, not for `P` as a measure.
- Thm 4.2 is proved once for any bit semimeasure `ν ≥ M U`, then instantiated at `M U` and at
  `algPrior U`. For a semimeasure "fails next" (`failCond`) and "does not pass next"
  (`1 - passCond`) differ; both sums are bounded by `K log 2`.
- Thm 3.3 is proved for prefix-order-preserving computable bijections over any alphabet, not only
  the letterwise case; `Reencoding.ofChildren` / `Reencoding.range_map_append_singleton` show
  this is the same as his `φ(ε) = ε`, `φ{x0,x1} = {φ(x)0, φ(x)1}`.
- The bit `true` needed a mirror of `sum_expectedSqError_le` (which is about `condFalse`):
  `sum_expectedSqErrorBit_le`, obtained by swapping the two bits.

## Not done

- Thm 4.4 under `P` as a measure on sequences (needs an extension theorem for `algPrior` and the
  transfer of `M ≤ P` to the convergence event).
- Thm 5.2 for general countable computable Markov processes (only coin-driven monotone machines),
  and for continuations longer than one bit.
- Def 2.5 / Lemma 2.6 (universal mixtures), the converse half of Thm 2.4, Obs 5.3.

## Verification

- `lake build SOA.Solomonoff.Muller`: green (log: `lanes/muller-logs/build.log`).
- `#print axioms` on 31 results: all `[propext, Classical.choice, Quot.sound]`
  (`lanes/muller-logs/axioms.log`).
- Non-vacuity: `isSustainableTest_allTrue` (test), `Reencoding.bitFlip` (reencoding),
  `isBitMeasure_M_copy` with `Universal.ae_tendsto_cond_copy` and the closing `example` of
  `Emergence.lean` (measure-computing machine), `universalMachine_universal` (universal `U`).

## Second quest: closing the gaps (new files only)

- `SOA/Solomonoff/Levin.lean`: Levin's theorem. `levinMachine`,
  `exists_monoMachine_M_eq_of_ne_nil`, `exists_monoMachine_M_eq`, `exists_monoMachine_M_eq_iff`.
  Construction: per-level table of (input word, owned output); each stage inherits, then tops up
  one requested string from its parent's free words. Computability: iterate a computable step;
  only `q` is not primitive recursive.
- `SOA/Solomonoff/Muller/SeqMeasure.lean`: `seqMeasure μ` (measure on sequences with cylinder
  function `μ`), built from `Measure.infinitePi` over the index type `List Bool` (one independent
  bit per history), not from Ionescu-Tulcea directly. `measure_ext_of_cyl`, `smul_le_of_cyl_le`.
- `SOA/Solomonoff/Muller/PriorMeasure.lean`: `algPriorMeasure U`; Thm 4.4 under `P`
  (`Simulates.algPriorMeasure_predictsAlong_ge`); Thm 4.4 / 5.2 for every lower semicomputable
  measure; `ComputableApprox.lowerSemicomputable`, `ComputableApprox.exists_monoMachine`.

Not done: multi-bit continuations (needs a block version of the KL chain rule or a merging
theorem; the one-step a.s. result does not control off-path conditionals). §6.1/§6.2 contain no
numbered formal statements; they apply Thm 4.4/5.2 and Obs 5.3 informally.

`SOA/Solomonoff/Muller.lean` was not edited (new files only), so its module doc still lists
Thm 4.4 as partial and the converse of Thm 2.4 as not attempted; it also does not import the
three new modules (the lakefile glob builds them anyway).

Logs: `lanes/muller-logs/build2.log`, `axioms2.log` (15 results, all
`[propext, Classical.choice, Quot.sound]`), `lint2.log`.
