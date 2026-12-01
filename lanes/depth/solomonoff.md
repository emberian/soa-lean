# Depth review: `SOA/Solomonoff/` (51 modules, 18,271 lines)

Read-only review. I classified headlines by reading the proofs: their length, what they call, and whether
the definitions were set up so that the headline just unfolds.

## Status after consolidation (lane C1, 2026-12-01)

`SOA/Solomonoff/` went from 51 modules / 18,271 lines to 43 modules. Outside `BridgeMixture` and
`Decomposition` (lane C2's), the 49 → 41 files went from 17,646 to 16,006 lines: 8 files and
1,640 lines removed, no theorem weakened. Done, by the top-10 numbering below:

1. **Done.** `Levin.lean` is the alphabet-general construction (the former `LevinAlphabet.lean`,
   namespace `Levin`, machine `levinMachine`); the binary `exists_monoMachine_M_eq_of_ne_nil` /
   `_eq` / `_eq_iff` and `le_nil_of_superadditive` are corollaries at `α = Bool` via
   `Fintype.sum_bool`. Importers unchanged (same module name). (The root's commit `da8ba8c`
   picked this step up from the shared index.)
2. **Done.** No `PredictsAlong` ladder: Lemma 4.3, Thm 4.4 and Thm 5.2 are stated once, for all
   horizons and every semimeasure dominating `M U` (`Universal.ae_law_mergesAlong`,
   `Universal.algPriorMeasure_mergesAlong_ge`, `Universal.ae_seqMeasure_mergesAlong`), with
   `Universal.ae_law_mergesAlong_algPrior` the one named instance (Thm 5.2). The two
   `emergence_of_objective_reality*` conjunctions are index entries in `Muller.lean`. The
   simulation transfers are two lemmas (`Simulates.exists_tapeMeasure_ge_of_ae_law`,
   `Simulates.exists_algPriorMeasure_ge_of_ae_law`) instead of per-statement copies.
   Files: `Muller/OutputStream.lean` (streams, laws), `Muller/Emergence.lean` (the theorems; the
   former `Merging/Muller.lean`).
3. **Done.** The symmetry-of-information hard direction is `PrefixMachine.Optimal.add_K_le_KP`,
   from `CondPrefixMachine.Optimal.le_twoPowNeg_K` applied to `μ (x,k) y = 2^{k-c} 2^{-K(x,y)}`
   (row bound: `PrefixMachine.tsum_twoPowNeg_KP_pair_le` + `tsum_programs_le`). It gives the
   bound directly for the optimal `W`, so `symmetry_of_information` needs no third constant.
   `SymmetryOfInformation.{firstHalt, requestAt, requests, computable₂_requests,
   firstHalt_unique, exists_requests_eq, inv_two_pow_sub, tsum_reqWeight_requests_le}` and
   `exists_condPrefixMachine` are gone.
4. **Done.** One set of definitions (`IsSeqMeasure`, `words`, `relEntropy`) in `Convergence.lean`;
   `BlockConvergence.lean` deleted; `wordsOfLength` is `words Bool`; `logRatio` deleted. The
   binary one-step theorem `sum_expectedSqError_le` is the block chain rule at `k = 1` with
   binary Pinsker (moved to `Pinsker.lean`), keeping `log(1/c)/2`. The stale "no k-step rate"
   claims are gone (`Merging.lean` deleted; `Muller.lean` points to
   `sum_expectedSqBlockDist_le`). Kept: `IsBitMeasure`/`IsBitSemimeasure` as the two-term binary
   interface (38 + 44 uses in 9 files, Stream and Papers included), bridged by
   `isSeqMeasure_iff_isBitMeasure`.
5. **Done.** `LDependence.lean` absorbs `ProgramLDependence.lean`. Headline replaced by the
   matched pair: `Simulates.inv_two_pow_mul_cond_le` / `cond_invariance` (factor
   `2^{|w|+|w'|}`) and `cond_switch_error` (constant `k`, error `2·2^{-k}/M D h`), with the
   negative test `Universal.exists_cond_lt` (no machine-independent factor).
   `universal_cond_unconstrained`, `programUniversal_cond_unconstrained` and
   `programUniversal_cond_tendsto_one` deleted.
6. Out of scope (lane C2).
7. **Done (prune + deepen).** `Search/Levin.lean` keeps `levin`, `kt_le_iff`, `levinSearch_partrec`;
   `kt_lt_of_bounds`, `frontier`, `searchCostLB`, `Full`, `le_costBefore`, the `twoStage_*` /
   `direct_*` family, `le_searchCostLB`, `gamma_full` and the two instances are gone. New:
   `SOA.Selection.mixS_le_two_mul_twoPowNeg_kt`, Schmidhuber's (47) `S(h) ≤ 2·2^{-Kt(h)}` with
   `Kt` the phase of `Search.kt`, so SpeedPrior's import of `Search.Levin` is now used.
8. **Done.** `LowerSemicomputable.of_iSup` is one line from the standard version;
   `SemicomputableStandard` folded into `Semicomputable` (with `runMax`). `kpApprox`/`kApprox`
   and `twoPowNeg_KP_eq_iSup`/`twoPowNeg_K_eq_iSup` replaced by one
   `lowerSemicomputable_twoPowNeg_shortest` (any partial computable map), with `KP` and
   conditional `K` as instances.
9. **Done except `Prefix/MutualInformation`.** `Merging.lean` deleted (index in `Muller.lean`);
   `TwoPowNeg` in `Complexity` and `twoPowNeg_add_natCast` deleted; `Audit` in `Combinators`
   with one silent-machine lemma (`not_simulates_of_run_eq_nil`, `not_universal_of_run_eq_nil`)
   behind `switch_not_universal` and `not_programUniversal_silent`. Declined:
   `Prefix/MutualInformation` cannot go into `SymmetryOfInformation`, which `Prefix/Bounds`
   (needed by `MutualInformation` for `KP_pair_le_add`) now imports; `SOA/Bell/Algorithmic`
   also imports it.
10. **Done.** `_M`/`_algPrior` pairs in `Persistence` removed (`Universal.tendsto_passCond_M`,
    `tendsto_passCond_algPrior`, `summable_failCond_algPrior`, `tsum_cond_replicate_false_ne_top`);
    `Randomness/Dichotomy` merged into `LevinSchnorr` with the `by_cases` headline
    `isMLRandom_and_or_eventually` dropped (the dichotomy is `isMLRandom_iff_Km_two_sided` with
    `eventually_Km_take_add_le`).

## Verdict in one paragraph

This is the deepest cluster in the repo. Kraft–Chaitin, the coding theorem (unconditional and
conditional), symmetry of information, `K(y|x*) = K(y|x,K(x))`, Levin's semimeasure-to-machine
construction, the universal monotone machine, Solomonoff's convergence theorem with a k-step block
rate, Blackwell–Dubins merging, Levin–Schnorr, Ω random, Chaitin incompleteness, and the
Hutter–Muchnik non-convergence on a Martin-Löf random sequence are all real, and long. Most of the
shallowness sits in three places:

1. **The Müller wrapper layer.** `Muller/Emergence`, `Muller/PriorMeasure`, `Merging/Muller`, and
   partly `Muller/AlmostSure`. It is a one-bit ladder and an all-horizons ladder proved side by side,
   each with an `_M` copy and an `_algPrior` copy. The headlines are conjunctions of earlier lemmas.
2. **Twin constructions.** `Levin` vs `LevinAlphabet` (≈800 duplicated lines); `Convergence` vs
   `BlockConvergence`; the bespoke request stream in `SymmetryOfInformation` vs `ConditionalCoding`;
   `of_iSup` and `twoPowNeg_K*_eq_iSup` copy-pastes; `LDependence` vs `ProgramLDependence`.
3. **Micro and re-export files.** `Audit`, `TwoPowNeg`, `Merging.lean`, `BridgeMixture`, and
   `Prefix/MutualInformation`.

## Per-module table

D deep, S standard-but-shallow, R renaming/definitional, V vacuous-ish (counts are of advertised headlines).

| Module | D/S/R/V | Verdict | Reason |
|---|---|---|---|
| Audit | 0/1/0/0 | MERGE → Combinators | `silent_not_universal` is the third copy of the silent-machine argument (`switch_not_universal`, `not_programUniversal_silent`); `silent` = `silentMachine Bool`. |
| Basic | defs | KEEP | Frozen core definitions. |
| BlockConvergence | 3/3/1/0 | KEEP (absorb Convergence defs) | Block chain rule `expectedBlockKL_eq`, k-step rate, and the matching lower bound `exists_le_sum_expectedSqBlockDist` are real. `sum_expectedSqBlockDist_M_le` is an instantiation. Redefines `IsBitMeasure`/`wordsOfLength`/`logRatio` as `IsSeqMeasure`/`words`/`relEntropy`. |
| BridgeMixture | defs only | MOVE out of core | Toy-era `SOA.General.{Bridge,joint,post}` (namespace is not even `Solomonoff`). Only `Decomposition` and `Multiverse` use it. It belongs in `SOA/General.lean`. |
| Coding | 3/3/0/0 | KEEP | Coding theorem via Kraft–Chaitin requests (`tsum_reqWeight_requests_le`, `le_twoPowNeg_KP_ofSemimeasure`, `exists_optimal`). `twoPowNeg_add_natCast` duplicates `twoPowNeg_add`. |
| Combinators | 0/4/0/0 | KEEP | `switch`, `Simulates.trans`: plumbing the L-dependence files need. |
| Complexity | 1/6/2/0 | KEEP (absorb TwoPowNeg) | `PrefixMachine.toMono` is a real construction. The rest is definitions and one-liners. |
| ConditionalComplexity | 2/3/0/0 | KEEP | Universal conditional prefix machine (`universal_optimal`) and the conditional allocator. |
| Convergence | 2/1/2/0 | MERGE defs into BlockConvergence | Binary Pinsker (74 lines) and `sum_expectedSqError_le` are real. It is the k=1 binary twin of BlockConvergence, with parallel definitions. Keep it only as the sharp-constant corollary. |
| Decomposition | 1/2/3/0 | KEEP core, evict extras | `tapeMeasure_seq` and `tapeMeasure_produces_inter_worldEvent` are real (independence of tape segments). `M_composite` and `post_eq_cond_composite` are rewrites (R). `fixedDecoder` is an Incubator remnant used only by `Papers/Incubator/Machine`. `coinComposite` is a numeric instance. |
| DiscreteSemimeasure | 0/4/1/0 | MERGE twins | `LowerSemicomputable.of_iSup` repeats `StandardLowerSemicomputable.of_iSup` line for line. `twoPowNeg_KP_eq_iSup` is twinned by `twoPowNeg_K_eq_iSup` in Prefix/Semicomputable. |
| KmStandard | 2/2/1/0 | KEEP | The compactness/König lemma `describes_iff_exists_length` and `StdMonoMachine.toMono` are real faithfulness bridges. `Km_toStd` is true by definition. |
| KraftChaitin | 3/2/0/0 | KEEP | Online allocator `transition`/`exists_code`/`KP_ofRequests_le`: genuine combinatorics. |
| LDependence | 0/3/1/0 | KEEP + absorb ProgramLDependence; DEEPEN | `M_switch` is a measure computation. The headline is "a mixture's conditional tends to its heavy component" (S). `universal_cond_unconstrained` is a pair of earlier lemmas (R). |
| Levin | 2/1/0/0 | DELETE construction | A line-for-line twin of LevinAlphabet (same 70 lemma names: `inherit`, `promote`, `lev`, `cnt`, `free`, …). Keep only the binary statements, as corollaries of the α=Bool case. |
| LevinAlphabet | 2/1/0/0 | KEEP (the single copy) | Levin's theorem over any Primcodable alphabet: a real construction, with a negative test. |
| Measure | 2/4/1/0 | KEEP | `tapeMeasure_take_eq_shift_mem` (68 lines), `tapeMeasure_exists_prefix_mem`, and `M_eq_tsum_of_programMachine` (P_L = M). |
| Merging (umbrella) | re-export | DELETE | Imports only. Its "not proved here: a rate" is **stale**: BlockConvergence proves the k-step rate. |
| Merging/BlackwellDubins | 2/2/0/0 | KEEP | Merging of opinions, plus the Dirac counterexample showing `P ≪ Q` is needed. |
| Merging/Density | 1/3/0/0 | KEEP | Lévy upward theorem on the Cantor space. Mostly plumbing into Mathlib martingales. |
| Merging/Muller | 0/3/6/0 | MERGE (wrapper layer) | `ae_law_mergesAlong`, `_M`, `_algPrior`, and `emergence_of_objective_reality_mergesAlong` (a triple `.and`) instantiate `ae_mergesAlong` with the constant `2^{-|w|}`. |
| Merging/Semimeasure | 3/3/0/0 | KEEP | `ae_tendsto_div_prefixMass` (79 lines), `blockDist_le_add`, `ae_mergesAlong`: real. |
| Muller (umbrella) | re-export | KEEP as index, fix | A useful map from Müller's numbering to declarations. "Not available: k-step rate" is stale. |
| Muller/AlmostSure | 1/3/1/0 | KEEP lemma, drop one-bit headlines | `ae_tendsto_condBit_sub` (rate → a.s.) is a real route. The one-bit a.s. statements are k=1 of `ae_mergesAlong`. |
| Muller/Emergence | 0/4/4/0 | MERGE into Merging/Muller | `emergence_of_objective_reality` is `(…algPrior).and (…M)`. The `predictsAlong` family is subsumed by `MergesAlong.predictsAlong` (2 lines). `isBitMeasure_of_outputsForever` and `measurable_outSeq` are the real content. |
| Muller/Encoding | 0/4/3/0 | KEEP (paper is this shallow) | `M_reencode` is one `rw`. `Universal.reencode` and `image_M_universal_eq` are short. Müller's Thm 3.3 has no more content than this. `range_map_append_singleton` justifies the notion. |
| Muller/Persistence | 0/4/3/0 | KEEP | Thm 4.2 is a telescoping `log x ≤ x-1` plus the lower bound on M of the test path (faithful to the paper's own depth). `allTrue` items are instances. |
| Muller/Prior | 0/4/2/0 | KEEP | Definitions of the algorithmic prior; `M_le_algPrior`. |
| Muller/PriorMeasure | 0/4/2/0 | MERGE one-bit headlines | `algPriorMeasure_predictsAlong_ge` is the k=1 shadow of `algPriorMeasure_mergesAlong_ge`. `ComputableApprox.lowerSemicomputable` is real-ish. |
| Muller/SeqMeasure | 1/3/0/0 | KEEP | Builds a measure on sequences from cylinder values (path/treeMeasure, π-system uniqueness). |
| Pinsker | 2/1/0/0 | KEEP | Log-sum inequality and finite Pinsker against a subprobability. |
| Prefix/Bounds | 3/10/0/0 | KEEP | Mostly standard bounds (S). The counting results `card_filter_KP_add_lt`, `exists_length_add_KP_le` and `infinite_setOf_lt_KP` have real content. |
| Prefix/ConditionalCoding | 2/3/0/0 | KEEP | Conditional coding with the per-row condition. Written to handle `(x, K(x))`, but SymmetryOfInformation does not use it (see action 3). |
| Prefix/MutualInformation | 0/7/1/0 | MERGE → SymmetryOfInformation | Every theorem is `omega` arithmetic on `symmetry_of_information` and `KP_map_le`. |
| Prefix/Semicomputable | 1/8/0/0 | KEEP (infra) | Closure lemmas. `tsum_nat` (marginals) and `indicator_mem` carry the weight. |
| Prefix/ShortestProgram | 2/3/0/0 | KEEP | `K_length_le_K_program` and `card_shortest_programs_le`: real. |
| PrefixUniversal | 2/3/1/0 | KEEP | `IsProgramMachine.not_universal` (a real negative result) and `progMachine_simulates` (72 lines). |
| ProgramLDependence | 0/3/2/0 | MERGE → LDependence | `isProgramMachine_switch` is fair combinatorics. The headline is a 4-tuple of earlier lemmas. `programUniversal_cond_tendsto_one` is an instance. |
| Randomness/Deficiency | 1/3/1/0 | KEEP | The maximal inequality for antichain-bounded functions is real. `IsMLRandom.exists_forall_le` is one line. |
| Randomness/Dichotomy | 1/2/1/0 | MERGE → LevinSchnorr | `MLTest.exists_forall_Km_take_add_le` is real. The headline `isMLRandom_and_or_eventually` is a `by_cases` over two lemmas (R). |
| Randomness/Incompleteness | 3/2/1/0 | KEEP | Chaitin incompleteness; only finitely many bits of Ω are determined. |
| Randomness/LevinSchnorr | 4/5/1/0 | KEEP | The full TFAE, with negative tests (`not_levin_schnorr_of_not_optimal`). |
| Randomness/Omega | 2/3/0/0 | KEEP | Ω is lower semicomputable and ML-random. |
| Randomness/Prediction | 3/3/2/0 | KEEP | The best result in the cluster: the Hutter–Muchnik sequence, an ML-random sequence on which M fails to converge. |
| Randomness/Test | 0/5/1/0 | KEEP (infra) | ML tests and covers. |
| Search/Levin | 1/3/5/0 | DEEPEN or prune | `levin` is Kraft arithmetic (S). `frontier` is "monotonicity of costBefore" by its own docstring (R). The `twoStage_*` family is arithmetic on three Kt numbers, with tasks explicitly unrelated (R). `levinSearch_partrec` is real. Imports only Mathlib: disconnected from `PrefixMachine`/`KP`. |
| Semicomputable | 0/2/0/0 | KEEP (absorb Standard) | `lowerSemicomputable_M` is a short count. |
| SemicomputableStandard | 0/2/0/0 | MERGE → Semicomputable | Faithfulness check (`iSup_clearDen`); worth keeping, not worth a file. |
| SymmetryOfInformation | 2/2/1/0 | KEEP; DEEPEN via reuse | Real hard direction, but it carries its own request stream (`requests`, `firstHalt`, a 59-line `tsum_reqWeight_requests_le`). |
| TwoPowNeg | 0/6/0/0 | MERGE → Complexity | Six arithmetic lemmas. `twoPowNeg_add_natCast` (Coding) and `twoPowNeg_add_nat` (ContentAddressed) duplicate it. |
| Universal | 1/2/0/0 | KEEP | Construction of a universal monotone machine. |

Numeric-instance "paper checks" in this cluster are few and none of them found an error:
`M_coinComposite`, `isBitMeasure_M_copy`, `Search.Example.kt_fast = 3 / kt_slow = 11`, and
`prefixCount firstBit [true] 3 = 4`. They are fine as `example`s, not as headlines.

## Twin and duplicate inventory

- **Levin.lean ≡ LevinAlphabet.lean**: same construction, same lemma names. Levin.lean is used by
  `Stream/Mixture`, `Stream/UniversalMixture`, `Muller/SeqMeasure`, and `Muller/PriorMeasure` (for
  `Levin.two_mul_cast_mul`).
- **Convergence ↔ BlockConvergence**: `IsBitMeasure`/`IsSeqMeasure` (with an iff lemma bridging
  them), `wordsOfLength`/`words`/`bitWords` (three enumerations of words), and `logRatio`/`relEntropy`.
- **One-bit vs all-horizons Müller ladders**: Emergence + PriorMeasure + AlmostSure (`predictsAlong`)
  vs Merging/Muller (`mergesAlong`). Each also has `_M` and `_algPrior` copies.
- **Kraft–Chaitin request streams**: in Coding, in SymmetryOfInformation, and reused by ConditionalCoding.
- **`of_iSup`**: DiscreteSemimeasure vs SemicomputableStandard, with an identical proof body.
- **`twoPowNeg_KP_eq_iSup`** (DiscreteSemimeasure) vs **`twoPowNeg_K_eq_iSup`** (Prefix/Semicomputable),
  with identical proof shape.
- **Silent-machine non-triviality**: `silent_not_universal`, `switch_not_universal`, and
  `not_programUniversal_silent`.
- **`twoPowNeg (k + c)`**: TwoPowNeg, Coding, and ContentAddressed.
- **Incubator remnants**: `Decomposition.fixedDecoder`, plus a docstring pointer in ProgramLDependence.
- **BridgeMixture**: `SOA.General` definitions placed in the Solomonoff core.

## Top 10 deepen-or-delete actions (ranked by value)

1. **Delete the binary Levin construction.** Remove `Levin.lean`'s ≈800-line `Levin.*` namespace.
   Restate `exists_monoMachine_M_eq_of_ne_nil` / `_eq` / `_eq_iff` as corollaries of LevinAlphabet at
   `α = Bool`, using `Fintype.sum_bool` to turn the two-term superadditivity into the `∑` form.
   Re-point `Muller/PriorMeasure`'s `Levin.two_mul_cast_mul` and the Stream importers.
2. **Collapse the Müller one-bit ladder into the all-horizons one.** Derive every
   `ae_law_predictsAlong_*`, `algPriorMeasure_predictsAlong_ge` and
   `Universal.exists_measure_predictsAlong_ge` from the `mergesAlong` versions via
   `MergesAlong.predictsAlong`, and delete their independent proofs. Make
   `emergence_of_objective_reality(_mergesAlong)` (pure `.and` conjunctions) one-line entries in the
   `Muller.lean` index instead of headlines.
3. **Rederive the hard direction of symmetry of information from `ConditionalCoding`.** Apply
   `CondPrefixMachine.Optimal.K_le_of_le` to the lower semicomputable
   `μ (x,k) y = 2^{k-c}·2^{-KP(x,y)}`. Its row at `k = K(x)` sums to ≤ 1 by `tsum_programs_le`, and
   ConditionalCoding was written to tolerate the overflowing rows. This deletes
   `SymmetryOfInformation.{firstHalt, requestAt, requests, tsum_reqWeight_requests_le,
   exists_condPrefixMachine}`, about 150 lines.
4. **Unify Convergence and BlockConvergence.** Keep one set of definitions (`IsSeqMeasure`, `words`,
   `relEntropy`), and keep the binary one-step theorem only as a corollary that retains its sharp
   `log(1/c)/2` constant via binary Pinsker. Fix the stale "no k-step rate" claims in
   `Merging.lean` and `Muller.lean`: `sum_expectedSqBlockDist_le` is exactly that rate.
5. **Merge ProgramLDependence into LDependence, and deepen the L-dependence result.** The current
   headline ("a 2^{-k}-mixture's conditional tends to its heavy component") is folklore. The deep form
   is a matched pair:
   - (a) invariance: for universal U, V with mutual simulation constants c, c′,
     `2^{-(c+c′)} ≤ cond U h h′ / cond V h h′ ≤ 2^{c+c′}`;
   - (b) sharpness: `switch k U D` has constant k, and its conditionals realise any target to within
     `2·2^{-k}/M D h`.

   Together these say exactly how much universality constrains one-shot predictions.
6. **Get the toy-era and Incubator definitions out of the core.** Move `BridgeMixture`
   (`SOA.General.Bridge/joint/post`) to `SOA/General.lean`. Move `Decomposition.fixedDecoder` (and
   the `bitDecoder`/`coinComposite` instance) to `Papers/Incubator`. Demote the rewrite
   `post_eq_cond_composite` to a remark next to `tapeMeasure_produces_inter_worldEvent`.
7. **Deepen or prune Search/Levin.** `frontier` and the six `twoStage_*` / `direct_*` theorems are
   inequalities between three Kt numbers for tasks that the file says are unrelated. Either:
   - construct the conditional task (compose `codeTask` for W with one for θ|W), and prove
     `Kt(θ) ≤ Kt(W) + Kt(θ|W) + O(1)` and a separation instance; and build a `ProgramSpace` from a
     `PrefixMachine`'s domain via Kraft, so that `kt` meets `KP`;
   - or delete the twoStage family and keep `levin`, `kt_le_iff` and `levinSearch_partrec`.
8. **De-twin the semicomputability layer.** Make `LowerSemicomputable.of_iSup` the one-line
   `(StandardLowerSemicomputable.of_iSup …).lowerSemicomputable`. Fold `SemicomputableStandard` into
   `Semicomputable`. Derive `twoPowNeg_KP_eq_iSup` from `twoPowNeg_K_eq_iSup` through
   `PrefixMachine.toCond`, after adding `K_toCond = KP`, or derive it in the reverse direction.
9. **Fold the micro and re-export files.** Delete `Merging.lean`, moving its index into `Muller.lean`.
   Move `TwoPowNeg` into `Complexity` and delete `twoPowNeg_add_natCast` and `twoPowNeg_add_nat`
   (ContentAddressed). Move `Audit` into `Combinators`, keeping one silent-machine lemma
   parametrised over alphabet, in place of three. Move `Prefix/MutualInformation` into
   `SymmetryOfInformation`.
10. **State the Müller and merging wrappers once, for "any semimeasure dominating M U".**
    `Persistence` already does this with `hM`. Then replace the paired `_M` / `_algPrior` copies in
    `Merging/Muller`, `Emergence` and `Persistence` with one theorem and two one-line instances.
    Merge `Randomness/Dichotomy` into `LevinSchnorr`: its headline is a `by_cases` over
    `isMLRandom_iff_Km_two_sided` and `eventually_Km_take_add_le`.
