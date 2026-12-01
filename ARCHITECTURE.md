# Architecture and the purge plan

## Target layout

```
SOA/Solomonoff/**   algorithmic probability (audited core). Depends on nothing below.
SOA/Stream/**       anthropic foundations: stream semimeasures, mixtures, validation,
                    experiments, exception rules. Depends only on SOA/Solomonoff.
SOA/Problems/**     faithful problem models (agents through time, forks, memory, death).
                    Depends only on SOA/Stream and SOA/Solomonoff. Own basic types.
SOA/Papers/<Author>/**  formalisations of specific papers on top of the above.
SOA.lean            umbrella: imports everything, defines nothing.
```

Rules:
- No module outside `SOA/Papers` imports a paper module. No module imports a toy module.
- **Weights come from the machinery, not from the author.** Bridge and hypothesis weights are
  program weights (`2^{-|w|}` codes inside a universal machine, Kolmogorov complexity via
  `Complexity`/`Coding`), or are explicitly universally quantified. Hand-picked numeric weights
  appear only in labelled examples.
- **Problems are semimeasures that a universal machine contains.** A problem model is a lower
  semicomputable semimeasure on streams; by Levin it is some `M T`, and by `M_eq_tsum_add_residual`
  it sits inside `M U` with a code weight. Claims about "SOA" are claims about `M U` (or about
  every universal `U`), not about a two-element mixture.
- Every applied module passes an independent fidelity audit (a different agent, with the
  primary source) and a re-check before it lands. Check files go in `lanes/audit-fable/`.

- `SOA/Selection/**` is an applied layer like `SOA/Papers/**`: it may import paper modules (e.g. `Papers/Olum`, `Papers/Mariven`); nothing in `Solomonoff`, `Stream` or `Problems` may import it.

## The toys

None. Every toy module has been deleted (purge log below). `SOA/` holds only the audited
layers `Solomonoff`, `Stream`, `Problems`, the applied layers `Papers`, `Selection`, `Bell`, and
the umbrella.

### Purge log

- **Deleted** (superseded by `SOA/Problems/*` and `SOA/Stream/*`): `SOA/Forgetful.lean`,
  `SOA/SleepingBeautyCanon.lean`, `SOA/DutchBooks.lean`, `SOA/Validation.lean`. Hitchcock's and
  Briggs's literal bets moved into `SOA/Problems/Betting.lean`; `Betting.toy_book_iff` (a
  comparison with the deleted protocol) went with them.
- **Deleted** after audited ports landed in `SOA/Papers/`: `SOA/Impossibility.lean`,
  `SOA/Duplication.lean`, `SOA/Bostrom.lean`. `SOA/FNC.lean` stays only because `SOA/Infinite.lean`
  (a toy) imports it.
- **Moved, no content change**: `SOA/DSIA.lean` → `SOA/Papers/Armstrong/DSIA.lean`;
  `SOA/DutchBooksGeneral.lean` → `SOA/Papers/Briggs/DutchBooksGeneral.lean`.
- **`SOA.lean` is now the umbrella.** The four-world toy it used to hold is
  `SOA/FourWorld.lean` (a toy, same declarations, namespace `SOA`).
- **`SOA/Solomonoff/Incubator.lean` is gone.** Its content and the incubator section of
  `Decomposition.lean` are `SOA/Papers/Incubator/Machine.lean`, which still imports the toy
  `SOA.FourWorld` for `cond_eq_labelPost`. `Decomposition.lean` no longer depends on it.
- **`SOA/Solomonoff/BridgeMixture.lean`** holds `Bridge`, `joint` and `post`, cut out of
  `SOA/General.lean` so that `Decomposition.lean` imports no toy. Now `SOA.Solomonoff.Bridge`,
  `SOA.Solomonoff.Bridge.joint`, `SOA.Solomonoff.Bridge.post`.
- `SOA/Problems/Basic.lean` holds `Coin`, `Side`, `World` (namespace `SOA.Problems`), so no
  problem model imports the toy root.

- **Final purge (2026-12-01, lane C2, plan `lanes/depth/toys.md`).** Deleted all twelve toy
  modules: `FourWorld`, `General`, `ContentAddressed`, `InfoCriterion`, `Sculpture`, `Decision`,
  `Multiverse`, `Shadow`, `Simulation`, `UDASSA`, `Infinite`, `FNC`, and
  `Papers/Armstrong/DSIA.lean` (folded in). Ported, on the audited layers:
  - `Infinite` → `Papers/Neal/Infinite.lean` (FNC with infinite populations on
    `Measure.infinitePi`; `matchProbE ε ⊤ = 1` is no longer stipulated: `fncPostE_top` follows from
    `infinitePi_someMatch` and needs `ν A ≠ 0`, which `fncPostE_top_of_measure_eq_zero` shows is
    necessary) and `Papers/Armstrong/InfiniteWorlds.lean` (D-SIA, SIA/SSA windows, `λ ⋆ q`,
    the Kraft counterexample, with `DSIA.lean` folded in).
  - `Shadow` → `Stream/Death.lean` (one normalisation, `normPred`/`normalize`; `Papers/Muller/Exotic`
    now uses it; `normalize (M U) = algPrior U`; the normalisation identity for `M U` itself,
    `normCond_eq_tsum`). The many-observer section was not ported.
  - `Decision` → `Papers/Armstrong/ADT.lean` (address egoist ≡ total, census egoist ≡ average,
    the disputed bet; tied to `Betting` wallets). The four-world numeric section was not ported.
  - `Simulation` → `Papers/Bostrom/Simulation.lean` (trilemma and (#) on Olum population models;
    the description-length section is `Papers/Muller/Exotic`).
  - `General`'s dilution theorem → `Papers/Olum/Population.lean`
    (`PopulationModel.tendsto_ssa_withBystanders` and its two counterexamples).
  - `Papers/Incubator/Machine.lean` no longer imports `FourWorld`; `cond_eq_labelPost` is gone
    (`cond_labelA_heads` states the same number).
  - Nothing ported from `FourWorld`, `ContentAddressed`, `InfoCriterion`, `Sculpture`,
    `Multiverse`, `UDASSA`, `FNC` (superseded; see `lanes/depth/toys.md`).

Faithful content to port (per the audits, now done): the impossibility core and its source-slip findings;
FNC (Neal); most of Bostrom; D-SIA; the general Dutch-book criterion; the FNC/SIA/SSA parts of
Infinite; the decision-theory correspondences (re-founded on per-person wallets).

## Stronger approaches

1. **Universal bridge mixtures.** Bridges as computable programs weighted by `2^{-K}`, mixed over
   *all* computable bridges inside `M U`. The frozen-odds result becomes a theorem about `M U`:
   bridges that agree on the history keep their prior (complexity) odds.
2. **Beauty vs the Sailor's Child, faithfully.** Distinct validation streams per child and bridge
   description cost in the model, the one place SOA's distinctive claim could live.
3. **Death and normalisation on the real `M`.** The shadow/immortality analysis on `M` (output
   stops) and Solomonoff normalisation (`algPrior`), not a finite toy class.
4. **Content tests over all computable predicates**, priced by `KU` of their index, with halting
   families and bystanders who share prefixes.
5. Core gaps, closed: Levin's theorem holds for every `Primcodable` alphabet (`Solomonoff/Levin`),
   and `Solomonoff/Convergence` gives the k-step rate.

## Consolidation of the anthropic layer (wave 3, lane A, after `lanes/depth/stream.md` and `papers.md`)

One statement of each fact, with the special cases as instances:

- **Frozen odds** is one lemma, `Stream.posterior_div_posterior_of_eq` (`Mixture.lean`):
  hypotheses that give the history the same probability keep their prior odds. Its copies are
  gone (`Exception.posterior_exceptOn_div`, `UniversalMixture.share_div_share_of_eq`,
  `Universal.exists_share_div_share_eq`, `UniversalBridge.share_filterThenEvent_div`,
  `Kernel.IsComputable.exists_frozen_odds`, `exists_filterThenEvent_frozen_odds`,
  `Experiment.posterior_address_div_census`); the two that carry modelling content remain as
  `example`s (exception rules in `HypothesisWeight`, address/census in `Experiment`).
  `Selection/SpeedPrior.posteriorM_div_frozen` belongs to another lane.
- `Stream/Exception.lean` is gone: the exception rules `Kernel.exceptOn`/`exceptAt` and their
  path-probability lemmas are in `Semimeasure.lean`; the hand-weight mixture results
  (`posterior_exceptOn_le`, `cond_mixture_exceptOn_singleton`, `validates_of_exceptOn`,
  `validates_exceptAt_iff`, `ae_exception_posterior`) are a section of `HypothesisWeight.lean`,
  next to their complexity-weight version (`exists_cond_M_replicate_bounds`).
- `Stream/UniversalBridge.lean` is gone (self-declared "Not met", superseded by
  `EncodedBridge`). `IsRat` moved to `UniversalSemicomputable`; `Kernel.IsComputable.exists_*`
  to `UniversalMixture`; rational experiments/bridges (`Experiment.IsRational`,
  `Bridge.isComputable_rule`, `Bridge.exists_M_eq_add`) and the survival filter to
  `EncodedBridge`; `filterThenEvent`'s path lemmas to `Experiment`. Dropped as restatements:
  the switch construction in `Validates` form (it is `Solomonoff/LDependence`), the
  degenerate `⊤`/`0` odds examples, `not_validates_half_and_quarter` (a numeric twin of
  `Validation.not_validates_both`), and the one-decomposition share lemmas.
- `Stream/Experiment.lean` keeps its content (address = census on single-observer experiments,
  repetition, the incubator rules, the `[1/3, 1/2]` bounds, the hack); the `13/30`, `17/42`
  numerics and the thirder-instance copies of `Divergence` are gone (one stays as an `example`).
- `Stream/SizeBias.lean` is the identity plus its genuine consequences; the sign/iff/odds/
  given-evidence restatements are gone, and `SizeBiasParadoxes.lean` is its Examples section.
- `Papers/Olum/Population.lean` is the single home of SIA/SSA on populations: Mariven's world
  posteriors (`Experiment.priorMeasure`, `tilt_eq_sizeBiased`, `Bridge.worldPosterior`,
  `worldPosterior_address`/`_census`) and `Papers/Sandberg/Anthropic.lean` (galaxy models) moved
  in; `Mariven` keeps its two claims. Olum's `tilt` is the size-biased law of the prior measure
  (`tilt_eq_sizeBiased`), proved once, here.
- `Papers/DeSe/Instances.lean` holds Halpern, Dorr, Titelbaum, Meacham and Bostrom's hybrid model
  as sections (namespaces unchanged); the twins `Titelbaum.lt_of_LC` (= `Dorr.pentad`) and
  `Halpern.elgaCred_eq_htCred_iff` (= `DeSe.elga_world_eq_ht_world_iff`) are gone.
  `DeSe.Rule.SyncPrinciple` is stated as Bayes on worlds (the prior conditioned on `K.worlds`),
  with `ht_sync` a lemma.
- `Problems/StreamMixture.lean` proves `cred = Stream.posterior`
  (`ofReal_cred_eq_sum_posterior`). The ℚ-valued `Problems.Experiment`/`Bridge`/`IsSemimeasure`
  stay: `Papers/Armstrong/Impossibility` (another lane) and all problem models are built on them,
  and the cast plus this theorem make the ℚ layer an exact image of the stream layer.
- `Problems/ContentTestMixture.lean` is cut to its audited survivors; the vacuous
  `exists_K_worldHA_le_of_map` and `sailor_not_separated` of `WorldReadingBridge` are gone.

## Consolidation of `SOA/Solomonoff/` (lane C1, after `lanes/depth/solomonoff.md`)

One copy of each construction, with the special cases as corollaries:

- `Levin.lean` is the alphabet-general construction (the former `LevinAlphabet.lean`); the
  binary theorems are its case `α = Bool`. The former binary twin is deleted.
- `Convergence.lean` holds the one set of sequence-measure definitions (`IsSeqMeasure`, `words`,
  `relEntropy`), the block chain rule and the k-step rate; the binary one-step theorem with its
  sharp constant is the case `k = 1` with binary Pinsker (now in `Pinsker.lean`).
  `BlockConvergence.lean` is gone; `wordsOfLength` is `words Bool`. `IsBitMeasure` and
  `IsBitSemimeasure` stay as the two-term binary interface (`isSeqMeasure_iff_isBitMeasure`).
- Müller: `Muller/OutputStream.lean` (output streams and their laws), `Muller/PriorMeasure.lean`
  (the algorithmic prior as a measure), `Muller/Emergence.lean` (Lemma 4.3, Theorems 4.4 and
  5.2, all horizons, each stated once for every semimeasure dominating `M U`). The one-bit
  ladder (`PredictsAlong`) and the `Merging.lean` index are gone; `Muller.lean` is the index.
- `SymmetryOfInformation.lean` proves the hard direction from the conditional coding theorem
  (it now imports `Prefix/ConditionalCoding`, which no longer imports it).
- `Semicomputable.lean` holds the standard notion and `of_iSup`; `DiscreteSemimeasure.lean`
  has one shortest-program weight lemma for `KP` and conditional `K`. `SemicomputableStandard`,
  `TwoPowNeg` (into `Complexity`), `Audit` (into `Combinators`), `ProgramLDependence` (into
  `LDependence`) and `Randomness/Dichotomy` (into `LevinSchnorr`) are folded.
