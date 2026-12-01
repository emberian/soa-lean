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

## The toys (to be deleted once their faithful content is ported)

`SOA/FourWorld.lean` (the former toy root), `SOA/General.lean`, `ContentAddressed`,
`InfoCriterion`, `Sculpture`, `Decision`, `Multiverse`, `Shadow`, `Simulation`,
`UDASSA`, `Infinite`, `FNC` (until `Infinite` is ported), `Papers/Incubator/Machine` (its generic
L-dependence instance and its link to the toy), and the deprecated aliases.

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
  `SOA/General.lean` so that `Decomposition.lean` imports no toy. They keep the namespace
  `SOA.General` while the toys that use them exist; rename when `General.lean` is deleted.
- `SOA/Problems/Basic.lean` holds `Coin`, `Side`, `World` (namespace `SOA.Problems`), so no
  problem model imports the toy root.

Faithful content to port (per the audits): the impossibility core and its source-slip findings;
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
5. Core gaps: Levin for finite alphabets; a rate for k-step merging.
