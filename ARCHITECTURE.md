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

## The toys (to be deleted once their faithful content is ported)

`SOA.lean` (as toy root), `SOA/General.lean`, `ContentAddressed`, `InfoCriterion`, `Sculpture`,
`Validation`, `Duplication`, `Forgetful`, `SleepingBeautyCanon`, `DutchBooks`, `Decision`,
`Multiverse`, `Shadow`, `Simulation`, `UDASSA`, `Infinite`, `Bostrom`, `FNC`, `Impossibility`,
`Solomonoff/Incubator` (its generic L-dependence instance), and the deprecated aliases.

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
