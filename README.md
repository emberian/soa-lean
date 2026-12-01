# Solomonoff induction in Lean 4, with applications to anthropics

[![build](https://github.com/emberian/soa-lean/actions/workflows/build.yml/badge.svg)](https://github.com/emberian/soa-lean/actions/workflows/build.yml)

Mostly this is a machine-checked development of **algorithmic probability** on top of Mathlib,
none of which Mathlib currently has (`SOA/Solomonoff/`):

- monotone machines on fair-coin tapes and Solomonoff's semimeasure `M`;
- an explicit **universal machine** built from `Nat.Partrec.Code`, with a primitive recursive
  run function;
- dominance and the **invariance theorem**;
- **Solomonoff's convergence theorem** (summed expected squared error `≤ ln(1/c)/2`, via a
  binary Pinsker inequality proved here);
- **lower semicomputability** of `M`;
- **Kolmogorov complexity** with invariance, computable-map bounds, Kraft, and `2^{-K} ≤ M`;
- prefix-free "program-then-stream" languages and their universal machine;
- universality leaves one-shot predictions unconstrained (cf. Leike & Hutter 2015);
- composite machines whose semimeasure is an exact mixture.

The **application** is anthropic reasoning with the prior taken over an observer's own stream of
observations, as Stuart Armstrong proposes in [*Stream of Observations Assumption
(SOA)*](https://www.lesswrong.com/posts/T2wrZFgALd7i5DCzC) (LessWrong, 2026-11-29). A program that
outputs your stream must generate a world, pick *whose* stream to output (a **bridge**), and
generate that observer's life. Classical anthropic theories reappear as kinds of bridge: a
census over a reference class is SSA, a fixed-address bridge is SIA, and a test on the stream's
content is SSA over the observers who pass it. The Sleeping Beauty / Sailor's Child analysis of
that post is one worked application; further directions are listed below.

## Audit status (2026-11-30)

Four independent audits (Claude Fable) checked whether the formal *models* are faithful, not
just whether proofs check. Their check files are in `lanes/audit-fable/`.

- **Algorithmic probability core (`SOA/Solomonoff/`): passed.** Definitions are standard or
  equivalent to standard; special cases are named. Two follow-up items are closed and
  re-audited: `Km` (cylinder programs) equals textbook monotone complexity up to O(1)
  (`Universal.Km_le_and_le`, `KmStandard.lean`), and `LowerSemicomputable` is exactly the standard
  notion (`lowerSemicomputable_iff_standard`). Levin's theorem holds for any alphabet (`Levin.lean`).
- **Bridge framework and applications: faithful as algebra, misleading as stated.** Nothing is
  formally false, but several headline readings below are artefacts of modelling collapses:
  - the factorisation world × bridge × life is a *restriction* of `P_L`, with no direct stream
    models, a fixed observer type and unnormalised weights;
  - every bridge shares one world-independent life kernel, and the worlds are one-shot;
  - Sleeping Beauty and the Sailor's Child are the same formal object;
  - validation (§1.4) is not modelled.

  On **whether history can pick the bridge**: an audit counterexample (4/7 vs 6/11,
  `lanes/audit-fable/C1_MixHistory.lean`) shows a census/address mixture moved by one observed past
  coin. But a follow-up audit found it relies on a *past duplication*. For histories made only of
  single-observer existence events (Armstrong's "fifth planet" kind of evidence), address and
  census coincide (`lanes/audit-fable/C4_Stream.lean`), so the history cannot separate them and
  their odds stay at the prior until the first multi-observer event. History discriminates only
  through past multi-observer events. So for an observer without them the original L-dependence
  stands, and Armstrong's "the thirder model is automatically validated" is not supported.
  The toy modules have been deleted (purge log in `ARCHITECTURE.md`); what they held that was
  not proved better elsewhere was ported onto the audited layers.

Lean 4.36.0, Mathlib `v4.36.0`. `lake build` is green. Every headline theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

| file | scope |
|---|---|
| `SOA.lean` | umbrella: imports every module, defines nothing |
| `SOA/Papers/Bostrom/Canon.lean` | Bostrom's canon (audited port) on a birth-rank experiment: Doomsday (`doomsday_bostrom = 1000/19`), Presumptuous Philosopher (a fixed-length Kraft code gives the full `10⁻¹²`, `presumptuous_flatCode`), Lazy Adam (future) and Eve's Card Trick (past), UN++. "No Doomsday" is conditional on census bridges carrying no weight in `P_L` (`one_lt_mixFactor_iff`) |
| `SOA/Papers/Neal/FNC.lean` | Neal's full non-indexical conditioning (audited port, self-contained): Beauty `(3−ε)⁻¹`, Sailor 1/3, convergence to SSA+SIA, and the reflection failure between genuine FNC credences (an O(ε) effect, `inv_three_sub_sub_le`) |
| `SOA/Papers/Neal/Infinite.lean` | FNC with infinite populations (Neal §6, §7.2) on the infinite product of detail laws: somebody matches with probability 1 iff `ν A ≠ 0` (`infinitePi_someMatch`, `matchProbInf_of_measure_eq_zero`), so FNC is the prior when every world is infinite (`fncPostE_top`, derived, not stipulated); every truncation converges to the infinite answer, but finite truncations do not commute with `ε → 0` (`fncPostOf_trunc_beauty`); FNC's preference for big worlds is bounded by `ν A` (`fncPostE_ge`) |
| `SOA/Papers/Armstrong/Impossibility.lean` | **Armstrong's anthropic impossibility theorem** (audited port): on Duplicate Sleeping Beauty no theory satisfies Simple Bayes, regularity and the law of total probability (`DSB.no_desiderata`), and each pair is satisfiable. Coherence is a structure field. Two genuine slips in the source (`inert_not_three_quarters`, `chosen_sia_billion`); post II's tl;dr is sharpened, not refuted. The forward slot bridge keeps Simple Bayes and regularity and drops total probability; it is Armstrong's inert-duplicate census theory, which he calls "redefining the problem" (`haltTheory_forward_eq_inert_census`) |
| `SOA/Papers/Briggs/DutchBooksGeneral.lean` | Dutch books at thirder odds for any finite world space: one agent's wallet, Sunday credence `cr` the agent's own. Briggs's immunity is the ⇒ direction of `exists_dutchBook_iff`; the converse (every accepted bet with negative thirder value completes to a book) is added here. With the slot theory's own Sunday credence 1/3, the agent is bookable (`bookable_of_sunday_third`) |
| `SOA/Papers/Bostrom/Simulation.lean` | Bostrom 2003: the trilemma (`trilemma`) and (#) on Olum population models: census and address bridges both satisfy it once conditioned on f_sim (`simCred_census`, `simCred_address`) and disagree unconditionally (1/4 vs 1/3). Any proportional bridge satisfies it, equal prices are not needed (`simCred_eq_of_proportional`, `simCred_unequal_prices`). Description-length pricing of simulations is `Papers/Muller/Exotic` |
| `SOA/Papers/Armstrong/ADT.lean` | Armstrong's anthropic decision theory on `Stream.Experiment` bridges: the address-bridge egoist accepts exactly the bets a total utilitarian accepts, the census egoist exactly those an average utilitarian accepts (`egoAccepts_addressBridge_iff`, `egoAccepts_censusBridge_iff`; the census hypothesis that every world has a copy is necessary, `censusBridge_needs_copies`); on the incubator these are `Betting.Wallet.total` and `Wallet.selfish`; "win 1 on heads, lose 3/4 on tails" is accepted by census egoists (+1/8) and loses in total (−1/4) |
| `SOA/Papers/Armstrong/InfiniteWorlds.lean` | Infinite worlds (Armstrong post III): SIA's loss of every bounded hypothesis, window dependence for galaxy-splitting exhaustions only, Armstrong's D-SIA (`2/(3+ε²)`; `E_q[D] = 1` but delaying the anchor gives `E_q[1/D] = 9/8`, possibly a slip in post III). "SOA is population-indifferent" holds only for complete per-world codes, i.e. census by construction; one shared Kraft code prefers the infinite world 2/3 (`sharedAddr_post`) |
| `SOA/Papers/Incubator/Machine.lean` | an explicit computable incubator machine (world bits, slot/census bridge with dyadic weights `a`, `c`, index bit, reveal). `cond (incubator j m k) [wake, labelA] [heads] = (a+2c)/(3a+4c)` exactly, Pre-label: `preLabel_heads`, `cond_early_heads` give the same value. `universal_thirder_and_halfer` is the generic L-dependence result applied to this machine: it holds for any target machine and carries no Sleeping Beauty content (the incubator outputs at most three symbols, so the hypothesis fails on any history long enough to validate anything). Also `M_incubator_eq_joint`: the machine is a world/bridge/life composite of `Decomposition.lean` |
| `SOA/Bell/*` | Bell nonlocality: Fine's theorem (global joint ⇔ CHSH), Tsirelson 2√2 attained, Hall's measurement-dependence bound 2+3M (tight), least setting information D(q‖3/4) (Hall–Branciard 2020, machine-checked) |
| `SOA/Solomonoff/` | Solomonoff's semimeasure itself, from monotone machines on fair-coin tapes (see below) |
| `STATEMENTS.md` | every declaration's statement, proofs omitted, for review |

## `SOA/Stream/`: the rebuilt anthropic foundations (audited)

Stream-level hypotheses with no observer type, normalised weights, and §1.4 validation, built
after the audits. Each file passed a Fable fidelity audit and re-check.

| file | main results |
|---|---|
| `Semimeasure.lean` | semimeasures on finite streams, conditionals, sub-probability kernels on the prefix tree; exception rules "`κ`, except `κ'` at the nodes `S`" (`Kernel.exceptOn`, `exceptAt`) |
| `Mixture.lean` | mixtures with Σ a ≤ 1 and their posteriors; **frozen odds, once** (`posterior_div_posterior_of_eq`: hypotheses that agree on the history keep their prior odds; every frozen-odds statement of the layer is an instance); `M U` = Σ 2^{-\|w\|} M_T + residual (`M_eq_tsum_add_residual`; the weight is of one code, so it is a lower bound) |
| `Validation.lean` | `Validates` (Armstrong's §1.4, literally); validation from dominance in total variation (`ae_eventually_validatesInVariation`); the literal identity does *not* follow from dominance plus merging (`RareEvent.not_validates_rare`, a two-hypothesis prior) |
| `Divergence.lean` | almost-sure separation of two kernels by affinity (the "true rule" is a choice of sampling measure) |
| `UniversalSemicomputable.lean`, `UniversalMixture.lean` | computable rational kernels (`IsRat`, `Kernel.IsComputableFamily`) are lower semicomputable; a jointly lower semicomputable family sits in `M U` with weights `2^{-k}·2^{-V.KP i}` (one decomposition); `share`, `componentWeight` |
| `ComponentWeight.lean`, `HypothesisWeight.lean` | the decomposition-independent weight of a hypothesis in a semimeasure (`componentWeight` = optimal domination constant for measures); in `M U` it is ≥ `2^{-k}·2^{-K(i)}`, and ≍ `2^{-K(i)}` only under effective separation; without it no bound by the hypothesis's own complexity holds (Hutter 2007; Wood, Sunehag & Hutter 2013). Armstrong's reply to Kosoy: with hand weights an exception rule keeps its prior share until its event and is validated or not by the prior weights alone (`Kernel.posterior_exceptOn_le`, `validates_of_exceptOn`, `ae_exception_posterior`); with complexity weights "`true` except `false` at `m`" costs `≍ 2^{-K(m)}` (`exists_cond_M_replicate_bounds`, Hutter's (17)) |
| `EncodedBridge.lean` | rational experiments and bridges are computable kernels, hence components of `M U`; bridges as data (`BridgeCode`); Armstrong's situation inside `M U` with encoded bridges. **A bridge-version's weight does not track the bridge's description** (`not_exists_componentWeight_le_bridge_complexity`); after survival filters the bridge term is exponentially small |
| `Covariance.lean`, `SizeBias.lean`, `Association.lean` | size-biased sampling: the shift identity `E_n[f] − E[f] = cov[f,n]/E[n]` and its genuine consequences (Cauchy–Schwarz magnitude bound, inspection inequality with equality iff no variance, stochastic order, conditioning commutes); the inspection, friendship (Feld 1991: "always greater" is "≥, = iff regular"; the per-person version by AM–GM) and Berkson paradoxes as examples; the within/between covariance split, Wellman's monotone-kernel sign rules, Harris/FKG, and a sign-reversal counterexample |
| `../Papers/Mariven/MultiplicityPumping.lean` | Mariven's "multiplicity pumping" (X thread, 2026-12-01): under the address bridge (SIA) credence in X rises **iff** you have more expected copies in X-worlds; zero under census with your copies as reference class, reversed when the multiplicity is in other observers; bounded by the multiplicity's coefficient of variation. "Directional Bayesianism" holds exactly when within-stratum covariance is dominated by the path term |
| `Death.lean` | death as mass loss. One Solomonoff normalisation (`normPred`, `normalize`) for every semimeasure; `normalize (M U)` is Müller's algorithmic prior; **Solomonoff normalisation of a mixture is the mixture conditioned on surviving the next step**, also for `M U` decomposed into simulated machines (`normPred_mixture`, `normCond_eq_tsum`: Müller's Obs. 5.4 as a theorem). In a catastrophe model: SOA has no immortality (`survNext_mass_lt_one`) and no shadow (`tendsto_survPost_zero`), with exact iff-characterisations (`survPost_eq_prior_iff`, `survExp_eq_one_iff`); per-world normalisation gives shadow and immortality, global normalisation immortality without shadow (7/16, 7/12, 1/2) |
| `Dichotomy.lean` | **Asymptotic dichotomy**: whenever M U's predictions converge along a sequence, the limit is the sequence's empirical frequency, for every universal U and every sequence (frequency forcing); limits are machine-independent, leak behaviour is machine-invariant, and one ML-random sequence defeats every universal machine. In repeated incubator experiments every observer's record is a fair-coin stream, so every universal machine converges to 1/2 |
| `Experiment.lean` | **Armstrong's situation**: single-observer existence filters followed by one multi-observer event. With one candidate observer address and census are the same bridge (`addressBridge_sel_eq_censusBridge_sel`), so the two versions agree on every history of filters (`pathProb_filterThenEvent_eq`): their odds are frozen (an instance of `posterior_div_posterior_of_eq`) and the event is predicted by the prior mixture. The hack "thirder except here" is validated or not by its prior weight alone (`validates_thirder_of_hack`, `not_validates_hack`). The repeated incubator's own address rule loses to census on every history (`leaky_le_halfer`); `thirder` is a typed-in direct model |

## `SOA/Problems/`: the rebuilt problem models (audited)

Agents through time (stages with body and memory lineages, forks, memory erasure distinct from
death), with bridges that may weigh any stage. A bridge that stops after Sunday is a halting
program, as Armstrong §2.4 allows. Each file passed a Fable fidelity audit and re-check. These
supersede the toy modules `Forgetful`, `SleepingBeautyCanon`, `DutchBooks` (deleted) and
`SOA/Duplication.lean` (kept only until `SOA/Impossibility.lean`, which imports it, is ported).

| file | main results |
|---|---|
| `Basic.lean` | the shared finite types `Coin`, `Side`, `World` |
| `Temporal.lean` | the stage model; `credAll` over all stages; `CertainFor` relative to the bridge; the old leaf-only results are the sure-to-continue case |
| `Duplication.lean` | §2.2 with a Sunday stage. A forward slot bridge (follow Sunday Beauty, halt at an empty slot) gives SIA's credences on both days, 1/2 → 1/3 → 1/2 (`exists_bridge_eq_sia`), because it is not sure she wakes (3/4). No leaf-only bridge does (`not_exists_leafOnly_bridge_eq_sia`) |
| `Forgetful.lean` | §2.3: "forgetting = death" is a testable claim, true for memory lineages and false for body lineages |
| `ElgaLewis.lean` | Elga (2000) and Lewis (2001) with P₋ → P → P₊ and coin chance θ: both arguments, their clash, and the jumps θ(1−θ)/(2−θ) vs θ(1−θ)/(1+θ) (equal only at θ = 1/2). Lewis's position is the census bridge; Elga's is reachable by the forward slot bridge (`elga_forward`). **No bridge certain on Sunday of waking satisfies Elga's (E7)** (`not_e7_of_certainFor`) |
| `Betting.lean` | Dutch books with each rule's own Sunday credence and per-person wallets: the general criterion (`exists_book_iff`), Hitchcock's and Briggs's canonical verdicts, and the forward slot agent as the thirder (causal-safe, evidential-booked in one wallet) |
| `BeautySailor.lean` | Beauty and the Sailor's Child as physically different worlds. They have the **same stream weights** (`rho_sailor_eq_rho_collapse`), so the collapse persists; separating them needs different validation streams and bridge costs in the model (not yet done) |
| `WorldReadingBridge.lean` | Beauty vs the Sailor's Child with world-reading bridges priced by `K(position \| world)`: **no separation in this model**. Optimal machines exist that give subject A exactly 1/3 or exactly 1/2 in every scenario of either problem (shortest-program weights; the factor between them sits inside the constant relating min- and sum-weights). Open: sum-over-programs weights, observers with no fixed address, condition 4 with explicit K(f) |
| `ContentTestMixture.lean` | complexity-priced mixtures of r.e. content tests (weights `2^{-KU}`): credence is exactly `1/(3−s)` with `s` the pair share; a cheap class for the pair bounds `s` below by a test transformation (`gate`, `KU_map_le`), so nobody is exactly a thirder; in a crowd some member has small `s` (pigeonhole). **Does not separate Beauty from the Sailor's Child**: the apparent separation came from omitting the O(1) stream-blind subject census (`unmarkedCrowd_sCred_eq_earlyBeauty`). The world-reading re-model is `WorldReadingBridge.lean` |
| `../Papers/DeSe/{Rules,Tagging,Instances}`, `DraperPust`, `Arntzenius` | the de se updating literature on Sleeping Beauty (audited): rules over centred information sets (`elga`, `ht`/compartmentalized, `ssa`) classified by conditioning on centred evidence (CC), relevance-limiting (RL) and a synchronous-case principle stated as Bayes on worlds (`SyncPrinciple`; `ht_sync`, `elga_sync` are lemmas); `Instances.lean` holds the five papers (Halpern, Dorr, Titelbaum, Meacham, Bostrom's hybrid) as sections in their own namespaces; Halpern's Lemma 3.1 and reflection, Meacham's incompatibility, Titelbaum's Technicolor theorem in general form, Bostrom's hybrid model, Dorr's variant, Draper–Pust's book, Arntzenius. Slips found: Halpern R₂ (arXiv), Bostrom note 13 (immaterial), Draper–Pust note 5 (a gap under their own evidential premise) |
| `../Papers/Olum`, `Grace`, `Sandberg`, `Muller/Exotic` | large-scale anthropics (audited). `Olum/Population.lean` is the single home of SIA/SSA on populations: address/census bridges, every bridge's world posterior as a size-biased law (`Experiment.tilt_eq_sizeBiased`, `worldPosterior_address`/`_census`), Doomsday and its cancellation (Olum, Bartha–Hitchcock), dilution, and the galaxy models of Sandberg–Drexler–Ord (SIA bounds P(alone \| I exist) by 1/E[N]); Grace's Great Filter (SIA shifts filters later under her independence assumptions; a dependent prior reverses it, `counter_siaProb_lt`); Sandberg–Drexler–Ord's empty-galaxy bounds and the scale-family limit (`Sandberg/Drake.lean`), with a misprinted Poisson likelihood in §4.0.2; Müller §6 as a two-family stream mixture (bare simulation vs host plus locator; Boltzmann brains) |
| `../Papers/Autodidactic/*` | audit of *The Autodidactic Universe* (Alexander, Cunningham, Lanier, Smolin et al., arXiv:2104.03902): the Principle of Precedence is a Pólya urn and converges a.s. to a **random** law, exactly `Beta(a true, a false)` for two outcomes; for finitely many outcomes every frequency converges a.s. with `Beta` marginals and Dirichlet joint moments (the literal rule locks in on its first outcome); Eq. 17 is a total derivative with a conserved operator, and from every point of an open set a trajectory exists (Picard–Lindelöf on the leaf) and converges to a non-orthogonal limit; the cubic loop (Eqs. 79–80) leaves the antisymmetric generators; Eq. 109 variety is maximal iff all first neighbourhoods are pairwise non-isomorphic, which forces asymmetry |
| `../Selection/*` | Smolin's cosmological natural selection as a mean branching process: the parent law (not the stationary law) is size-biased by black-hole number; without a gate on reproduction, spammer-descended universes eventually make up at least 1 − N*/λ of observer-bearing universes. Resource-bounded priors: exact crossovers between "simple physics + locator" and "cheap toy generator" under M, Kt and the speed prior (which counts length twice), as posterior statements; which side reality is on is not settled |
| `../LinearAlgebra/PerronFrobenius*` | **Perron–Frobenius** for primitive nonnegative matrices: Perron root and positive eigenvectors (Collatz–Wielandt), geometric convergence A^m/r^m → v wᵀ, strict dominance, geometric and algebraic simplicity, the irreducible case, the ergodic theorem for primitive stochastic matrices. Applied in `Selection/CosmologicalSelectionLimit.lean`: type laws converge to the PF eigenvector, and as mutation vanishes the stationary law concentrates on global fitness maxima |
| `../Papers/Armstrong/Impossibility.lean`, `Stiemke.lean` | **When anthropic probability exists**: Armstrong's desiderata (Simple Bayes, regularity, total probability) are satisfiable by a nonnegative theory iff a balanced positive weighting exists, iff there is no signed "duplication imbalance" certificate (Stiemke duality); the faithful measure-on-lives version likewise; the two coincide without nested lives |
| `StreamMixture.lean` | link to `SOA/Stream/`: these models are stream mixtures (`ofReal_rho_eq_mixture`), and **`cred` is `Stream.posterior`** (`ofReal_cred_eq_sum_posterior`; scope: leaf weights, nonnegative bridges) |

## `SOA/Solomonoff/`: algorithmic probability, and links to the bridge framework

Solomonoff's semimeasure, built from scratch: monotone machines on fair-coin tapes, with
`M U h` = the probability that `U`'s output begins with `h`. Everything below builds, and every
headline theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

| file | main results |
|---|---|
| `Basic.lean` | definitions: `MonoMachine`, `tapeMeasure`, `M`, `cond`, `Simulates`, `Universal` |
| `Universal.lean` | `exists_universal : ∃ U : MonoMachine α, Universal U`, built explicitly from `Nat.Partrec.Code.evaln`; its run function is `Primrec` |
| `Measure.lean` | `M` is a semimeasure (`M_nil`, `M_le_one`, `sum_M_append_singleton_le`); cylinder and block-independence lemmas; dominance `Simulates.dominates`, `Universal.mutual_dominance` (the invariance theorem); `M_eq_tsum_of_programMachine`: Stuart's `P_L(h) = Σ_{q→h} 2^{-|q|}` over a prefix-free program set *is* `M`, for `h ≠ []` |
| `Combinators.lean` | `Simulates.trans`; the `switch k U D` machine (U behind `k` zero bits, D otherwise) is universal whenever U is; `not_universal_of_run_eq_nil`: a silent machine is not universal, so `Universal` is not trivial |
| `LDependence.lean` | how much universality constrains a one-shot conditional prediction, as a matched pair. **Invariance** (`cond_invariance`): universal `U`, `V` with mutual simulation constants `c`, `c'` have `2^{-(c+c')} ≤ cond U h h' / cond V h h' ≤ 2^{c+c'}`. **Sharpness** (`cond_switch_error`): `switch k U D` has simulation constant `k` and matches any target `D` within `2·2^{-k}/M_D(h)`; so no machine-independent factor exists (`Universal.exists_cond_lt`). The same in Stuart's prefix-free program class (`isProgramMachine_switch`, `M_switch_eq_tsum`, `switch_programUniversal`) |
| `PrefixUniversal.lean` | no program-then-stream machine is `Universal` (it cannot copy its input); `prefixUniversalMachine` simulates and dominates every program machine, and its `M` is Stuart's `P_L` over a prefix-free language |
| `Complexity.lean` | Kolmogorov complexity `Km`/`KU` (shortest cylinder program): invariance, `K(f x) ≤ K(x) + c_f`, Kraft, `2^{-K} ≤ M`; `KU ≤ KP_V + c` for every prefix machine (the converse needs Kraft–Chaitin, not done) |
| `BridgeMixture.lean` | the definitions `Bridge`, `Bridge.joint`, `Bridge.post` (world measure × bridge × life kernel) that `Decomposition.lean` realises as a machine |
| `Decomposition.lean` | world/bridge/life composite machines whose `M` has the `Bridge.joint` shape (true largely by construction; the content is tape-segment independence), and one-sided dominance by universal machines. Restricted: atomic worlds, finite observers, life depending on the observer only, stream-blind bridges, `joint` but not `postDep`. In the incubator instance the observer type carries the coin, so exclusivity-based cancellations do not apply to it |
| `DiscreteSemimeasure.lean`, `ConditionalComplexity.lean`, `SymmetryOfInformation.lean` | `2^{-K}` is a universal lower semicomputable discrete semimeasure; conditional prefix complexity with an optimal conditional machine; **symmetry of information** `K(x,y) = K(x) + K(y \| x, K(x)) + O(1)` in both directions (`symmetry_of_information`; the hard direction from the conditional coding theorem) |
| `KmStandard.lean` | textbook monotone machines as r.e. input/output relations; `Km` agrees with textbook monotone complexity up to O(1) (compactness via Cantor space) |
| `Pinsker.lean` | binary Pinsker (against a subprobability), the log-sum inequality, and Pinsker on a finite type |
| `Prefix/*` | closure of lower semicomputability; conditional coding theorem (Gács 1.6.13); K(x) ≤ \|x\| + K(\|x\|) + O(1), attained; incompressibility; subadditivity; K(y \| x*) = K(y \| x, K(x)) + O(1) for every shortest program; mutual information and its symmetry |
| `Randomness/*` | **algorithmic randomness**: Martin-Löf tests and a universal test; **Levin–Schnorr** (ML-random ⇔ K(ω₁..ₙ) ≥ n − O(1) ⇔ Km ≥ n − O(1) ⇔ M ≤ 2^c·μ, for computable measures); the monotone dichotomy (non-random ⇒ n − Km(ω₁..ₙ) → ∞); **Chaitin's Ω** is ML-random and left-c.e.; qualitative incompleteness; M's predictions need not converge off-sequence on some ML-random sequence (Hutter–Muchnik, Lattimore–Hutter Thm 3) |
| `Search/Levin.lean` | Levin universal search: phase = Kt (`kt_le_iff`), cost < 4·2^ℓ·t (`levin`); a concrete search over `Nat.Partrec.Code` that is a partial recursive function (`levinSearch_partrec`). `SOA/Selection/SpeedPrior.lean` uses it for Schmidhuber's `S(x) ≤ 2·2^{-Kt(x)}` |
| `Randomness/OnSequence.lean` | **Hutter–Muchnik Thm 6, strengthened**: for every universal U there is a universal machine U′ (M U′ ≥ M U/8) and an ML-random sequence along which U′'s prediction of the bit that occurs does not tend to 1/2 (≥ 7/11 infinitely often), while U′ converges almost everywhere |
| `Randomness/OmegaSemimeasure.lean`, `Randomness/QuantIncompleteness.lean` | Ω is ML-random for **every** maximal semimeasure (SUV Thm 100); quantitative Chaitin incompleteness: a sound theory t determines at most K(t) + c bits of any ML-random sequence, in particular of Ω |
| `Prefix/DescriptionCount.lean` | Gács Thm 1.7.1: the number of length-n programs for x is 2^{n−K(x,n)} up to constants (lower bound for n ≥ K(x,n)+c), and minimality is necessary in the shortest-program theorem |
| `Semicomputable.lean` | `lowerSemicomputable_M`: `M U` is approximable from below by a computable monotone sequence; `LowerSemicomputable` ⇔ the standard nonzero-denominator definition (`lowerSemicomputable_iff_standard`); suprema of computable families of rationals (`LowerSemicomputable.of_iSup`) |
| `Convergence.lean` | Solomonoff's convergence theorem over a finite alphabet: block KL chain rule; **k-step rate** Σₙ E[blockDist²] ≤ 2·k·log(1/c) (`sum_expectedSqBlockDist_le`), sharp in KL, with no k-free bound possible; the binary one-step theorem `Σ_t E[(error)²] ≤ ln(1/c)/2` as its case k = 1 with binary Pinsker (`sum_expectedSqError_le`); instantiated on the universal machine |
| `Levin.lean` | **Levin's theorem for any `Primcodable` alphabet** (countable included): a semimeasure is `M T` for some monotone machine `T` iff it is lower semicomputable (`exists_monoMachine_M_eq_iff_tsum_le`; binary form `exists_monoMachine_M_eq_iff`), with an explicit machine construction |
| `Merging/*` | **Blackwell–Dubins merging of opinions** for binary sequences under `P ≪ Q` alone (`ae_tendsto_condVariation`); k-step merging uniform in k for semimeasures dominating `c·μ` (`ae_mergesAlong`; the rate is in `Convergence.lean`) |
| `Muller.lean` (+ `Muller/`) | Müller's *Law without law*: persistence of regularities (Thm 4.2, e.g. `M(1 | 1ⁿ) → 1` with summable failures); encoding invariance (Thm 3.3) for any computable prefix-preserving bijection; Lemma 4.3, Thm 4.4 (under Müller's prior `P` as a measure on sequences, `algPriorMeasure`) and Thm 5.2 (emergence of objective reality), each stated once for every semimeasure dominating `M U`, for continuations of every length, and for every lower semicomputable measure (`Muller/Emergence.lean`) |
| `KraftChaitin.lean` | the Kraft–Chaitin theorem: an online, computable prefix-code allocator serving every request stream with Σ 2^{-ℓ} ≤ 1 (`exists_code`, `eq_of_code_prefix`, `computable_code`), and prefix machines built from request streams |
| `Coding.lean` | the coding theorem for letters: an optimal prefix machine exists, `KU` and prefix complexity agree up to O(1) (`Universal.KP_le_KU_and_KU_le_KP`), and `2^{-K(x)}` and `M U [x]` agree up to a constant factor (`Universal.twoPowNeg_KP_le_M_and_M_le`) |


## The model

`P_L(h) = Σ_{q→h} 2^{-|q|}`. A program that outputs an observer's stream does three things:

1. **world part**: generates a world (physics plus the coin and Stuart's auxiliary fair variable);
2. **bridge part**: chooses *whose* sensory stream goes to the output tape;
3. **life part**: that observer's history, given the world and who they are.

`Bridge.sel w o` is the total program weight that outputs observer `o`'s stream in world `w`.
The life kernel `K o h` is left arbitrary. Every theorem quantifies over all kernels, so
Stuart's Figures 1, 2 and 3 are covered as special cases: room label after validation,
divergent Amsterdam and Boston childhoods, room label before validation. His "shedding of
counterfactual probability" along a history lives entirely in `K`.

The one modelling assumption is one both problems already make: given who you are, the coin
affects only whether the *other* observer exists. If it affected your life in some other way,
that would be ordinary evidence about the coin, and nothing anthropic.

## Results

The one-shot four-world toy these results were first stated in is deleted; each is cited here on
the audited layers.

**1. On single-observer existence filters the history cannot pick the bridge**
(`Stream.Experiment.addressBridge_rule_eq_censusBridge_rule`, `pathProb_filterThenEvent_eq`;
the frozen odds are `Stream.posterior_div_posterior_of_eq`, and the event's prediction is
`Kernel.cond_mixture_exceptOn_singleton`). Address and census are the same rule there, so their
posterior odds stay at the prior until the first multi-observer event, which the prior mixture
predicts.

**2. Stuart's two answers are two different bridges.** §1.6.1 (Beauty, halfer) is the census
bridge, §1.7.1 (Sailor's Child, thirder) the address bridge: `Experiment.incubator_census_rule`
(`halfer`), `incubator_address_normalizedRule` (`thirder`); for any population model,
`Olum.PopulationModel.posterior_census` (SSA) and `posterior_address` (SIA).

**3. `L`-dependence reaches incubator Sleeping Beauty.** On a real computable machine with slot
and census code of weights `a`, `c`, `P(H | A) = (a + 2c)/(3a + 4c)`
(`Papers/Incubator/Machine.cond_labelA_heads`); every mixture of the two rules predicts heads
in `[1/3, 1/2]` (`Experiment.inv_three_le_cond_mixture`, `cond_mixture_le_inv_two`).

**4. Dilution: big reference classes make SSA into SIA**
(`Olum.PopulationModel.tendsto_ssa_withBystanders`): with `a k + d w` bystanders, `a k → ∞`
and bounded offsets, SSA tends to SIA; the offsets must stay bounded (`tendsto_ssa_headsOnly`:
limit `0`; `ssa_proportional`: `2/3` against SIA's `1/2`).

**5. Content tests over all r.e. predicates do not separate Beauty from the Sailor's Child**
(`Problems/ContentTestMixture`): credence `1/(3−s)`, strictly between `1/3` and `1/2` for every
universal machine.

**What the post gets right.** Consistency: `P_L` is a semimeasure, so conditioning is a
martingale.

**What this does not settle.** Which bridge is shortest in a "reasonable" `L` is still open.
The results say *what* the answer depends on (bridge description length, and the size of the
bridge's reference class relative to the experiment).

## Further directions (in progress)

- **Anthropic shadow and quantum immortality** (`SOA/Stream/Death.lean`, done). SOA's
  unnormalised conditioning updates on survival (no shadow) and loses mass (no immortality when
  every world is risky; with a risk-free world the forecast tends to its survival probability,
  `tendsto_survExp`). Solomonoff normalisation equals SOA conditioned on surviving the next step,
  for any mixture and for `M U` itself (`normPred_mixture`, `normCond_eq_tsum`), so it gives
  immortality without the shadow. Per-world normalisation depends on how the mixture is cut into
  worlds; it is stated for the catastrophe model's worlds. Death is modelled only as finite output.
- **Anthropic decision theory** (`SOA/Papers/Armstrong/ADT.lean`, done): address egoist ≡ total
  utilitarian, census egoist ≡ average utilitarian (Armstrong's §4.4.4–4.4.5 classification), on
  `Stream.Experiment` bridges and tied to `Betting`'s wallets. On the thread's betting question:
  "win 1 on heads, lose 3/4 on tails" is accepted by census Beauties (+1/8 each) while losing
  money in total (−1/4; `census_accepts_total_rejects`).

## Related work

- **Markus P. Müller, *Law without law*** (*Quantum* 4, 301, 2020; arXiv:1712.01826). Takes a
  universal prior over observer states as fundamental, which is the same move SOA makes. Müller
  derives physics-like regularities from it; here the object of study is the bridge from
  world-generating programs to a single observer's stream.
- **Nate Soares, *Formalizing Two Problems of Realistic World-Models*** (MIRI TR 2015-3) poses
  *naturalized induction* as open: what it means for a Turing machine to embed an agent, and how
  the agent's observations are scored against environments that contain it. `Bridge`, and the
  composite machines of `Decomposition.lean`, are one concrete formal answer for prediction.
  Related: **Orseau & Ring, *Space-Time Embedded Intelligence*** (AGI 2012), and **Demski &
  Garrabrant, *Embedded Agency*** (arXiv:1902.09469).
- **Sandved-Smith, Fields, Doctor, Laukkonen & Hohwy, *There is no self-evidence*** (PsyArXiv
  m78z2, 2026). Argues, from active inference and quantum reference frames, that an agent cannot
  gather evidence for the boundary separating it from its environment. The bridge here plays the
  role of that partition (which observer's stream is "mine"). An earlier version of this README
  claimed part of their thesis as a theorem; the audit showed that result only holds in a one-shot
  toy where history is uninformative by construction. History discriminates bridges only through
  past multi-observer events; for single-observer histories address and census coincide
  (`lanes/audit-fable/C4_Stream.lean`). So the comparison holds for an observer with no such events,
  and fails for one who has witnessed duplications.
- Brian Tomasik, *Anthropics without Reference Classes*; Leike & Hutter, *Bad Universal Priors
  and Notions of Optimality* (COLT 2015); Radford Neal, arXiv:math/0608592 (the Sailor's Child).

## Corrections to the Gemini draft this started from

Its core intuition is right: one Solomonoff mixture, and the answer is set by how a program
picks the observer. Much of the rest had to go:

- **Its Lean was a mirror.** `globalLeftHeads N := N + 2` and the `mix*` definitions typed in
  the answers, then "proved" them. `soa_chain_rule` was the commutativity tautology
  `(w2*w1)*w0 = (w1*w0)*w2`. `omega` was used on nonlinear goals, where it cannot work. Here
  the answers are *derived* from bridges and kernels, with theorems quantified over all
  kernels and all bridges.
- **"§1.8 is mathematically broken": too strong.** For any symmetric stream-blind bridge the
  formalism gives Stuart's §1.8 answer; under complexity-priced content tests it need not.
- **"SOA is MDL-SSA": wrong**, by Gemini's own Theorem 1: slot bridges are SIA, not SSA.
  (Whether the universal `M` is a mixture of SSA and SIA bridges is not proved.)
- **The "Famous Sailor" counterexample is weak.** "The child in Amsterdam" is a cheap slot
  bridge too (cities are easy to name), so a famous father does not make census win. The
  correct form is the reference-class-size condition in result 5.
- **"Existential conditioning = FNC": not Neal's FNC**, which randomises fine detail and is
  `1/3` from the start. Dropped.
- **Citations.** On re-checking, Tomasik's *Anthropics without Reference Classes* is real
  (reducing-suffering.org) and does discuss Solomonoff priors over observer streams. The Hutter
  simulation claim and "Nick Hay" are not used.
- **One correction to my own first draft:** I first claimed a history before the label gives
  no evidence between the slot and census bridges. Lean said otherwise. The ratio is `3/4`
  before and after the label, which strengthens result 3.
