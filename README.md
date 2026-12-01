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
  notion (`lowerSemicomputable_iff_standard`). Levin's theorem now holds for any alphabet (`LevinAlphabet.lean`).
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
  These modules are being re-modelled; until then, read their results as statements
  about the toy, not about SOA.

Lean 4.36.0, Mathlib `v4.36.0`. `lake build` is green. Every headline theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

| file | scope |
|---|---|
| `SOA.lean` | umbrella: imports every module, defines nothing |
| `SOA/FourWorld.lean` | Stuart's two four-world problems (incubator Sleeping Beauty, Sailor's Child), over ℚ |
| `SOA/General.lean` | any measurable world space, any finite set of candidate observers, `ℝ≥0∞` weights |
| `SOA/ContentAddressed.lean` | bridges that pick observers by the content of their stream: census over a test is SSA over the observers passing it, halting is SIA, first match is existential; tests priced by Kolmogorov complexity; told vs untold Sailor's Child under explicit weight hypotheses. Reading "shares my history so far" as Stuart's rule is *not* right (it gives 1/3 after the label) |
| `SOA/InfoCriterion.lean` | Stuart's 2026-11-30 §1.7.1 information-theoretic criterion, formalised with Mathlib `IndepFun`; it does not determine the answer |
| `SOA/Multiverse.lean` | §3.1's footnote, *by construction*: the bridge is defined so the address costs exactly the prior, and then single universe = multiverse = copied worlds is an unfolding. The "free" bridge is the paying one rescaled by Ω and exceeds the Kraft bound. §3.1.3's actual argument (the Omega toss, L-dependence of extensions) is not formalised. SSA formulas match §3.1.2 |
| `SOA/Sculpture.lean` | Stuart's "sterile girlfriend" principle (replacing the other observer by a non-observer changes nothing) distinguishes slot code from census code. Under any single rule it cannot produce the Beauty/Sailor split, so the split comes from choosing a different rule per problem. (Its unscoped version also forces 1/3 for Beauty after the label, but Stuart's principle is scoped to the absence of anthropic uncertainty, so that is not a contradiction.) |
| `SOA/Papers/Bostrom/Canon.lean` | Bostrom's canon (audited port) on a birth-rank experiment: Doomsday (`doomsday_bostrom = 1000/19`), Presumptuous Philosopher (a fixed-length Kraft code gives the full `10⁻¹²`, `presumptuous_flatCode`), Lazy Adam (future) and Eve's Card Trick (past), UN++. "No Doomsday" is conditional on census bridges carrying no weight in `P_L` (`one_lt_mixFactor_iff`) |
| `SOA/Papers/Neal/FNC.lean` | Neal's full non-indexical conditioning (audited port, self-contained): Beauty `(3−ε)⁻¹`, Sailor 1/3, convergence to SSA+SIA, and the reflection failure between genuine FNC credences (an O(ε) effect, `inv_three_sub_sub_le`). The toy `SOA/FNC.lean` remains only until `Infinite` is ported |
| `SOA/Papers/Armstrong/Impossibility.lean` | **Armstrong's anthropic impossibility theorem** (audited port): on Duplicate Sleeping Beauty no theory satisfies Simple Bayes, regularity and the law of total probability (`DSB.no_desiderata`), and each pair is satisfiable. Coherence is a structure field. Two genuine slips in the source (`inert_not_three_quarters`, `chosen_sia_billion`); post II's tl;dr is sharpened, not refuted. The forward slot bridge keeps Simple Bayes and regularity and drops total probability; it is Armstrong's inert-duplicate census theory, which he calls "redefining the problem" (`haltTheory_forward_eq_inert_census`) |
| `SOA/Papers/Briggs/DutchBooksGeneral.lean` | Dutch books at thirder odds for any finite world space: one agent's wallet, Sunday credence `cr` the agent's own. Briggs's immunity is the ⇒ direction of `exists_dutchBook_iff`; the converse (every accepted bet with negative thirder value completes to a book) is added here. With the slot theory's own Sunday credence 1/3, the agent is bookable (`bookable_of_sunday_third`) |
| `SOA/Simulation.lean` | Bostrom 2003: the trilemma (`trilemma`) and (#) under census and SIA (both satisfy it once conditioned on f_sim; they disagree unconditionally). The indifference principle needs weights proportional across simulated/unsimulated (`simPost_eq_of_proportional`). A fixed extra cost for locating simulated observers does *not* block Bostrom's conclusion (`credence_dlBridge_ninetyNine`); the sign of that cost is an assumption. Not a formalisation of Müller §6.2 (needs re-modelling) |
| `SOA/UDASSA.lean` | UDASSA (Finney, Wei Dai) as bridges over observer-moments. With clock-located, memory-carrying moments it gives the same posterior over worlds as SOA (`udassa_clock_eq`). Its other "differences" from SOA are census-vs-address choices (e.g. `forgetful_udassa_census` gives 1/2), not theory differences. The Finney machine side is the prefix kernel, which differs in the clock case (`longevity_prefixKernel`) |
| `SOA/Infinite.lean`, `SOA/Papers/Armstrong/DSIA.lean` | Infinite worlds: FNC with infinite populations (Neal §7.2), SIA's loss of every bounded hypothesis, window dependence for galaxy-splitting exhaustions only, Armstrong's D-SIA (`2/(3+ε²)`; `E_q[D] = 1` but delaying the anchor gives `E_q[1/D] = 9/8`, possibly a slip in post III). "SOA is population-indifferent" holds only for complete per-world codes, i.e. census by construction; one shared Kraft code prefers the infinite world 2/3 (`sharedAddr_post`) |
| `SOA/Papers/Incubator/Machine.lean` | an explicit computable incubator machine (world bits, slot/census bridge with dyadic weights `a`, `c`, index bit, reveal). `cond (incubator j m k) [wake, labelA] [heads] = (a+2c)/(3a+4c)` exactly, and `cond_eq_labelPost` matches the toy model's `labelPost`. Pre-label: `preLabel_heads`, `cond_early_heads` give the same value. `universal_thirder_and_halfer` is the generic L-dependence result applied to this machine: it holds for any target machine and carries no Sleeping Beauty content (the incubator outputs at most three symbols, so the hypothesis fails on any history long enough to validate anything). Also `M_incubator_eq_joint`: the machine is a world/bridge/life composite of `Decomposition.lean` |
| `SOA/Solomonoff/` | Solomonoff's semimeasure itself, from monotone machines on fair-coin tapes (see below) |
| `STATEMENTS.md` | every declaration's statement, proofs omitted, for review |

## `SOA/Stream/`: the rebuilt anthropic foundations (audited)

Stream-level hypotheses with no observer type, normalised weights, and §1.4 validation, built
after the audits. Each file passed a Fable fidelity audit and re-check.

| file | main results |
|---|---|
| `Semimeasure.lean` | semimeasures on finite streams, conditionals, sub-probability kernels on the prefix tree |
| `Mixture.lean` | mixtures with Σ a ≤ 1 and their posteriors; `M U` = Σ 2^{-\|w\|} M_T + residual (`M_eq_tsum_add_residual`; the weight is of one code, so it is a lower bound) |
| `Validation.lean` | `Validates` (Armstrong's §1.4, literally); validation from dominance in total variation (`ae_eventually_validatesInVariation`); the literal identity does *not* follow from dominance plus merging (`RareEvent.not_validates_rare`, a two-hypothesis prior) |
| `Divergence.lean` | almost-sure separation of two kernels by affinity (the "true rule" is a choice of sampling measure) |
| `Exception.lean` | an exception rule's odds against the global rule stay at the prior until its event; its share is bounded by its prior share |
| `ComponentWeight.lean`, `HypothesisWeight.lean` | the decomposition-independent weight of a hypothesis in a semimeasure (`componentWeight` = optimal domination constant for measures); in `M U` it is ≥ `2^{-k}·2^{-K(i)}`, and ≍ `2^{-K(i)}` only under effective separation; without it no bound by the hypothesis's own complexity holds (Hutter 2007; Wood, Sunehag & Hutter 2013) |
| `EncodedBridge.lean` | bridges as data (`BridgeCode`); Armstrong's situation inside `M U` with encoded bridges. **A bridge-version's weight does not track the bridge's description** (`not_exists_componentWeight_le_bridge_complexity`); after survival filters the bridge term is exponentially small |
| `Covariance.lean`, `SizeBias.lean`, `SizeBiasParadoxes.lean`, `Association.lean` | size-biased sampling: the shift identity `E_n[f] − E[f] = cov[f,n]/E[n]` and its Cauchy–Schwarz bound; the inspection, friendship (Feld 1991, incl. the per-person version) and Berkson paradoxes as instances; the within/between covariance split, Wellman's monotone-kernel sign rules, Harris/FKG, and a sign-reversal counterexample |
| `../Papers/Mariven/MultiplicityPumping.lean` | Mariven's "multiplicity pumping" (X thread, 2026-12-01): under the address bridge (SIA) credence in X rises **iff** you have more expected copies in X-worlds; zero under census with your copies as reference class, reversed when the multiplicity is in other observers; bounded by the multiplicity's coefficient of variation. "Directional Bayesianism" holds exactly when within-stratum covariance is dominated by the path term |
| `Experiment.lean` | **Armstrong's situation**: single-observer existence filters followed by one multi-observer event. Address and census are the same rule on the filters (`addressBridge_rule_eq_censusBridge_rule`), so their posterior odds stay at the prior (`posterior_address_div_census`) and the event is predicted by the prior mixture (`cond_mixture_filterThenEvent`). The repeated incubator's own address rule loses to census on every history (`leaky_le_halfer`); `thirder` is a typed-in direct model |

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
| `ContentTestMixture.lean` | complexity-priced mixtures of r.e. content tests (weights `2^{-KU}`): credence is exactly `1/(3−s)` with `s` the pair share; Beauty strictly between 1/3 and 1/2 for every universal machine (margins are machine constants), also before the label. **Does not separate Beauty from the Sailor's Child**: the apparent separation came from omitting the O(1) stream-blind subject census (`unmarkedCrowd_sCred_eq_earlyBeauty`), and with roles swapped it reverses (`beautyCrowd_cred_lt_markedSailor_cred`). A faithful re-model (world-reading bridges priced given the world; §1.8 condition 4 from a cheap map) is in progress |
| `../Papers/DeSe`, `Halpern`, `Meacham`, `Titelbaum`, `Bostrom/Hybrid`, `Dorr`, `DraperPust`, `Arntzenius` | the de se updating literature on Sleeping Beauty (audited): rules over centred information sets (`elga`, `ht`/compartmentalized, `ssa`) classified by conditioning on centred evidence (CC), relevance-limiting (RL) and a synchronous-case principle; Halpern's Lemma 3.1 and reflection, Meacham's incompatibility, Titelbaum's Technicolor theorem in general form, Bostrom's hybrid model, Dorr's variant, Draper–Pust's book, Arntzenius. Slips found: Halpern R₂ (arXiv), Bostrom note 13 (immaterial), Draper–Pust note 5 (a gap under their own evidential premise) |
| `../Papers/Olum`, `Grace`, `Sandberg`, `Muller/Exotic` | large-scale anthropics (audited): SIA/SSA as address/census bridges with Doomsday and its cancellation (Olum, Bartha–Hitchcock); Grace's Great Filter (SIA shifts filters later under her independence assumptions; a dependent prior reverses it, `counter_siaProb_lt`); Sandberg–Drexler–Ord's empty-galaxy bounds and the scale-family limit, with a misprinted Poisson likelihood in §4.0.2; SIA bounds P(alone \| I exist) by 1/E[N]; Müller §6 as a two-family stream mixture (bare simulation vs host plus locator; Boltzmann brains) |
| `../Papers/Autodidactic/*` | audit of *The Autodidactic Universe* (Alexander, Cunningham, Lanier, Smolin et al., arXiv:2104.03902): the Principle of Precedence is a Pólya urn and converges a.s. to a **random** law (exact variance; the literal rule locks in on its first outcome); Eq. 109 variety is maximal iff all first neighbourhoods are pairwise non-isomorphic; Eq. 17 is a total derivative with a conserved operator, and solutions from an open set of starting points converge to non-orthogonal limits (existence from the whole set not formalised); the cubic loop (Eqs. 79–80) leaves the antisymmetric generators |
| `../Selection/*` | Smolin's cosmological natural selection as a mean branching process: the parent law (not the stationary law) is size-biased by black-hole number; without a gate on reproduction, spammer-descended universes eventually make up at least 1 − N*/λ of observer-bearing universes. Resource-bounded priors: exact crossovers between "simple physics + locator" and "cheap toy generator" under M, Kt and the speed prior (which counts length twice), as posterior statements; which side reality is on is not settled |
| `StreamMixture.lean` | link to `SOA/Stream/`: these models are stream mixtures (`ofReal_rho_eq_mixture`, scope: leaf weights, no posterior link) |

## `SOA/Solomonoff/`: algorithmic probability, and links to the bridge framework

Solomonoff's semimeasure, built from scratch: monotone machines on fair-coin tapes, with
`M U h` = the probability that `U`'s output begins with `h`. Everything below builds, and every
headline theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

| file | main results |
|---|---|
| `Basic.lean` | definitions: `MonoMachine`, `tapeMeasure`, `M`, `cond`, `Simulates`, `Universal` |
| `Universal.lean` | `exists_universal : ∃ U : MonoMachine α, Universal U`, built explicitly from `Nat.Partrec.Code.evaln`; its run function is `Primrec` |
| `Audit.lean` | `silent_not_universal`: the `Universal` predicate is not trivial |
| `Measure.lean` | `M` is a semimeasure (`M_nil`, `M_le_one`, `sum_M_append_singleton_le`); cylinder and block-independence lemmas; dominance `Simulates.dominates`, `Universal.mutual_dominance` (the invariance theorem); `M_eq_tsum_of_programMachine`: Stuart's `P_L(h) = Σ_{q→h} 2^{-|q|}` over a prefix-free program set *is* `M`, for `h ≠ []` |
| `Combinators.lean` | `Simulates.trans`; the `switch k U D` machine (U behind `k` zero bits, D otherwise) is universal whenever U is |
| `LDependence.lean` | `universal_cond_unconstrained`: for any universal `U` and any machine `D`, universal machines' conditional `cond _ h h'` converge to `D`'s. `cond_switch_error` gives the rate `2·2^{-k}/M_D(h)`. Universality constrains no finite conditional prediction. |
| `PrefixUniversal.lean` | no program-then-stream machine is `Universal` (it cannot copy its input); `prefixUniversalMachine` simulates and dominates every program machine, and its `M` is Stuart's `P_L` over a prefix-free language |
| `Complexity.lean` | Kolmogorov complexity `Km`/`KU` (shortest cylinder program): invariance, `K(f x) ≤ K(x) + c_f`, Kraft, `2^{-K} ≤ M`; `KU ≤ KP_V + c` for every prefix machine (the converse needs Kraft–Chaitin, not done) |
| `BridgeMixture.lean` | the definitions `General.Bridge`, `General.joint`, `General.post` (world measure × bridge × life kernel) that `Decomposition.lean` realises as a machine |
| `Decomposition.lean` | world/bridge/life composite machines whose `M` has General's `joint` shape (true largely by construction; the content is tape-segment independence), and one-sided dominance by universal machines. Restricted: atomic worlds, finite observers, life depending on the observer only, stream-blind bridges, `joint` but not `postDep`. In the incubator instance the observer type carries the coin, so General's `Exclusive`-based theorems do not apply to it |
| `ProgramLDependence.lean` | the L-dependence result inside Stuart's prefix-free program class: switch languages stay program-universal and their one-shot predictions converge to any target (generic: it is a fact about universality, not about anthropics) |
| `DiscreteSemimeasure.lean`, `ConditionalComplexity.lean`, `SymmetryOfInformation.lean` | `2^{-K}` is a universal lower semicomputable discrete semimeasure; conditional prefix complexity with an optimal conditional machine; **symmetry of information** `K(x,y) = K(x) + K(y \| x, K(x)) + O(1)` in both directions (`symmetry_of_information`) |
| `KmStandard.lean`, `SemicomputableStandard.lean` | textbook monotone machines as r.e. input/output relations; `Km` agrees with textbook monotone complexity up to O(1) (compactness via Cantor space); `LowerSemicomputable` ⇔ the standard nonzero-denominator definition |
| `LevinAlphabet.lean` | **Levin's theorem for any `Primcodable` alphabet** (countable included): a semimeasure is `M T` iff lower semicomputable (`exists_monoMachine_M_eq_iff_tsum_le`) |
| `Pinsker.lean`, `BlockConvergence.lean` | finite-alphabet Pinsker inequality; block KL chain rule; **k-step convergence rate** Σₙ E[blockDist²] ≤ 2·k·log(1/c), sharp in KL, with no k-free bound possible |
| `Prefix/*` | conditional coding theorem (Gács 1.6.13); K(x) ≤ \|x\| + K(\|x\|) + O(1), attained; incompressibility; subadditivity; K(y \| x*) = K(y \| x, K(x)) + O(1) for every shortest program; mutual information and its symmetry |
| `Randomness/*` | **algorithmic randomness**: Martin-Löf tests and a universal test; **Levin–Schnorr** (ML-random ⇔ K(ω₁..ₙ) ≥ n − O(1) ⇔ Km ≥ n − O(1) ⇔ M ≤ 2^c·μ, for computable measures); the monotone dichotomy; **Chaitin's Ω** is ML-random and left-c.e.; qualitative incompleteness; M's predictions need not converge off-sequence on some ML-random sequence (Hutter–Muchnik, Lattimore–Hutter Thm 3) |
| `Search/Levin.lean` | Levin universal search: phase = Kt, cost < 4·2^ℓ·t; the search frontier (what is found first is found before the other is findable); two-stage search pays a sum where direct search pays a product, and wins only if verifying against W is cheap (both cases proved); a concrete search over `Nat.Partrec.Code` |
| `Semicomputable.lean` | `lowerSemicomputable_M`: `M U` is approximable from below by a computable monotone sequence |
| `Convergence.lean` | Solomonoff's convergence theorem: `Σ_t E[(error)²] ≤ ln(1/c)/2` for a `c`-dominated measure (binary Pinsker proved here); `≤ \|w\|·ln 2/2` when `U` simulates `T` after `w`; instantiated on the universal machine |
| `Levin.lean` | **Levin's theorem**: a semimeasure is `M T` for some monotone machine `T` iff it is lower semicomputable (`exists_monoMachine_M_eq_iff`), with an explicit machine construction |
| `Merging.lean` (+ `Merging/`) | **Blackwell–Dubins merging of opinions** for binary sequences under `P ≪ Q` alone (`ae_tendsto_condVariation`); k-step merging uniform in k for semimeasures dominating `c·μ` (`ae_mergesAlong`; no rate); Müller's Thm 4.4 and 5.2 for continuations of every length |
| `Muller.lean` (+ `Muller/`) | Müller's *Law without law*: persistence of regularities (Thm 4.2, e.g. `M(1 | 1ⁿ) → 1` with summable failures); encoding invariance (Thm 3.3) for any computable prefix-preserving bijection; almost-sure convergence (Lemma 4.3); Thm 4.4 under Müller's prior `P` as a measure on sequences (`algPriorMeasure`), for every computable measure; emergence of objective reality (Thm 5.2; all continuation lengths via `Merging`) |
| `KraftChaitin.lean` | the Kraft–Chaitin theorem: an online, computable prefix-code allocator serving every request stream with Σ 2^{-ℓ} ≤ 1 (`exists_code`, `eq_of_code_prefix`, `computable_code`), and prefix machines built from request streams |
| `Coding.lean` | the coding theorem for letters: an optimal prefix machine exists, `KU` and prefix complexity agree up to O(1) (`Universal.KP_le_KU_and_KU_le_KP`), and `2^{-K(x)}` and `M U [x]` agree up to a constant factor (`Universal.twoPowNeg_KP_le_M_and_M_le`) |

Known cleanup: `LDependence.lean` (`ldep_*`) and `SOA/Papers/Incubator/Machine.lean` (`inc_*`) re-prove a few
tape lemmas that `Measure.lean` also proves, because they were written in parallel.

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

**1. Life history cancels exactly (one-shot toy, shared world-independent kernel)** (`post_eq_labelPost_of_A_history`, `post_eq_post_of_exclusive`;
general: `General.post_eq_labelPost_of_exclusive`, `General.post_eq_post_of_exclusive`).
Take any history only the A-observer could have. Under any bridge that does not read the observer's stream (and with a life kernel that does not depend on the world), `P(H | h)` equals
`sHA / (sHA + sTA + sTB)`, a number fixed by the bridge alone. Validation timing and
divergent lives multiply the heads worlds and the tails worlds by the same factor, because it
is the same observer's stream in both. **Figures 1, 2 and 3 get the same answer under any one
stream-blind bridge.** For bridges that read the stream, see `SOA/ContentAddressed.lean`: there the history does move the bridge weights.

**2. Stuart's two answers are two different bridges** (`labelPost_eq_half_iff`, `labelPost_eq_third_iff`).
- §1.6.1, Beauty: "`1/4` on each pair; seeing A leaves `1/2`". That is the **census** bridge:
  list the subjects who exist, pick one (`sHA = sTA + sTB`). Halfer.
- §1.7.1, Sailor's Child: "existence rules out (H,B); the remaining pairs are equiprobable".
  That is the **slot** bridge: name a city, output whoever is there, halt if nobody is
  (`2·sHA = sTA + sTB`). Thirder.

The same post computes the two problems with two different bridge rules. For stream-blind
bridges nothing in the history graphs chooses between them (result 1). For content-addressed
bridges the histories do matter (`sailor_rest_not_pair`: divergent lives remove the
label-blind pair test).

**3. In the one-shot toy, history cannot pick the bridge** (also true for single-observer histories; false once the history contains multi-observer events; see Audit status) (`likelihood_slot_div_census_of_A_history`, `likelihood_slot_div_census_of_shared`).
For every experimental history, before or after the label and however long, the slot bridge
has exactly `3/4` of the census bridge's likelihood. That factor is the evidence from
existing at all. For these two stream-blind bridges no later observation moves it; bridges that address observers by content behave differently (`lateBeauty_evidence`).
`P_L` sums over both, giving `P(H | A) = (a + 2c)/(3a + 4c)` (`labelPost_mix_slot_census`), where
`a` and `c` are `2^{-description length}` of the two kinds of bridge code. This number can be
anywhere between `1/3` and `1/2`, depending on `L`. §3.1.3 of the post accepts
`L`-dependence for multiverse questions; this result shows it reaches incubator Sleeping
Beauty itself.

**4. Classical anthropics are bridges, and `P_L` mixes them** (`General.labelPost_censusBridge`,
`General.labelPost_addressBridge`, `General.post_mix_of_exclusive`).
- The census bridge on a reference class `R` *is* SSA(`R`), for every `R`.
- A fixed-address bridge (constant weight on whoever exists, halt on empty addresses) *is*
  SIA.
- A finite mixture of bridges with weights `a_i` gives the posterior
  `Σ a_i·∫_E sel_i / Σ a_i·Z_i`, where for stream-blind bridges the evidence `Z_i` does not
  depend on the history. This is a statement *about* mixtures: we have not proved that the
  universal `M` decomposes as such a mixture (universal machines *dominate* the composite
  machine: `SOA/Solomonoff/Decomposition.lean` proves that composite world/bridge/life
  machines are *exactly* such a mixture, but not that the universal `M` is one). Bridges that read the stream
  are covered in `SOA/ContentAddressed.lean`, and there the history does move the weights.

**5. Dilution: big reference classes make SSA into SIA** (`General.tendsto_labelPost_diluted`,
`labelPost_censusAmong`).
Put the subjects in a census class among `n` bystanders. For any world measure, the SSA
answer tends to the SIA answer as `n → ∞`; in the four-world problem it is exactly
`(n+2)/(3n+4)`. For census bridges, then, a halfer answer needs a reference class that is
(about) exactly the experimental subjects. (This covers census bridges only; it is not a
theorem about every bridge.)

**What the post gets right.** Consistency: `P_L` is a semimeasure, so conditioning is a
martingale. That's the real and nice part. §1.8 (early room information) also comes out as
Stuart says: for any symmetric bridge, learning the label leaves `P(H)` unchanged
(`post_eq_labelPost_of_symmetric`). But under any one bridge, §1.8 and the Sailor's Child get the
same answer (`InfoCriterion.early_label_eq_sailor`), so a bridge that makes §1.8 a halfer
makes the Sailor's Child a halfer too. Stuart's four conditions are his device for separating
the two, and in `ContentAddressed.lean` the separating mechanism turns out to be close to his
condition 4.

**What this does not settle.** Which bridge is shortest in a "reasonable" `L` is still open.
The results say *what* the answer depends on (bridge description length, and the size of the
bridge's reference class relative to the experiment). For stream-blind bridges the post's
validation/divergence story does not enter. For content-addressed bridges it can enter,
through which tests are cheap; see `ContentAddressed.lean`.

## Further directions (in progress)

- **Anthropic shadow and quantum immortality** (`SOA/Shadow.lean`, *toy, under revision*). On a
  finite class of stationary risky sources: unnormalised (SOA) conditioning updates on survival
  (no shadow); Solomonoff normalisation equals SOA conditioned on surviving the next step
  (`globalCond_eq`). Caveats from the audit: "per-world renormalisation" depends on how the
  mixture is cut into worlds (it is the identity on deterministic programs), so it is not an
  operation on a semimeasure; "no immortality under SOA" (`survNext_lt_one`) assumes every world
  is risky, and with a risk-free world the survival forecast tends to 1; "immortality" for a
  normalised measure is definitional; death is modelled only as finite output (the post's §2.4
  lists three options). Not yet about `SOA.Solomonoff.M`.
- **Anthropic decision theory as bridges** (`SOA/Decision.lean`, done). A bridge's weights are
  exactly the weights a world-prior agent puts on its copies. An egoist using the address (SIA)
  posterior accepts exactly the bets a *total* utilitarian accepts; one using the census (SSA)
  posterior accepts exactly the bets an *average* utilitarian accepts (these egoists value only their own payoff; with linked decisions ADT pairs SSA with *total* utilitarianism instead, so this is not Armstrong's correspondence verbatim). This holds before the
  label for any bet, and after it for symmetric bets (`egoAccepts_addressBridge_iff_of_shared`,
  `egoAccepts_censusBridge_iff_of_shared`, `egoAccepts_iff_of_exclusive_of_symmetric`). It is a
  bridge form of Armstrong's *Anthropic decision theory* (arXiv:1110.6437). On the thread's
  betting question: the heads ticket's break-even price is 1/2 for census and 1/3 for slot. The
  bet "win 1 on heads, lose 3/4 on tails" is accepted by census Beauties (+1/8 each) while
  losing money in total (−1/4; `census_accepts_total_rejects`).
- **§2.2 asymmetric duplication** (`SOA/Duplication.lean`, *under revision*). The numbers match the
  post (census 1/2 → 2/3, slot 1/3 → 1/2), but the model is the asymmetric incubator: there is no
  pre-fork observer, so a history "shared" by both copies silently includes Sunday, and the slot
  bridge assigns an untossed coin 1/3 on Sunday. (That holds for bridges that weigh only complete streams; a forward slot bridge that halts at an empty slot gives Sunday 1/2 and waking 1/3.)
- Next: Doomsday and birth rank as bridges; the Kraft–Chaitin theorem (the converse
  complexity bound).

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
