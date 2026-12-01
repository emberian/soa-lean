# Depth review: SOA/Stream (16), SOA/Problems (10), SOA/Selection (2), plus Solomonoff/Search/Levin

Read-only review. I read the code and proofs, not the lane notes. Classes: D deep, S standard but shallow,
R renaming/definitional/numeric, V vacuous-ish. Counts are for headline theorems (the ones the module
docstrings advertise), not for helper lemmas.

## Verdicts on the suspicions I was asked to test

1. **"Frozen odds" (`Experiment.posterior_address_div_census`) is Bayes' rule. CONFIRMED, and it is worse than
   that.** `filterThenEvent F b m := F.addressBridge.rule.exceptAt b.rule m`. Up to time `m`, `pathProb_exceptAt`
   makes the address version and the census version *the same function* of the history. So the likelihood ratio is
   identically 1 by construction, and the theorem is `Mixture.posterior_div_posterior` with equal likelihoods (a
   12-line proof: `simp` plus `mul_div_mul_right`). The only modelling content is
   `addressBridge_sel_eq_censusBridge_sel`: with a single candidate observer, "address" and "census" coincide.
   That is a 4-line case split. The same lemma appears **six more times**: `Exception.posterior_exceptOn_div`,
   `UniversalMixture.share_div_share_of_eq` and `exists_share_div_share_eq`, `UniversalBridge.share_filterThenEvent_div`,
   `Kernel.IsComputable.exists_frozen_odds` and `exists_filterThenEvent_frozen_odds`, and
   `SpeedPrior.posteriorM_div_frozen`. There is also `Muller/Exotic`, which is outside this cluster.
2. **Size-bias results are a covariance identity. CONFIRMED.** `SizeBias.lean` has one identity,
   `integral_sizeBiased_sub_integral`: `E_n f − E f = cov(f,n)/E n`. That identity is 5 lines once `covariance_eq_sub`
   is in hand. About 20 of its 38 theorems are the identity specialised to an indicator, then rewritten as a sign, an iff,
   a "conditional means" form, an odds form, and the same again given evidence. The magnitude bound is that identity
   plus Cauchy–Schwarz (S). The inspection inequality is the identity with `f = n` plus `Var ≥ 0` (S).
   `SizeBiasParadoxes` instantiates it (`feld_mean`, `inspection_mean` are R). The one real lemma there is the
   individual-level Feld inequality, by AM–GM over darts (S). Berkson is algebra (R/S).
3. **The universal-mixture files mostly restate decompositions. MOSTLY CONFIRMED, with one important exception.**
   - `UniversalMixture`: `exists_M_eq_mixture_twoPowNeg_KP_add` is an honest 30-line assembly of Levin's theorem,
     Kraft and lower semicomputability of `2^{-KP}`. That is the standard Li–Vitányi dominance (S; the depth is in
     `Solomonoff/Levin`). Everything else is frozen odds for a *chosen* decomposition (R). The file itself admits
     that the odds go from ⊤ to 0 as `V` changes. `componentWeight` is defined here, but nothing about it is proved
     here.
   - `UniversalBridge`: its docstring says "Status ... **Not met**". It contains the frozen odds again (R), and the
     ⊤/0 odds examples are degenerate (one weight is 0) (V). The switch construction is restated from
     `LDependence` (S). `not_validates_half_and_quarter` is a numeric twin of `Validation.not_validates_both` (R).
   - `ComponentWeight`: the characterisation `isComponent_iff_forall_le`, `componentWeight_eq_iInf` (optimal
     domination constant) and the uniform-exception cone trick are all S.
   - **`HypothesisWeight` is the exception.** `exists_componentWeight_bounds` is a two-sided `≍ 2^{-K(i)}` under
     effective separation, via the coding theorem along an antichain. `exists_cond_M_replicate_bounds` is Hutter's
     `M(0|1^m) ≍ 2^{-K(m)}`. Both are genuine (D, with the depth partly imported from the coding theorem), and
     `not_exists_componentWeight_le_mul_iSup` is a real negative result.
   - `EncodedBridge` is worth keeping. It shows that `componentWeight` cannot see bridge complexity (the cone
     argument), which is a real refutation, and `exists_card_cond_M_survival_le` is the Solomonoff
     deterministic-sequence error bound applied to survival filters: after m survivals `M` predicts survival > 1/2
     at all but `k` times, whatever the bridge. Its "frozen-odds formula" `exists_cond_M_encodedEvent_eq` is R, and
     the docstring admits its first term is exponentially small.
4. **The problem models' headline numbers are arithmetic. CONFIRMED.** Every credence in BeautySailor, Duplication,
   Forgetful, ElgaLewis and Betting is `decide`/`norm_num`/`linear_combination` on ℚ.
   - ElgaLewis's `elga_argument`, `lewis_argument` and `clash` are the papers' own high-school algebra (4–10 lines
     each).
   - The parametric criteria (`Betting.exists_book_iff`, `ElgaLewis.jump_eq_iff`, `Duplication.calibrated_iff`) are
     2×2 linear algebra (S).
   - The value is in the *modelling findings*, not the mathematics:
     - the forward slot bridge realises Elga with a halting bridge (`elga_forward`, `credAll_forwardAddress`);
     - the Sailor and Beauty models collapse (`rho_sailor_eq_rho_collapse`);
     - Forgetful's Wednesday value is 1/2 vs 2/3.

     Each of these is a short proof once the model is set up.
   - Several files admit that their main lemma is near-definitional: `cred_append_singleton_of_certain` ("close to
     definitional"), `forgettingIsDeath_memory` ("true by `memLineage`"), and `e1Proviso` ("vacuously true").
5. **The Levin-search frontier is monotonicity. CONFIRMED, and it has no consumers.** `frontier` is
   `costBefore_mono` plus `kt_le_iff`, and its own docstring says so. `kt_lt_of_bounds` is arithmetic.
   `levin` (Kraft geometric sum) is S. The real work in that file is the computability engineering of
   `levinSearch_partrec` / `levinSearch_dom_iff` (D−). Nothing in the repo uses `frontier`, `kt_lt_of_bounds` or
   `twoStage_*`. `SpeedPrior` imports `Search.Levin` and **uses nothing from it**: it redefines `Kt` as `weightKt`
   on its own `Explanation` type.

## Per-module table

| module | D/S/R/V | verdict | reason |
|---|---|---|---|
| Stream/Semimeasure | 0/6/3/0 | KEEP | foundation; kernel ↔ semimeasure is honest S |
| Stream/Mixture | 0/6/4/0 | KEEP | `M_eq_tsum_add_residual` (tape-measure decomposition) is the useful S; Bayes lemmas are R but needed |
| Stream/Validation | 1/5/3/0 | KEEP | `not_validates_rare` is a genuine counterexample (ratio vs difference); "validation is posterior weight" is R; merging is a wrapper |
| Stream/Divergence | 1/3/1/0 | KEEP + DEEPEN | Bhattacharyya supermartingale argument is real (D); but only two hypotheses, binary alphabet |
| Stream/Exception | 0/2/5/1 | MERGE → Mixture + HypothesisWeight | prior-odds-frozen is R (equal likelihoods); `ae_exception_posterior` self-admittedly says nothing once S meets the path |
| Stream/Experiment | 0/5/10/1 | DEEPEN (trim to ~15 thms) | frozen odds R; 13/30, 17/42 numeric R; only content is address=census for one observer |
| Stream/UniversalSemicomputable | 0/6/0/0 | KEEP (move to Solomonoff/) | computability plumbing, honest |
| Stream/UniversalMixture | 0/2/4/0 | MERGE → ComponentWeight/HypothesisWeight | one S assembly; rest is decomposition-dependent frozen odds |
| Stream/ComponentWeight | 0/6/2/0 | KEEP (absorb UniversalMixture's `share`/`componentWeight`) | clean characterisation, S |
| Stream/HypothesisWeight | 2/4/1/0 | KEEP | best file in the cluster: two-sided coding bounds, Hutter (17) |
| Stream/UniversalBridge | 0/6/8/3 | DELETE (move plumbing into EncodedBridge) | self-declared "Not met"; label-indexed decomposition superseded by EncodedBridge |
| Stream/EncodedBridge | 1/6/3/0 | KEEP | cone refutation plus survival error bound are the real anthropic results here |
| Stream/Covariance | 0/7/1/0 | KEEP (upstream to Mathlib) | library gaps (Cauchy–Schwarz, Chebyshev, total covariance) |
| Stream/SizeBias | 0/10/20/0 | DEEPEN (cut ~20 corollaries) | one covariance identity, restated many ways |
| Stream/SizeBiasParadoxes | 0/5/6/0 | MERGE → SizeBias examples | instances; Feld AM–GM lemma is the keeper |
| Stream/Association | 0/12/8/0 | KEEP-light (merge with Covariance) | Harris/FKG wrappers, Wellman sign composition; only Mariven consumes it |
| Problems/Basic | infra | KEEP | types |
| Problems/Temporal | 0/6/4/0 | KEEP, unify twins | infra; `Experiment`/`Bridge`/`IsSemimeasure` duplicate Stream's in ℚ |
| Problems/StreamMixture | 0/2/1/0 | KEEP + extend | the seam; should link `cred` to `Stream.posterior` (it explicitly doesn't) |
| Problems/BeautySailor | 0/3/15/0 | KEEP compact | negative finding (collapse) is the value; credence table is R |
| Problems/Duplication | 0/3/25/0 | trim | numeric; `not_exists_leafOnly_bridge_eq_sia` is a 3-line instance of `credAll_mon_eq_credAll_sun` |
| Problems/ElgaLewis | 0/6/25/1 | KEEP compact | checks the papers' algebra; `elga_forward` modelling insight; `e1Proviso` vacuous |
| Problems/Forgetful | 0/4/30/1 | trim | Wednesday 1/2 vs 2/3 is the value; `forgettingIsDeath_memory` is by definition |
| Problems/Betting | 0/4/20/0 | trim | `exists_book_iff` (2×2 criterion) S; tables R |
| Problems/ContentTestMixture | 2/25/70/2 | DEEPEN or cut to ~10 thms | `gate` + `KU_map_le` program-transformation bound is real (D−); its headline comparison was refuted by its own audit; 1645-line leaf |
| Problems/WorldReadingBridge | 1/10/15/3 | KEEP the two machine theorems, delete the V | shortcut optimal machines (D−) are an L-dependence result; `exists_K_worldHA_le_of_map`, `sailor_not_separated` self-admittedly have no content |
| Selection/CosmologicalSelection | 0/8/6/0 | DEEPEN | one-step unfolding plus geometric decay plus a ratio induction; the real limit theorem (Perron–Frobenius / Kesten–Stigum) is "not proved here" |
| Selection/SpeedPrior | 0/2/12/0 | DEEPEN or MERGE → Search/Levin | geometric series plus exponent comparisons plus a 4th frozen-odds copy; dead import of Levin |
| Solomonoff/Search/Levin (consumers here) | 1/4/2/0 | KEEP algorithm, DELETE frontier/twoStage | `levinSearch_partrec` is real; frontier is monotonicity and nothing uses it |

## Twin definitions and duplicated constructions

- **Bridge, 5 copies:** `FourWorld.Bridge`, `General.Bridge`, `Stream.Experiment.Bridge` (ℝ≥0∞, normalised),
  `Problems.Bridge` (ℚ, unnormalised, on stages), `Solomonoff.BridgeMixture.Bridge`. Census/address bridges exist in
  `Problems.Temporal`, `Stream.Experiment`, `General` and `FourWorld`.
- **Semimeasure, 3 copies:** `Stream.IsSemimeasure` (ℝ≥0∞), `Problems.IsSemimeasure` (ℚ),
  `Solomonoff.IsBitSemimeasure` (ℝ). The casts exist (`StreamMixture.toStream`, `IsSemimeasure.isBitSemimeasure`),
  but the Problems layer never uses Stream's posterior or validation theory.
- **Size bias, 2 copies:** `Olum.Population.tilt` (finite) and `Stream.sizeBiased` (measure), joined only by
  `Mariven.tilt_eq_sizeBiased`. `CosmologicalSelection` uses `tilt`.
- **Kt, 2 copies:** `SpeedPrior.weightKt`/`Explanation.time` and `Search.Levin.kt`/`ProgramSpace`, never connected.
- **Frozen odds, 7 copies** (listed above). One general lemma (`posterior_div_posterior` with
  `ν i h = ν j h`) covers all of them.
- **"Two models with different predictions are not both validated", 2 numeric twins:** `not_validates_both`
  (1/2 vs 1/3 at level < 1/7) and `not_validates_half_and_quarter` (1/2 vs 1/4 at level ≤ 1/8). Both are instances
  of `Validates.one_sub_mul_le`; state the general bound `|p − q| ≤ ε/(1−ε)` once.
- **Exception rule and its universal price, 2 places:** Exception (hand weights) and HypothesisWeight's
  `trueExceptAt` / `exists_cond_M_replicate_bounds` (complexity weights). The second is the deep version of the
  first.

## Paper formalisations that are arithmetic on a finite model

- ElgaLewis, Betting (Hitchcock/Briggs books), Duplication, Forgetful, BeautySailor, and SizeBiasParadoxes (Feld,
  Berkson): they check the papers' numbers.
- Errors and corrections worth keeping:
  - Feld's "always greater" is really "≥, with equality iff regular" (`feld_mean_eq_iff`);
  - Lewis's E1-proviso is vacuous on the common ground (`mondayRelevant`);
  - "only the pure slot bridge is safe" holds for the forward slot and fails for the backward slot
    (`address_causal_bookable`);
  - the Sailor/Beauty separation is refuted twice (BeautySailor collapse; WorldReadingBridge machine constants);
  - SpeedPrior's `weightS_eq` shows that `S` counts length twice, so `S ≠ Kt` per program.

  These corrections justify keeping a *compact* version of each file. They do not justify the credence tables.

## What a genuinely deep anthropic theorem in this framework would be

The framework's own docstrings name the gap every time: **no decomposition-independent statement about the weight
of a bridge in `M U` that depends on its description** (EncodedBridge, "What the refutation does not show"). They
also show that the domination constant `componentWeight` is the wrong tool (the cone argument), and that
finite-history predictions are unconstrained by the choice of universal machine (switch construction,
WorldReadingBridge). Everything currently proved is therefore one of three things:

- (a) frozen odds of hypotheses that are equal by construction;
- (b) facts about one chosen decomposition;
- (c) finite-history L-dependence.

The anthropic question that survives all three is **asymptotic**: does the choice of universal machine still matter
after an unbounded validating history? The deep theorem to aim for is an *asymptotic bridge-invariance or
L-dependence dichotomy* for existence-relevant events inside `M U`:

> Let a computable world sampler with observers, and a repeated existence-relevant event at times `m₁ < m₂ < …`,
> be given. Let `p_U(m) = cond (M U) (h_m) [outcome]` along a stream `h` generated by some computable bridge-readout.
> Either (i) there is an interval `I`, depending on the world model and not on `U`, such that for every universal
> `U`, `liminf/limsup p_U(m) ∈ I` almost surely; or (ii) for every `q` in the address–census hull `[1/3, 1/2]` there
> is a universal `U` with `p_U(m) → q` almost surely.

Proving (ii) requires a switch that keeps paying at unboundedly late event times against a history whose
probability decays. That is where `exists_cond_M_replicate_bounds` (`2^{-K(m)}` pricing) and
`exists_card_cond_M_survival_le` (bounded errors on deterministic filters) become ingredients rather than
endpoints. Proving (i) needs a coding theorem for the *total* program weight of a hypothesis class, which the repo
says is "not studied". Either outcome would answer, as a theorem, whether SOA gives the agent a definite anthropic
answer in the limit. A finite-model credence or a frozen ratio cannot answer that.

Two smaller deep targets fit the existing code:
- **Kesten–Stigum / Perron–Frobenius for CNS:** `law n → normalised left PF eigenvector of diag(N)·Q`, and
  mutation–selection balance. This would turn Smolin's "near a local maximum" into a statement that can be checked.
- **A countable-mixture, finite-alphabet Divergence:** the posterior of the true kernel tends to 1 against *every*
  rival whose product of affinities tends to 0. Its universal corollary would be that `M U`'s posterior on the true
  computable rule tends to 1, with exception rules priced at `2^{-K(m)}`.

## Top 10 deepen-or-delete actions (ranked by value)

1. **Replace the 7 frozen-odds copies with one lemma** (`posterior_div_posterior` under `ν i h = ν j h`) and
   delete `UniversalBridge` (self-declared "Not met"). Move its rational/computability plumbing
   (`IsRat`, `Bridge.isComputable_rule`) into EncodedBridge/UniversalSemicomputable. Also removes
   `exists_share_div_share_eq`, `exists_frozen_odds`, `exists_filterThenEvent_frozen_odds`, `posteriorM_div_frozen`.
2. **State and attack the asymptotic L-dependence dichotomy above.** It is the one theorem that would make the
   universal-prior track an anthropic result rather than a list of decompositions. Build it on
   HypothesisWeight + EncodedBridge.
3. **Merge Exception into HypothesisWeight:** generalise `exists_cond_M_replicate_bounds` from `trueExceptAt` to
   arbitrary computable `κ, κ'` ("κ except κ' at m" has weight `≍ 2^{-K(m)}` relative to κ in `M U`, under a
   separation witness). This is the quantitative Armstrong-vs-Kosoy claim that Exception only states for hand
   weights.
4. **Cut Experiment to its content:** address=census on single-observer experiments, the incubator rules, and
   `not_validates_hack`. Delete `posterior_address_div_census` and `cond_mixture_filterThenEvent` (corollaries of
   item 1), and the 13/30 and 17/42 numerics (or move them to a test file).
5. **Cut SizeBias to the identity plus 4–5 consequences** (shift, magnitude bound, inspection inequality,
   conditioning commutes, stochastic order). Fold SizeBiasParadoxes in as examples. To keep a deep result here,
   add Arratia–Goldstein's characterisation: `X* =ᵈ X + Y` with `Y` independent of `X` iff `X` is infinitely
   divisible. Unify `Olum.tilt` with `sizeBiased`.
6. **Prove Perron–Frobenius / Kesten–Stigum convergence in CosmologicalSelection.** The current file is one-step
   unfolding plus geometric decay; the limit it talks about is "not proved here".
7. **Delete `Search.Levin.frontier`, `kt_lt_of_bounds` and `twoStage_*`** (monotonicity and arithmetic; zero
   consumers). Remove SpeedPrior's dead `import SOA.Solomonoff.Search.Levin`, or actually connect `weightKt` to
   `Levin.kt` and prove Schmidhuber's (47) `S(x) ≤ 2^{-Kt(x)}` over a program space. Otherwise MERGE SpeedPrior's
   crossover algebra into a short example.
8. **Unify the twin `Experiment`/`Bridge`/`IsSemimeasure`** of `Problems.Temporal` (ℚ) with `Stream.Experiment`
   (ℝ≥0∞), and make StreamMixture prove `cred = Stream.posterior`. Then Duplication, Forgetful and ElgaLewis can use
   Validation and Divergence instead of recomputing credences by `norm_num`. Collapse the five `Bridge` copies.
9. **Trim ContentTestMixture (1645 lines, no importers) to the theorems that survived its audit:** the `gate` /
   `KU_map_le` price bound, `cred = 1/(3−s)`, the crowd pigeonhole, and `unmarkedCrowd_sCred_eq_earlyBeauty` (the
   refutation). Delete the V items in WorldReadingBridge (`exists_K_worldHA_le_of_map`, `sailor_not_separated`,
   whose hypothesis is unused) and keep `exists_optimal_cred_eq_third/half`.
10. **Generalise Divergence to countable mixtures over a finite alphabet** and derive "`M U`'s posterior on the true
    computable rule → 1" from it with `exists_M_eq_add_of_lowerSemicomputable`. Then delete the instance
    specialisations (`ae_tendsto_halfer_div_thirder`, `ae_exception_posterior_thirder`,
    `ae_eventually_validates_thirder`), and merge the two numeric not-both-validated twins into one
    `|p−q| ≤ ε/(1−ε)` lemma.
