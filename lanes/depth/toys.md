# Depth review: the toy modules (`SOA/*.lean` + `SOA.lean`)

Scope: `FourWorld, General, ContentAddressed, InfoCriterion, Sculpture, Decision, Multiverse, Shadow,
Simulation, UDASSA, Infinite, FNC` (7,806 lines) and the umbrella. Question per module: is anything
here *not* already proved better in `SOA/Solomonoff`, `SOA/Stream`, `SOA/Problems`, `SOA/Papers`?
Counts are over the headline theorems the module docstrings advertise (D deep / S standard-shallow /
R renaming-definitional-numeric / V vacuous-ish). Classifications come from reading the code (proof
length, what the proof uses, whether the definitions were chosen to make the statement an unfolding).

## Per-module table

| module | lines | D/S/R/V | verdict | one-line reason |
|---|---|---|---|---|
| `FourWorld` | 593 | 0/6/14/0 | **DELETE** | Four-world ℚ arithmetic. Each number is reproved on real objects: `(a+2c)/(3a+4c)` is `Papers/Incubator/Machine.cond_labelA_heads` (a real monotone machine); slot 1/3, census 1/2 are `Stream/Experiment.incubator_address_normalizedRule`, `incubator_census_rule`; "validation can't pick the bridge" (ratio 3/4) is `Experiment.pathProb_leaky` / `posterior_address_div_census`; mixture range is `Experiment.inv_three_le_cond_mixture`, `cond_mixture_le_inv_two` |
| `General` | 475 | 1/5/5/0 | **DELETE after one port** | Frozen odds / history cancels (`post_eq_labelPost_of_exclusive`) is a 5-line cancellation, superseded by `Experiment.posterior_address_div_census` and `Exception.posterior_exceptOn_div`; address=SIA and census=SSA (`labelPost_censusBridge` is `rfl`) are `Olum.posterior_address/census`, `Mariven.worldPosterior_address/census`. **Only unique D:** `tendsto_labelPost_dilutedBy` (dominated convergence: SSA with a bystander-diluted reference class → SIA iff counts become relatively equal) with its two sharpness counterexamples |
| `ContentAddressed` | 1516 | 0/8/18/3 | **DELETE** | Two- or three-test mixtures in a hand-made `Test` language with weights as hypotheses. `Problems/ContentTestMixture` does the real thing: all r.e. tests priced by `KU`, `cred = 1/(3−s)`, `[1/3,1/2]` for every universal machine, and the "early/late split is an artefact" verdict (`unmarkedCrowd_sCred_eq_earlyBeauty`, `beautyCrowd_cred_lt_markedSailor_cred`). V: `told_priced`, `untold_priced`, `early_orbit_mix_le` carry the decisive weight comparison as a hypothesis (`untold_priced` needs `hpair`, a complexity lower bound nothing provides). `lateC_priced` (134 lines) is S: `KU_map_le` twice plus algebra |
| `InfoCriterion` | 632 | 0/4/8/0 | **DELETE** | Headline `cond_law_slot_eq_census` (slot and census laws proportional given the coin) is already a corollary of `Experiment.leaky_mul_eq_halfer`: address = census × 2^{−#heads}, a coin-measurable factor. The remainder reads Stuart's 2026-11-30 edit per problem (R) |
| `Sculpture` | 228 | 0/2/10/0 | **DELETE** | Every proof ≤ 12 lines on four worlds. Its formal core, that with a lone observer every rule agrees, is `Experiment.addressBridge_rule_eq_censusBridge_rule`. "Census is sensitive to non-copies, address is not" is `Mariven.census_real_lt_of_pop` / `address_eq_prior_of_count_eq` |
| `Decision` | 762 | 0/10/25/0 | **PORT small core, delete rest** | ADT correspondence (address egoist ≡ total utilitarian, census egoist ≡ average) is not in the audited layers. `Problems/Betting` has the wallets (`selfish`/`total`) but not the isomorphism. Proofs are S (`careValue_censusBridge` is near-definitional); the incubator section is ~25 numeric R lemmas |
| `Multiverse` | 244 | 0/1/8/0 | **DELETE** | By its own README line, "by construction": the bridge is defined to charge exactly the prior, so single = multiverse = copied is an unfolding. §3.1.3's real argument is not formalised. Nothing to port |
| `Shadow` | 796 | 2/10/6/0 | **PORT (rebase), then delete** | The one toy with substantive content that has no replacement: survival drives riskier worlds to 0 (`tendsto_survPost_zero`, `tendsto_survExp`), the iff-characterisations `survPost_eq_prior_iff`, `survExp_eq_one_iff`, "Solomonoff normalisation = SOA conditioned on surviving the next epoch" (`globalCond_eq_sum`), and the three-way separating example `signal_three_predictions` (7/16, 7/12, 1/2). Its `normalize` is a **third twin** of `Muller/Prior.normCond` and `Papers/Muller/Exotic.normPred` |
| `Simulation` | 461 | 0/5/12/0 | **PORT trilemma + (#), delete rest** | Its description-length section is replaced by `Papers/Muller/Exotic` (hosted vs bare-simulation mixture, Kraft bound on counting simulations), which says so in its docstring. The trilemma (`trilemma`, S arithmetic limit) and "(#) holds under both census and address, conditional on f_sim" (`simPost_censusBridge`, `simPost_addressBridge`, `simPost_eq_of_proportional`) appear nowhere else |
| `UDASSA` | 390 | 0/4/11/0 | **DELETE** | `udassa_clock_eq` is a 14-line factorisation under hypotheses picked to make it one: clock code independent of world and observer, deterministic world-independent lives. The "differences" are census-vs-address picks (the audit made it say so); `forgetful_soa` uses one tails stream, inconsistent with `Problems/Forgetful`. The machine link is a one-liner from `Decomposition` |
| `Infinite` | 902 | 3/15/10/0 | **PORT (repoint), then delete** | Largest block of genuine unported content. `infinitePi_someMatch` (infinite product measure, Neal §7.2); `tendsto_ratio_of_dominated`/`tendsto_ratio_zero` (DCT/Fatou tools); SIA losing every bounded hypothesis (`tendsto_countPost_trunc_zero`); non-commuting limits `fncPostOf_trunc_beauty`; window dependence only for galaxy-splitting exhaustions; D-SIA `λ⋆q` approximations (`simpson_le_lamStar`, `tendsto_dsiaPostC_lamStar[_zero]`); Kraft counterexample `sharedAddr_post`. R: `fncPostE_top` (true because `matchProbE ε ⊤ = 1` is stipulated) |
| `FNC` | 807 | 0/0/3/0 extra | **DELETE** | Near-verbatim twin of `Papers/Neal/FNC` (audited superset: same `matchProb`, `fncPostOf`, `tendsto_fncPostOf`, Beauty/Sailor, a better-stated total-probability result). The only extras are three bridge identifications (`fncPostOf_one_eq_post_firstTarget`, `tendsto_fncPostOf_post_predHalt`, `fncPostOf_eq_labelPost_addressBridge`), which are R against `ContentAddressed`/`General` definitions. It survives only because `Infinite` imports it |
| `SOA.lean` | 124 | n/a | edit | Umbrella. Drop the 12 toy imports, add the new port targets. (The lakefile glob `SOA.+` builds every file whatever the umbrella says, so it is deleting the files that matters) |

Overall: 12 toy modules, about 7,800 lines. About 1,900 lines carry content not proved better elsewhere
(Infinite, Shadow, the General dilution theorem, Simulation's trilemma/(#), Decision's ADT core). The
other ~5,900 lines are superseded or definitional.

## Import edges that block deletion (grep `^import SOA.<Toy>$` over `SOA/`, `SOA.lean`)

| toy | importers inside the lake library | blocks |
|---|---|---|
| `FourWorld` | `Decision`, `InfoCriterion`, `Sculpture` (toys), **`Papers/Incubator/Machine`** (non-toy), `SOA.lean` | Machine: the only non-toy edge in the cluster |
| `General` | `FourWorld`, `ContentAddressed`, `Multiverse`, `Simulation`, `Shadow` (all toys), `SOA.lean` | deleted last |
| `ContentAddressed` | `FNC` (toy), `SOA.lean` | via FNC ← Infinite |
| `FNC` | `Infinite` (toy), `SOA.lean` | via Infinite |
| `Infinite`, `Shadow`, `Simulation`, `UDASSA`, `Decision`, `Sculpture`, `InfoCriterion`, `Multiverse` | `SOA.lean` only | leaves |

Non-toy use of toy *declarations* (not only imports): only `Machine.cond_eq_labelPost`, which cites
`SOA.labelPost`, `SOA.mix`, `slot`, `census`, `labelPost_mix_slot_census` (Machine.lean:550–570, the
`#print axioms cond_eq_labelPost` at :618, and docstring lines 8, 27, 92). `General.joint` and
`General.Bridge` used by `Decomposition` and `Machine` already live in the non-toy
`Solomonoff/BridgeMixture.lean`.

`UDASSA` imports `Solomonoff/Decomposition`, which is not a toy, so nothing blocks it.

Files outside the lake globs import toys: `lanes/audit-checks.lean`, `lanes/audit-fable/{C2_SailorEqEarly,
C3_Misc,streams_DecompCheck,streams_ShadowCheck}.lean`, `lanes/audit-fable/held/{SimCheck,UdassaCheck,
InfiniteCheck}.lean`, `lanes/{fnc,infinite,simulation-udassa}-axioms.lean`. They do not block `lake build`.
`audit-checks.lean` already imports the deleted `SOA.Solomonoff.Incubator`, so it is dead already.

## Purge plan (in dependency order)

**Step 1: delete the leaves that have nothing to port.**
`Sculpture`, `InfoCriterion`, `Multiverse`, `UDASSA`. Remove their four lines from `SOA.lean`.

**Step 2: port Infinite, then delete Infinite → FNC → ContentAddressed.**
- `SOA/Papers/Neal/Infinite.lean` gets the FNC sections: `infinitePi_someMatch`, `matchProbE`,
  `tendsto_matchProbE`, `tendsto_fncPostOf_trunc`, `fncPostE_ge`, `tendsto_fncPostOf_zero`,
  `fncPostOf_fourPow_tendsto_zero`, `fnc_infiniteBeauty`, `fncPostOf_trunc_beauty`. It imports
  `SOA.Papers.Neal.FNC`, which has every name Infinite takes from the toy (`matchProb`, `fncPostOf`,
  `countPost`, `fncPostOf_beauty`, `uniform`) under namespace `SOA.Papers.Neal.FNC`.
- `SOA/Papers/Armstrong/InfiniteWorlds.lean` gets the SIA/SSA windows, the D-SIA `λ⋆q` section and the
  Kraft/per-world-code section (`tjoint_*`, `sharedAddr_post`). It imports `Papers/Armstrong/DSIA` and
  `Solomonoff/BridgeMixture`; inline `General.ssaPost` (one definition).
- The tools `tendsto_ratio_of_dominated` and `tendsto_ratio_zero` go wherever both files can import
  them (top of the Neal file, or a small `Stream` lemma file).
- Restate `fncPostE_top` as a corollary of `infinitePi_someMatch`, so the `matchProbE ε ⊤ = 1`
  stipulation is justified and not assumed (it currently also covers `ε = 0`).
- Then delete `Infinite`, `FNC` and `ContentAddressed`. Nothing from `ContentAddressed` needs porting.
  Optional: the first-match = existential-conditioning identification (`post_firstTarget_self`) as one
  lemma over `Stream.Experiment` bridges. `Papers/Neal/FNC`'s "Not ported from the toy module" note
  names it as the missing bridge link. It is S/R, so the port is about closing that note, not depth.

**Step 3: rebase Shadow, then delete it.**
`SOA/Stream/Death.lean` (or `Stream/Shadow.lean`): the catastrophe model as a `Stream.mixture` of
per-world kernels that lose mass. Use **one** normalisation: lift `Papers/Muller/Exotic.normPred` into
`Stream/Semimeasure` and prove `Muller/Prior.normCond U = normPred (M U)`. Shadow's `normalize` (ℝ) is
the third twin. Port `survNext_lt_one`, `tendsto_survPost_zero`, `monotone_survPost`,
`tendsto_survExp`, `normPost_eq_prior`, `post_eq_reweight`, `survPost_eq_prior_iff`,
`survExp_eq_one_iff`, `constRisk_shadow_not_immortal`, `globalCond_eq_sum`,
`signal_three_predictions`. The population section (census over survivors = shadow; census over the
population and address = no shadow) moves onto `Experiment.addressBridge/censusBridge`, or onto Olum
`tilt` with surviving counts. **DEEPEN while porting:** state `globalCond_eq_sum` for `M U` itself
("Solomonoff normalisation = `cond (M U)` conditioned on the stream continuing"), which turns Müller's
Observation 5.4 from a docstring remark into a theorem about `algPrior`. This is ARCHITECTURE
"stronger approach 3".

**Step 4: small ports from Decision and Simulation, then delete both.**
- `SOA/Papers/Armstrong/ADT.lean` (Armstrong, *Anthropic decision theory*, arXiv:1110.6437): on
  `Stream.Experiment`, for a shared history the address-bridge egoist's expected payoff is the
  world-prior total over copies and the census egoist's is the average (`postExpect_of_shared`,
  `careValue_addressBridge/censusBridge`, `egoAccepts_*_iff_of_shared`), plus Signer's counterexample
  `census_accepts_total_rejects`. Tie it to `Problems/Betting.Wallet.total/selfish`. About 150 lines.
  ARCHITECTURE already lists "decision-theory correspondences (re-founded on per-person wallets)" as
  content to port.
- `SOA/Papers/Bostrom/Simulation.lean`: `fsim_of_counts`, `trilemma`, and (#) under census and under
  address as `Olum.PopulationModel` tilt lemmas (simulated/unsimulated classes),
  `simPost_eq_of_proportional`, `simPost_unequal_prices`. Do not port the DL section (`Muller/Exotic`
  replaced it). About 120 lines.
- Then delete `Decision` and `Simulation`.

**Step 5: unhook Machine, delete FourWorld.**
In `Papers/Incubator/Machine.lean`, delete `cond_eq_labelPost` (lines 550–570) and its
`#print axioms` (line 618), drop `import SOA.FourWorld` (`Decomposition` already brings in
`BridgeMixture`), and fix docstring lines 8, 27, 92 to cite `Stream/Experiment` in place of the toy.
`cond_labelA_heads` already states `(a+2c)/(3a+4c)` explicitly, so nothing is lost. Then delete
`FourWorld`.

**Step 6: port the dilution theorem, delete General, rename.**
Port `tendsto_labelPost_dilutedBy`, `tendsto_labelPost_dilutedBy_headsOnly` and
`labelPost_dilutedBy_proportional` into `Papers/Olum/Population.lean` as
`PopulationModel.tendsto_ssa_dilute`: a census whose reference class adds `a k + d w` bystander
observers (a class that never shows evidence `c`) tends to `sia` iff the offsets stay bounded; heads-only
bystanders give 0; `k` vs `2k+1` gives 2/3. On finite worlds the proof gets easier (a finite-sum limit).
If the measure-theoretic generality is wanted, keep the DCT proof over a `Measure W` in a `Stream`
lemma file. Then delete `General`, and rename `BridgeMixture`'s namespace `SOA.General` → e.g.
`SOA.Solomonoff.Bridge` (ARCHITECTURE already promises this), updating `Decomposition` and `Machine`.

**Step 7: umbrella and docs.**
`SOA.lean`: remove the 12 toy imports and add `Papers/Neal/Infinite`, `Papers/Armstrong/InfiniteWorlds`,
`Papers/Armstrong/ADT`, `Papers/Bostrom/Simulation`, `Stream/Death`. Update README rows 64–69 and
74–76, ARCHITECTURE "The toys" and the purge log, and STATEMENTS.md (104 lines mention the toys).

## Duplicated constructions and twin definitions

- `SOA/FNC.lean` ≡ `Papers/Neal/FNC.lean` (`matchProb`, `pow_add_mul_geom`, `pi_someMatch`, `fncPostOf`,
  `ssaSiaPost`, `countPost`, `fncDensity`, `tendsto_fncPostOf*`, Beauty/Sailor lemmas): whole-file twin.
- `General.uniform`, `General.lintegral_restrict_fintype` ≡ `Papers/Neal/FNC.uniform`,
  `lintegral_restrict_fintype`.
- Solomonoff normalisation three times: `Shadow.normalize` (ℝ), `Solomonoff/Muller/Prior.normCond`/`algPrior`
  (on `M U`), `Papers/Muller/Exotic.normPred` (any semimeasure).
- Address/census bridges four times: `General.addressBridge/censusBridge`, `FourWorld.slot/census`,
  `Stream/Experiment.addressBridge/censusBridge`, plus the re-derivations `Olum.posterior_address/census`
  and `Mariven.worldPosterior_address/census` (non-toy, but the last two re-prove the same tilt; flag for
  the Papers reviewer).
- `General.Exclusive`, `ContentAddressed`'s exclusivity, `ContentTestMixture.Scenario.Exclusive`,
  `WorldReadingBridge`'s exclusivity: four "only A can have h" predicates.
- `FourWorld.Coin/Side/World` vs `Problems/Basic.Coin/Side/World`: the purge log already notes this.

## Top 10 deepen-or-delete actions, ranked by value

1. **Port `Infinite`** to `Papers/Neal/Infinite` + `Papers/Armstrong/InfiniteWorlds` (repoint onto
   `Papers/Neal/FNC`). This keeps the cluster's largest block of real content and unlocks deleting
   `Infinite`, `FNC` and `ContentAddressed` (3,225 lines).
2. **Delete `ContentAddressed`** (1,516 lines). `ContentTestMixture` supersedes it with real `KU` pricing over
   all r.e. tests. Its `told/untold_priced` are hypothesis-carried (V).
3. **Rebase `Shadow` onto Stream + one normalisation, and deepen to `M U`**: Solomonoff normalisation =
   conditioning on continuation, which makes Müller Obs. 5.4 a theorem. This also kills the
   normalisation triplet.
4. **Unhook `Machine` from `FourWorld`** (delete `cond_eq_labelPost`, a cross-link to toy arithmetic)
   and **delete `FourWorld`** (593 lines). This removes the only rule-violating non-toy → toy edge.
5. **Delete `FNC`** (807 lines, a whole-file twin of the audited Neal port) once step 1 lands.
6. **Port the dilution theorem** (SSA → SIA iff relative bystander counts equalise, with both
   counterexamples) into `Papers/Olum`, then **delete `General`** and rename `BridgeMixture`'s namespace.
7. **Delete `Decision` after a 150-line ADT port** onto Stream bridges and Betting wallets.
8. **Delete `Multiverse`, `Sculpture`, `InfoCriterion`** outright (1,104 lines, R by construction or
   corollaries of `Experiment.addressBridge_rule_eq_censusBridge_rule` / `leaky_mul_eq_halfer`).
9. **Delete `UDASSA`** (390 lines). Its only theorem is a factorisation under engineered hypotheses, and
   its examples are census-vs-address picks. Optional DEEPEN if UDASSA is ever wanted: on `M U`, prove
   when the exact-output UD and the prefix measure give different world posteriors (prefix-freeness of
   moment contents is the condition `prefixKernel_eq_momentKernel` already isolates).
10. **Port Simulation's trilemma and (#)** to `Papers/Bostrom/Simulation` on Olum populations, then
    delete `Simulation`. Its DL section is already replaced by `Papers/Muller/Exotic`.
