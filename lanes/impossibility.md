# Lane I: Armstrong's anthropic impossibility result

File: `SOA/Impossibility.lean` (namespace `SOA.Impossibility`), imports `SOA.Duplication`.
Axioms check: `lanes/impossibility-axioms.lean` (log in `lanes/impossibility-logs/axioms.log`):
every headline theorem depends only on propext, Classical.choice, Quot.sound.

D-SIA (post III) was dropped from this lane at the coordinator's request: another lane owns it
in `SOA/Infinite.lean`. My draft (green, axioms clean) is kept outside the tree at
`/private/tmp/claude-501/-Users-ember-dev-armstrong-soa/e31f4c22-b038-4b90-8e6a-f76eff75be53/scratchpad/DSIA.lean`
for that lane to reuse: Simpson index, uniform = C-SIA, even-refinement invariance, anchor
ratio with expectation 1 (and not identically 1: `(1/2,1/4,1/4)` gives `4/3`), λ-modal bound,
countable-type positivity, C-SIA divergence, Infinite SB with errors = `2/(3+ε²)`.

## Formalisation choices
- `Setup`: deterministic worlds, positive prior, final agents with complete lives, and
  `count w h` = agent-stages with history h (separate data, because duplication makes stages
  and lives differ). `ofSplit d`: one agent until depth d. `ofLives`: no duplication.
- `Theory W α := Finset W → List α → ℝ`, Q(E,h) = P(world ∈ E and I have history h).
- Simple Bayes written `Q(E,h) = P(E|h)·Q(h)` (equivalent when Q(h) ≠ 0; avoids Lean's 0/0 = 0
  silently making Simple Bayes imply regularity).
- Total probability: Q(univ,[]) = 1, disjoint world additivity, and Σ_{f∈F} Q(E,f) = Q(E,[]) for
  every F exclusive (prefix-incomparable) and exhaustive on E.

## Findings (true vs false in the source)
- Main theorem true as stated (`DSB.no_desiderata`); only Simple Bayes at h0,h1,h2, total
  probability for {h0}, {h1,h2}, and regularity at h2 are used. Each pair of desiderata is
  satisfiable (outsider, roomA, SOA/census).
- Post II tl;dr "no reasonable theory stays consistent across a duplication event": false in
  general (`desiderata_symmetric`, `Setup.desiderata_census_ofSplit`): needs world-dependent
  branching.
- Inert-duplicate footnote: 3/4, 1/4 inconsistent (`inert_not_three_quarters`); census gives
  1/2, 1/4, dead 1/4.
- Chosen world-size: "probability of heads 10⁹/(10⁹+1)" should be tails (`chosen_sia_billion`).
- SOA: every admissible bridge (incl. mixtures) is regular + total probability, so violates
  Simple Bayes; census at Tuesday (2/3), slot = "SIA over full future histories" at Sunday (1/3).
- Post I: crisp content is `sia_eq_bayes` plus `desiderata_siaStream` (consistency without
  duplication) and `siaStream_cond` (its conditionals are SIA's). Assumptions 1–5 of post I
  (counterfactual death, tapes, Aumann) are philosophical and not formalised.

# Quest 2: simulation argument and UDASSA

Files: `SOA/Simulation.lean`, `SOA/UDASSA.lean`. Axioms: `lanes/simulation-udassa-axioms.lean`
(log `lanes/impossibility-logs/axioms-sim-udassa.log`), 29 theorems, all
`[propext, Classical.choice, Quot.sound]`.

Sources saved: `source/canon/bostrom2003.{pdf,txt}` (simulation-argument.com/simulation.pdf);
`source/canon/udassa/summary1.{html,txt}` (Hal Finney, *Summary of UDASSA*, finney.org/~hal/udassa,
archived copy), `index.{html,txt}` (Finney's UDASSA front page), `weidai-2007-10-05.{html,txt}`
(Wei Dai, everything-list, "how to define ASSA"). One Kagi search used.

## Simulation
- Trilemma (*) is arithmetic and true (`trilemma`); (*) from counts needs every simulation to hold
  H observers (`fsim_of_counts`).
- (#) conditional on f_sim = x: census over observers-like-you gives x; so does the address bridge.
  Unconditionally they differ (1/4 vs 1/3 example). In a world with both kinds, (#) holds iff the
  bridge prices simulated = unsimulated (`bland_iff`): the indifference principle is that
  assumption, not a consequence of "no information".
- Description-length bridge (k extra bits per simulated observer): s/(s + 2^k r); ≤ 1/2 when
  s ≤ 2^k r; = 1/(1+r) when the k bits are exactly the index of one of 2^k simulations.

## UDASSA
- UDASSA = General.joint over observer-moments with exact-content kernel.
- Clock-located, memory-carrying moments: UDASSA measure = τ(|h|) × SOA joint; posteriors equal.
- Breaks: observer-dependent time code (census over moments: 1/3 vs SOA 1/2, longevity penalty);
  memoryless moments (forgetful SB: 2/3 vs SOA 1/2; memory restores 1/2).
- Finney's two-part programs = Decomposition composites with O × T; M = UDASSA joint with prefix
  kernel (= exact kernel when no content strictly extends m); universal machines dominate it.
