<!-- OBSOLETE (2026-11-30): superseded by the Fable audits; its point 1 and the bridge story rest on the one-shot toy. Not to be posted. -->
<!-- Draft reply in the thread under Stuart's comment ZazvD9KPXahuZQuGC ("Still lacking: a useful
     full formalisation"), also touching Vanessa Kosoy's question (xu8XebnqwRdeTjjaF). Not posted.
     Sixth revision: point 1's hypothesis weakened to the proved product-environment theorem (SOA/Validation.lean). -->

On a full formalisation: here is an attempt, machine-checked in Lean 4 + Mathlib:
https://github.com/emberian/soa-lean (theorem statements only, proofs omitted: `STATEMENTS.md`).
P_L is a semimeasure, so conditioning on observations is well defined. The repo also locates
where the halfer/thirder split can and can't come from, within world/bridge/life mixtures
that P_L dominates.

Split each program that outputs an observer's stream into a world part, a **bridge** (code that
picks whose stream to output, or halts) and that observer's life. For computable pieces, the
composite is a monotone machine whose semimeasure is exactly that world/bridge/life mixture,
and every universal machine dominates it.

1. **Bridges that don't read the stream.** Let the observer's life depend arbitrarily on an
   environment: physics, world models being validated, worlds where the history is impossible
   (even with an improper prior over environments). As long as the environment is independent
   of the coin and of the bridge, then for any history only the room-A Beauty (or the Amsterdam
   child) could have, the whole validation integral cancels and P(H|h) is fixed by the bridge.
   Validation still happens, as an ordinary Bayesian update on the environment; it just doesn't
   touch the coin. (If the environment is correlated with the coin, cancellation fails, and
   there are counterexamples in the repo.) So within one such bridge, Figures 1–3 get
   the same answer, and validation order can't move it. §1.6.1's numbers are a census bridge
   (pick among the subjects who exist: 1/2); §1.7.1's are a slot bridge (name the room or city,
   halt if it's empty: 1/3). On Vanessa's question: with stream-blind bridges, nothing in the
   narrative selects one over the other. The split is a per-problem choice of bridge, which in
   your account the validated model makes. That moves the question to what in P_L makes that
   choice.

2. **Bridges that read the stream are where history can enter.** A bridge can pick "uniformly
   among observers whose stream passes a test", which is exactly SSA over those observers.
   Price each test by 2^{-K} on a universal machine. (Kolmogorov complexity is built in the
   repo: invariance, K(f x) ≤ K(x) + c for computable f, and Kraft.) Then the answer depends on
   which cheap tests exist, i.e. on L again:
   - Against a test that must encode the shared content, a cheap test matching only your copy
     (e.g. "my first observation is the room-A plaque") brings the answer within any δ of 1/3
     for all but finitely many contents. A cheap test matching both copies ("my first observation is a room
     plaque") keeps the halfer share bounded away from zero instead (2/5 at equal weights, for every
     content).
   - Which of these cheap tests exist depends on how the distinguishing observation can be
     described, and that varies with the description language. I first thought this made
     early and late room labels come apart, but that turned out to be an artefact of which
     tests I put in each mixture.

   Your condition 4 holds for early-label Beauty in this sense: the test matching both copies is
   the single-copy test with the label dropped, which provably costs at most a constant more.
   Whether it yields a halfer share depends on which tests the mixture includes.

3. **The §1.7.1 information sentence.** Given the coin, the slot and census bridges induce
   literally the same law, so no criterion on that law separates them. Read per problem (A/B
   as which agent in Beauty, port order in the Sailor's Child), your criterion does match your
   verdicts. But it classifies the world model rather than deriving it.

4. **Universality doesn't decide it.** For every universal machine, there are universal ones
   whose one-shot P(heads | wake, room A) tends to 1/3, and others tending to 1/2. This is
   generic (cf. Leike & Hutter 2015): universality doesn't constrain single predictions.
   Solomonoff's convergence theorem (proved: summed squared error ≤ ln(1/c)/2) bounds errors
   only in aggregate.

Also checked: §3.1's footnote holds exactly for bridges whose address cost equals the prior
(which is the footnote's assumption); forgetful Beauty is 2/3 under stream death and 1/2 under
merger; and your prefix-free P_L is literally M of a machine that is universal among
program-then-stream machines.

Caveats. The anthropic theorems are about structured mixtures that every universal machine
dominates; I haven't shown P_L *is* such a mixture. In point 2 the test language is ours, each
mixture is a hand-picked subset of it, and the conclusions depend on that choice. Upper bounds
on K are proved; lower bounds are not. Prior art you may want: Markus Müller, "Law without
law", *Quantum* 4, 301 (2020), which takes a universal prior over observer-state histories as
fundamental.
