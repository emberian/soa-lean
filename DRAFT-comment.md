<!-- Draft reply in the thread under Stuart's comment ZazvD9KPXahuZQuGC ("Still lacking: a useful
     full formalisation"), also touching Vanessa Kosoy's question (xu8XebnqwRdeTjjaF). Not posted.
     Third rewrite, 2026-11-30, after two referee passes; pending a third. -->

On a full formalisation: here is an attempt, machine-checked in Lean 4 + Mathlib:
https://github.com/emberian/soa-lean (theorem statements only, proofs omitted: `STATEMENTS.md`).
It confirms SOA's consistency. It also locates fairly exactly where the halfer/thirder split
can and can't come from inside P_L, and it turns up one place where §1.8's "the ordering of
information shouldn't matter" fails.

Split each program that outputs an observer's stream into a world part, a **bridge** (code that
picks whose stream to output, or halts) and that observer's life. For computable pieces, the
composite is a monotone machine whose semimeasure is exactly that world/bridge/life mixture,
and every universal machine dominates it.

1. **Bridges that don't read the stream.** Take a life that doesn't depend on the rest of the
   world. For any history only the room-A Beauty (or the Amsterdam child) could have, the life
   history cancels: P(H|h) is fixed by the bridge. So within one such bridge, Figures 1–3 get
   the same answer, and validation order can't move it. §1.6.1's numbers are a census bridge
   (pick among the subjects who exist: 1/2); §1.7.1's are a slot bridge (name the room or city,
   halt if it's empty: 1/3). On Vanessa's question: with stream-blind bridges, nothing in the
   narrative selects one over the other. The split is a per-problem choice of bridge, which in
   your account the validated model makes. That moves the question to what in P_L makes that
   choice.

2. **Bridges that read the stream are where history can enter.** A bridge can pick "uniformly
   among observers whose stream passes a test", which is exactly SSA over those observers. Price
   each test by 2^{-K} on a universal machine. (Kolmogorov complexity is built in the repo:
   invariance, K(f x) ≤ K(x) + c for computable f, and Kraft.) Then the ordering of information
   matters:
   - **Room label early (§1.8):** the test "my first observation is the room-A plaque" has a
     fixed, small cost and matches only one copy. A test matching both copies has to encode
     the shared content, so by Kraft it gets arbitrarily light as that content gets complex.
     For all but finitely many contents the answer is below any bound above 1/3: thirder-leaning.
   - **Room label late (§1.6):** every test that matches exactly one copy must encode the
     shared content (proved for our test language). Against the shared-prefix test, the answer
     stays a fixed amount above 1/3.

   So in this model, early distinguishing information pushes towards thirder and late
   information doesn't. That fits your Sailor's Child intuition, but it cuts against §1.8's
   claim that Figure 3 should match Figure 1. Your condition 4 (a low-complexity f taking h_A to
   h_B) is exactly the price comparison at stake. It holds relative to the full-history test,
   but not once the cheap label test is in the mixture.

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
dominates; I haven't shown P_L *is* such a mixture. And in point 2, upper bounds on K are
proved, while the test language is ours. Prior art you may want: Markus Müller, "Law without
law", *Quantum* 4, 301 (2020), which takes a universal prior over observer-state histories as
fundamental.
