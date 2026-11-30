<!-- DO NOT POST. Second referee pass (2026-11-30): point 2 strawmans the scoped
     sterile-girlfriend principle; "condition 4 as a theorem" fails against the cheap
     start-label test (early-label Beauty -> 1/3 for complex content); "any bijection" is false
     for unequal weights; program-class claim lacks an incubator instance. Rewrite pending
     lane D's early/late theorem. -->
<!-- Draft reply in the thread under Stuart's comment ZazvD9KPXahuZQuGC ("Still lacking: a useful
     full formalisation"), also answering Vanessa Kosoy's question (xu8XebnqwRdeTjjaF). Not posted.
     Rewritten 2026-11-30 after the audit fixes; pending a second referee pass. -->

On a full formalisation: here is an attempt, machine-checked in Lean 4 + Mathlib, built up from
Solomonoff's semimeasure itself: https://github.com/emberian/soa-lean (theorem statements only,
proofs omitted: `STATEMENTS.md`). I think it also gives a precise answer to Vanessa's question
of whether anything in the Sailor's Child narrative entails the thirder model.

Split each program that outputs an observer's stream into a world part, a **bridge** (code that
chooses whose stream to output, or halts) and that observer's life. For computable pieces, the
composite is a monotone machine whose semimeasure is exactly the world/bridge/life mixture, and
every universal machine dominates it.

1. **Bridges that don't read the stream.** For any history only the room-A Beauty (or the
   Amsterdam child) could have, under any life kernel that doesn't depend on the world, the
   life history cancels: P(H|h) is fixed by the bridge's weights. So within one such bridge,
   Figures 1–3 get the same answer. In these terms §1.6.1 is a census bridge (pick among the
   subjects who exist: 1/2), and §1.7.1 is a slot bridge (name the room or city, halt if
   empty: 1/3).

2. **Your sterile-girlfriend argument, as a principle.** "Replacing the other child by a
   non-observer doesn't change my probability" can be stated exactly. The slot bridge satisfies
   it, and the census bridge violates it. But applied to *every* history that only you can
   have, it forces 1/3, and that includes Beauty after she sees her room label. Keeping §1.6.1's
   halfer answer then needs an exception, and the exception that works is a counterpart map
   taking your history to the other agent's (your §1.8 condition 4). Without its complexity
   clause, such a map exists for the Sailor's children too (any bijection between the two lives
   does). So, to Vanessa's question: what separates the problems is not the narrative but the
   clause "f is of low Kolmogorov complexity in L". That is a property of the language.

3. **That clause, made precise.** A bridge can also pick "uniformly among observers whose
   stream passes test φ", which is exactly SSA over those observers. Price tests by 2^{-K}
   (Kolmogorov complexity on the universal machine, proved invariant and Kraft-bounded). For
   early-label Beauty, the test matching both copies is the single-copy test with the label
   dropped, so it provably costs at most a constant more. That gives a guaranteed halfer share,
   whatever the shared content: condition 4 as a theorem in that case. For the Sailor's
   children, the thirder answer needs the reverse: every test matching both lives costs more
   than describing one. That is a complexity *lower* bound, which is plausible but not
   provable. A question this raises: if both children are later told "your father is sailor
   #ID", a cheap test matches both of them. Would you then expect them to move towards 1/2?

4. **The §1.7.1 information sentence.** Given the coin, the slot and census bridges induce
   literally the same law, so no criterion on that law separates them. Read per problem
   (A/B = which agent in Beauty, port order in the Sailor's Child), your criterion does match
   your verdicts, but it classifies the world model rather than deriving it. It records which
   bridge has been chosen.

5. **Universality doesn't decide it.** For every universal machine (and also within the
   prefix-free program-then-stream class your P_L lives in), there are universal ones whose
   one-shot P(heads | wake, room A) tends to any target, including 1/3 and 1/2. This is generic
   (cf. Leike & Hutter 2015): universality doesn't constrain single predictions. By contrast,
   Solomonoff's convergence theorem (proved here: summed squared error ≤ ln(1/c)/2) bounds
   errors only in aggregate.

Also checked: §3.1's footnote holds exactly for bridges that pay for the address (that is the
footnote's assumption, made explicit); forgetful Beauty is 2/3 under stream death and 1/2 under
merger; your prefix-free P_L is literally M of a machine that is universal among program
machines (no program-then-stream machine can be universal for all monotone machines).

Prior art you may want: Markus Müller, "Law without law", *Quantum* 4, 301 (2020), which takes a
universal prior over observer-state histories as fundamental. The caveat throughout: test
costs are 2^{-K}. Upper bounds on K come from computable maps and are proved; lower bounds are
stated as assumptions.
