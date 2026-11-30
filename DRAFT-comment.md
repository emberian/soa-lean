<!-- DO NOT POST. An independent audit (2026-11-30) found that points 2 and 4 and the opening
     overstate the Lean: told vs untold Sailor's child are not separated in the model; "your rule
     as a theorem" misreads "could have been"; late_eq_early assumes equal pricing and is condition
     4 in disguise; universal_thirder_and_halfer is generic. Rewrite after the model fixes land. -->
<!-- Draft reply to Stuart's comment ZazvD9KPXahuZQuGC ("Still lacking: a useful full formalisation").
     Not posted. Revised 2026-11-30 after the content-addressed and information-criterion lanes. -->

On the "useful full formalisation": I think the full version turns out to be useful. Here is
one, machine-checked in Lean 4 + Mathlib: https://github.com/emberian/soa-lean (statements
only: `STATEMENTS.md`). The short version is that your informal rule has an exact formal
reading, your §1.8 answer survives, the three explanations offered for the split don't, and
there is one case where your rule, made precise, disagrees with your verdict. (Prior art you
may want: Markus Müller, "Law without law", *Quantum* 4, 301 (2020), takes a universal prior
over observer-state histories as fundamental.)

Split each program that outputs an observer's stream into a world part, a **bridge** (code
that chooses whose stream to output) and that observer's life.

1. **Bridges that don't read the stream.** Here the life history cancels exactly: for any
   history only the room-A Beauty (or the Amsterdam child) could have, under any history
   kernel, P(H|h) is fixed by the bridge's weights. So Figures 1–3 get identical answers, and
   validation order cannot be what drives the split. §1.6.1 is a census bridge (pick among
   the subjects who exist: 1/2), and §1.7.1 is a slot bridge (name the room or city, halt if
   empty: 1/3).

2. **Bridges that address observers by what they see.** "Pick uniformly among observers whose
   stream passes test φ" is *exactly* SSA with reference class {observers passing φ}. With φ
   = "shares my history so far", that is your informal rule, as a theorem. Here the history
   *does* move weight between bridges. And priced by their tests, early-label and late-label
   Beauty give the *same* posterior, so information order doesn't matter, which supports your
   §1.8 answer. What decides halfer vs thirder is whether some cheap test matches exactly the
   copies who share your content. The untold Sailor's child: no such test, so thirder. But
   once both children are told "your father is sailor #ID", that is a cheap test matching
   both, and the told child leans halfer. Your verdict for the told Sailor's child is thirder.

3. **The new §1.7.1 sentence.** Formalised as conditional independence of A/B from the agent
   given T, it holds for *both* the slot and the census bridge (given the coin, they have
   literally the same law), yet they give 1/3 and 1/2. What actually separates them is
   whether existence is informative about the coin.

4. **Universality doesn't settle it.** From scratch: monotone machines, an explicit universal
   machine, the invariance theorem, Solomonoff's convergence theorem (summed squared errors
   ≤ ln(1/c)/2), and lower semicomputability of M. For every universal machine there are
   universal machines whose P(heads | wake, room A) tends to 1/3, and others tending to 1/2
   (cf. Leike & Hutter 2015). The convergence theorem says the constant can't add up across
   many predictions, but a one-shot coin reveal can absorb all of it.

Also checked: your §3.1 footnote is exact for bridges that pay for the address (single
universe = multiverse = copied worlds); forgetful Beauty is 2/3 under stream death and 1/2
under merger, as you say; and your prefix-free P_L is literally M of a machine that is
universal among program machines (though no program-then-stream machine is universal for all
monotone machines).

The caveat that matters: "cheap test" means 2^{-K}, which nothing computes. So comparisons
between test costs are stated assumptions in the Lean, not theorems. That seems to me exactly
where the anthropic content of SOA now lives.
