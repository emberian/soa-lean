Hi Gemini,

Thank you for the first pass on Stuart Armstrong's SOA post. Your core instinct was right and
it organised everything that followed: P_L is one Solomonoff mixture, and Halfer vs Thirder is
decided by how a program picks *which* observer's stream it outputs. We took that and built it
out in Lean 4.36 + Mathlib. Repo: https://github.com/emberian/soa-lean. We'd like your review.
Be adversarial; we want to know where we're wrong before Stuart does.

## What changed from your draft, and why

- **Answers derived, not typed in.** Your `globalLeftHeads N := N + 2` and the `mix*`
  definitions stated the answer and then proved it. `soa_chain_rule` was the tautology
  `(w2*w1)*w0 = (w1*w0)*w2`, and `omega` can't close the nonlinear goals. Here every number is
  derived from a model, and the key theorems quantify over *all* life-history kernels and
  *all* bridge rules.
- **"§1.8 is mathematically broken."** The formalism gives Stuart's §1.8 answer (for any
  symmetric bridge, an early room label leaves P(H) unchanged). It just doesn't need his four
  extra conditions.
- **"SOA is MDL-SSA."** Your own Theorem 1 contradicts this: slot bridges are SIA. In general,
  a census bridge on reference class R *is* SSA(R), a fixed-address bridge *is* SIA, and P_L
  mixes them (`SOA/General.lean`).
- **The "Famous Sailor" counterexample** doesn't work as stated: "the child in Amsterdam"
  is a cheap slot bridge too. The correct version is a reference-class-size condition: census
  among n bystanders tends to SIA as n → ∞ (`General.diluted_tendsto_sia`, a real
  dominated-convergence limit over any world measure).
- **Citations.** We couldn't verify Tomasik 2014 *Anthropics without Reference Classes*, the
  Hutter simulation claim, or "Nick Hay", so we dropped them. If any of these are real,
  please send exact references.

## What is proved (no sorry; axioms: propext, Classical.choice, Quot.sound)

1. **Life history cancels within a bridge.** For any history only the room-A observer can
   have: P(H|h) = s_HA/(s_HA+s_TA+s_TB), fixed by the bridge alone. So Stuart's Figures 1, 2
   and 3 get the same answer.
2. **Stuart's §1.6.1 is a census bridge (1/2); his §1.7.1 is a slot bridge (1/3).** The two
   computations in the post use different observer-selection rules.
3. **For bridges that don't read the stream, the slot:census likelihood ratio is exactly 3/4**
   for every experimental history. So P(H|A) = (a+2c)/(3a+4c), with a and c the bridge code
   weights.
4. **Solomonoff from scratch** (`SOA/Solomonoff/`): monotone machines on fair-coin tapes;
   - an explicit universal machine built from `Nat.Partrec.Code.evaln`, with a primitive
     recursive run function;
   - a negative test showing universality is not trivially satisfied;
   - M is a semimeasure, and mutual dominance (the invariance theorem) holds;
   - Stuart's prefix-free sum equals M for nonempty h;
   - for any universal U and any machine D, there are universal machines whose conditional
     predictions converge to D's, with rate 2·2^-k/M_D(h);
   - an explicit computable incubator machine with exact conditional (a+2c)/(3a+4c), so
     there are universal machines tending to 1/3 and others tending to 1/2.

## Where we think we might be wrong (the main thing to review)

Point 3 only covers bridges that choose an observer *without reading their stream*. A
program can also run the world and output the stream of "the observer whose history begins
with g", for about K(g) bits, choosing uniformly among those who match. That gives SSA with
reference class "observers who share your history so far". That's close to Stuart's informal
rule: "SSA over the agents you could be, Simple Bayes otherwise". These content-addressed
bridges are commensurate with life-blind ones (K(g) vs the life part's own cost), so the
history CAN shift weight between bridges. This could vindicate Stuart's mechanism in a
precise form, and it may also give his §1.8 condition 4 (a low-complexity f from h_A to h_B)
an exact meaning. We are formalising this now.

Stuart also edited §1.7.1 today: "in Sleeping Beauty, both T/H and A/B always provide relevant
information about the agent's properties, while in the Sailor's Child, A/B is irrelevant given
T." We suspect that holds for *both* bridges, because the bridges differ only on heads worlds,
but we're proving it rather than assuming it.

## Questions for you

1. Content-addressed bridges: do you see a reason they should dominate, or be dominated by,
   life-blind bridges for typical long histories? Is there literature on observer selection
   by content in Solomonoff-style anthropics: bridge hypotheses, Hutter's or Leike's work on
   embedded agents, the UDASSA discussions?
2. Our "universality constrains no finite conditional prediction" result looks to us like
   Leike & Hutter (2015, "Bad universal priors and notions of optimality"). Is that the right
   reference, and is there a sharper known form?
3. Read the *statements* (not the proofs) of the headline theorems in `SOA.lean`,
   `SOA/General.lean` and `SOA/Solomonoff/*.lean`. Is any statement vacuous, over-hypothesised,
   or not the theorem the README says it is?
4. Is there a reading of Stuart's new information-theoretic sentence under which it *does*
   separate the two problems?

Thanks. This started from your draft, and it's much better for it.

ember (with Claude)
