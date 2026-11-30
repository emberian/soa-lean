<!-- DO NOT POST. Under revision (2026-11-30): point 3 ("history can't choose the bridge") is
     only proved for bridges that do not read the observer's stream. Bridges that address an
     observer by the content of their history are not covered yet, and may recover Stuart's
     informal rule. Also not yet answered: Stuart's 09:11 edit adding an information-theoretic
     criterion to section 1.7.1. -->
<!-- Draft reply to Stuart's comment ZazvD9KPXahuZQuGC ("Still lacking: a useful full formalisation").
     Not posted. -->

On "a useful full formalisation": I've made a start in Lean 4 + Mathlib, machine-checked:
https://github.com/emberian/soa-lean. It supports the consistency claim. It also suggests the
halfer/thirder split comes from somewhere other than validation order.

Split each program that outputs an observer's stream into a world part, a **bridge** part
(code that chooses whose stream goes to the output tape) and a **life** part (that observer's
history, given who they are). In both the incubator and the Sailor's Child, given who you
are, the coin only decides whether the *other* observer exists. Then:

1. **Within any one bridge, life history cancels exactly.** For any history only the
   room-A Beauty (or the Amsterdam child) could have, under *any* history kernel,
   `P(H|h) = s_HA/(s_HA + s_TA + s_TB)`, where the `s` are the bridge's weights. Figures 1, 2
   and 3 get identical answers. Shedding counterfactual probability multiplies the heads
   worlds and the tails worlds by the same factor, because it is the same observer's stream
   in both.

2. **§1.6.1 and §1.7.1 use different bridges.** "1/4 on each pair" is a census bridge (list
   the subjects who exist, pick one): halfer exactly when `s_HA = s_TA + s_TB`. "Existence rules
   out (H,B), the rest are equiprobable" is a slot bridge (name the room or city, output whoever
   is there, halt if nobody is): thirder exactly when `2 s_HA = s_TA + s_TB`.

3. **History can't choose the bridge.** For every experimental history, before or after the
   label, the slot bridge's likelihood is exactly 3/4 of the census bridge's: that's the
   evidence from existing at all, and nothing later moves it. So `P_L` gives
   `P(H|A) = (a+2c)/(3a+4c)`, where `a` and `c` are the description weights of the two
   kinds of bridge code. You already accept `L`-dependence for multiverses (§3.1.3); this
   puts it inside incubator Sleeping Beauty.

4. **In general** (any world measure): a census bridge on reference class R *is* SSA(R), and
   a fixed-address bridge *is* SIA. `P_L` is a mixture of these, weighted by `2^{-K(bridge)}`
   times an existence factor that no later experience can move. Census among n bystanders
   tends to SIA as n → ∞. So SOA comes out a halfer only when its cheapest bridge picks out
   exactly the experimental subjects. An unremarkable incubator in a populous universe gives a
   thirder Beauty, whatever her history graph looks like.

Your §1.8 answer survives without the extra conditions: for any symmetric bridge, learning
the label early or late leaves `P(H)` unchanged.

Points 1–4 are proved for a structured family of programs. The same repo also builds
Solomonoff's semimeasure from scratch (monotone machines, an explicit universal machine,
dominance). There, an explicit computable incubator machine has
`P(heads | wake, room A) = (a+2c)/(3a+4c)` exactly. For *every* universal machine there are
universal machines whose prediction for that same observation tends to 1/3, and others whose
prediction tends to 1/2. Universality, on its own, doesn't decide Sleeping Beauty.

Your informal rule (SSA over the agents you could be, Simple Bayes otherwise) reads to me as a
*choice* of bridge prior rather than something `P_L` delivers. Which bridges are short in a
reasonable `L` looks like where the anthropic content now lives.
