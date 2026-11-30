# lane D (incubator) notes

Status: DONE. `lake env lean SOA/Solomonoff/Incubator.lean` green, no sorry/axiom/native_decide.
Imports `SOA.Solomonoff.LDependence` (lane C, built) and `SOA` (toy model, for `labelPost`/`mix`).
NB: if the root `SOA.lean` ever imports `SOA.Solomonoff.Incubator`, that is an import cycle;
then move `cond_eq_labelPost` or split the toy model out of `SOA.lean`.

## Machine
`incubatorWith life j m k`: first j+3 bits = coin, aux, j bridge bits (little-endian number x),
index bit. x < m slot, m ≤ x < m+k census, else nothing. Slot halts (empty output) on an empty
room; census ignores the index bit on heads. `incubator = incubatorWith lateReveal`
([wake, label, reveal]); `incubatorEarly = incubatorWith earlyReveal` ([wake, reveal, label]).
Obs = ℕ: wake 0, labelA 1, labelB 2, heads 3, tails 4. mono and comp (Primrec) proved.

## Key lemma
`inc_M`: for h ≠ [], m+k ≤ 2^j, M (incubatorWith life j m k) h =
Σ c s i, m·[h <+: slotOut life c s i]·2⁻¹^(j+3) + k·[h <+: censusOut life c s i]·2⁻¹^(j+3).

## Headlines (a = m/2^j, c = k/2^j, all ℝ≥0∞, hyp m + k ≤ 2^j)
- cond_labelA_heads / cond_labelB_heads: = (a+2c)/(3a+4c)
- preLabel_heads: (M[wake,A,heads] + M[wake,B,heads]) / M[wake] = same
- cond_early_heads: cond (incubatorEarly) [wake] [heads] = same
- cond_wake_heads_late: cond (incubator) [wake] [heads] = 0 (heads is never the 2nd symbol there)
- cond_slot (k=0, 0<m): 3⁻¹ ; cond_census (m=0, 0<k): 2⁻¹
- cond_eq_labelPost (0<m+k): = ENNReal.ofReal (labelPost (mix (m/2^j) (k/2^j) slot census))
- universal_incubator, universal_thirder_and_halfer (uses C's universal_cond_unconstrained)
All: [propext, Classical.choice, Quot.sound].

## Dedup TODO
inc_coin_singleton = Measure.coin_singleton; inc_cyl ~ Measure.tapeMeasure_take_eq (mine is on
Fin K → Bool windows); inc_window_sum is a finite-window sum formula, not in Measure.lean.
Only warning: deprecated PMF.bernoulli, forced by frozen Basic.lean's `coin`.

## Quest 2: content-addressed / predicate bridges (SOA/ContentAddressed.lean)
Green; all headlines [propext, Classical.choice, Quot.sound]. Imports SOA.General only.
General: post_censusBridge (census on R = SSA(R), any history), post_predCensus (predicate
census = SSA over select φ), post_predHalt / post_haltTarget (halting = SIA when every
continuation of h satisfies φ), post_firstTarget_self (first match at h = g = existential),
post_censusMix (posterior = Σ a_i ∫_E ssaWeight_i / Σ a_i evidence_i(h)).
Four-world (uniform prior on (heads?, heads-room A?), 2 places + n bystanders):
- late label: shared target 1/2, full target 1/3, mix (w0+wA)/(2w0+3wA), pre-label
  (2w0+wA+wB)/(4w0+3wA+3wB), equal iff... proved equal when wA=wB; evidence shared:full
  4/3 before label, 2/3 after (history moves bridge weights by factor 2).
- early label / untold Sailor: null target (n+2)/(3n+4), own place 1/3 (also halting), orbit
  {h_A, f h_A} 1/2; single a + orbit b: (a+b)/(3a+2b); ≤ 2/5 IF b ≤ a (conditional only:
  tests are priced by their own description, and the pair test need not be dearer);
  likelihoods 3/4 vs 1/2.
- order invariance (late_eq_early): early-label with label-blind pair test restIsShared,
  earlyBeauty_mix = (wP+wA)/(2wP+3wA) = lateBeauty_mix with w_shared = w_pair.
- told Sailor: predicate "told" 1/2; mix with single (a+c)/(3a+2c).
Not proved (hypotheses on weights only): any relation between weights and K; H1's
"pays twice" heuristic.

## Corrected verdict (after root review)
Earlier draft said early-label Beauty is never a halfer and that information order matters;
that relied on b ≤ a, which is unjustified when bridges are priced by their tests. Correct
statement: predicate-bridge SOA is a halfer to the extent a cheap test matches exactly the copies
sharing your non-indexical content. Order of information is irrelevant at equal test prices
(late_eq_early). Untold Sailor: no cheap pair test + null prefix diluted -> thirder-leaning.
Told Sailor: cheap pair test "told" -> halfer-leaning, diverging from Stuart's verdict.

## Round 3 (referee audit)
- Sailor's children now have distinct lives: sailorLife r = [room r, childhood r, validate],
  toldLife r = [room r, childhood r, told, validate]; earlyLife is early-label Beauty only.
- sailor_rest_not_pair: no label-blind rest test matches both untold lives. sailor_rest 1/3,
  sailor_null (n+2)/(3n+4), sailor_pair_mix (a+b)/(3a+2b) for any both-matching test.
- Pricing with lane B's KU: Test codes (start/rest/both/told), testWeight U t = 2^{-KU U t};
  testWeight_rest_ge (∃ c uniform, 2^{-c} w(start g) ≤ w(rest g.tail), via KU_map_le on
  dropLabel); testWeight_finite (Kraft); earlyBeauty_priced ((1+2^{-c})/(3+2·2^{-c}) ≤ P);
  told_priced (δ·w(single) ≤ w(told) ⇒ (1+δ)/(3+2δ) ≤ P); untold_priced (hypothesis hpair:
  w(t) ≤ ε w(single) for a both-matching t ⇒ P ≤ (1+ε)/(3+2ε)). hpair is a lower bound on K,
  not available; it is the only hypothesis separating told from untold.
- Docs: post_censusTarget restored; prefix reading ≠ Stuart's rule; late_eq_early assumes equal
  pricing = condition 4.

## Round 4 (referee S3)
earlyC c r = room r :: c; lateC d r = validate :: d ++ [room r]. post_two_tests (general
single+pair formula (a+b)/(3a+2b)); earlyC_mix (label test W + rest c b); earlyC_thirder (for
δ>0 all but finitely many c give P ≤ (1+δ)/(3+2δ)); lateC_single_determines (every Test
matching exactly one late copy has d among its candidates; told token can't); lateC_single_finite
(Kraft); lateC_pair_ge / lateC_single_le (KU transfers); lateC_priced (∃ c uniform lower bound
(1+2^-c)/(3+2·2^-c) for all d). Verdict: info order matters under complexity pricing.
Scope gap: lateC_priced uses the full-history single test only; other single forms only finite.

## Root note (third referee pass)
The "information order matters" verdict above is withdrawn: it depends on which tests enter each mixture. `both [room A] [room B]` (in our language) keeps early-label Beauty bounded away from 1/3; a cheap "last observation is plaque A" test (outside our language) makes late-label behave like early-label. See the module Verdict.
