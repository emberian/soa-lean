# Fable audit of SOA/Problems/ (R2), 2026-11-30: required changes

Check files: /private/tmp/claude-501/-Users-ember-dev-armstrong-soa/e31f4c22-b038-4b90-8e6a-f76eff75be53/scratchpad/fable-audit/r2/ (A_ForwardSlot.lean, B_Intrinsic.lean, C_StreamMixtureCopy.lean)

## 1. Leaf-only bridges (most destructive)
`Temporal.lean` `Bridge` weighs only maximal streams, and `Certain` is a property of the experiment, not the bridge, so "P(wake | Sunday) = 1 for every bridge" holds by construction. This excludes the forward slot program (follow Sunday Beauty to a slot, halt if empty; output `[sunday]`), which is the old "fixed address, halt on empty = SIA" once Sunday exists, and is allowed by Armstrong §2.4 option 1. Encoded as a childless `halt` stage in the heads world, plain `address` gives:
- Lewis experiment: Sunday θ, waking θ/(2−θ), after label θ. This satisfies CommonGround, SundayPP, E1 and E7, and equals countRule at all three histories. It contradicts `not_e7_cred`, `l1_cred`, `address_values`, `sundayPP_mix_iff` as stated.
- Duplication: 1/2, 1/3, 1/2 (told A). It contradicts `not_exists_bridge_eq_sia`, `cred_mon_eq_cred_sun`, `cred_sun_address`, `calibrated_mix_iff` as stated.
- Forgetful memory lineage: 1/2, 1/3, 1/2 (Wednesday). It contradicts `half_lt_cred_wed_of_calibrated` and the "no Sunday-calibrated counterpart" claim.
- Betting: that forgetful agent is `Betting.thirder .causal`, unbookable by `canonical_oneBody`. So `address_causal_bookable`, the `*_steady` lemmas, both tables and `thirder_not_steady`'s docstring hold only for the backward slot.
- What survives: the forward bridge gives waking probability 1 − θ/2 on Sunday, while Elga says Beauty is "already certain" she will be awakened. True statement: no stream semimeasure has Elga's/SIA's HEADS credences and Sunday-certainty of waking. "Sunday-calibrated ⇒ halfer" needs "and equal waking probability in both worlds".
- The earlier papers_DutchCheck claim and the README's "the slot stream theory gives 1/3 on Sunday" assume the same restriction and need the same qualifier.

## 2. `cred_intrinsic` is two rules under one name
`beautyIntrinsic` is constant (so its census is the plain census) and `sailorIntrinsic = location` by rfl; `cred_intrinsic` is rows of the table. The opposite assignment gives Beauty 1/3 and Sailor 1/2. Both children observe `[place r, setup]`; `rho_sailor_eq_rho_collapse` proves the 3-vs-4-world difference immaterial. Armstrong's Sailor has "very distinct experiences"; R2's Sailor is formally §1.8 Beauty. "Make-up" is not in the source. The Sculpture conclusion stands.

## 3. `l1_cred` restates `cred_append_singleton_of_certain`; its one substantive instance (waking) is finding 1. (L1) is fair as used in `lewis_argument`, `not_l1_of_e7`, `not_e1_of_l1`, `clash` (only `L1.waking`, Lewis's (L1)+(6)); it is not fair to say "for a stream theory Lewis's premise is a theorem".

## 4. `countRule` = `Temporal.sia` at all three histories; "Elga = body lineage + counting" is SIA over stages (it does not transfer to duplication). "Lewis = census" is fair (unique up to scale among leaf bridges meeting common ground, (5), (L1)). "It is not a bridge" is wrong (finding 1).

## 5. Wallets: `exists_book_iff`, `bookable_*_iff` and `canonical_oneBody` are sound. `selfish` and `average` are both ⟨1,1⟩ and the Sunday multiplier cancels, so there are two values (paid once or twice on tails). Collapse or justify the names.

## 6. Other definitional results to label: `not_forgettingIsDeath_body` (its witness is a Sunday difference from unnormalised `address`; the content is `wednesday_body_ne_death`); `ForgettingIsDeath` amounts to "the rule does not read `body`"; `e1Proviso` is vacuous under common ground ("the disagreement is exactly whether (E1) needs the proviso" overreads); `oneBody_waking`/`selfish_waking` decorate constants.

## 7. Temporal collapses remaining: non-maximal streams; one-shot worlds; one parent per stage; horizon leaf = death leaf; bridges carry no Kraft bound (`address` total 3/2 in duplication, so `isSemimeasure_rho` applies to census only).

## Verdicts
- Temporal.lean: small re-model, then commit. Let a bridge weigh every stage (or add explicit halting mass); make `Certain` relative to the bridge (no mass ends at h, none on other symbols). Existing theorems become the "sure to continue" case. Fix docstring :39-41.
- Duplication.lean: commit with corrections. Add "bridge is sure to wake" to `cred_mon_eq_cred_sun`, `calibrated_mix_iff`, `not_exists_bridge_eq_sia`; add the forward address bridge; drop "slot and mixtures are no longer admissible".
- Forgetful.lean: same qualifier on `half_lt_cred_wed_of_calibrated` and the changed-verdicts paragraph; replace the `not_forgettingIsDeath_body` witness with the Wednesday one; keep the rfl labels.
- BeautySailor.lean: needs re-modelling (children with different validation streams; the bridge's cost, i.e. the complexity of the map between histories, in the model). Until then delete `cred_intrinsic` and "one rule produces the split"; present `cred_sailor_descriptionCensus_comp` and `rho_sailor_eq_rho_collapse` as "the collapse persists".
- Betting.lean: keep the criterion and canonical results; restrict `*_steady`, the tables and `address_causal_bookable` to sure-to-wake bridges; state that the forward slot agent is `thirder` (causal-safe, evidential-booked in one wallet); collapse or justify the wallet names.
- ElgaLewis.lean: keep principles, both arguments, `clash`, jumps; restate `l1_cred`/`not_e7_cred` with the certainty hypothesis; say countRule is sia; fix `address_values`' "wrong P₋" and `sundayPP_mix_iff`'s docstring; soften the e1Proviso gloss.
- StreamMixture.lean: commit after rebuild; state scope (univ only, no posterior link).
- lanes/r2.md verdicts 1, 2 (second half), 4, 5 and its maximal-streams bullet need rewriting.
