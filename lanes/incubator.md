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
