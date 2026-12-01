# Lane E: validation cancels, asymmetric duplication

Files: SOA/Validation.lean, SOA/Duplication.lean (new; no existing file edited).
Checks: `lake build SOA.Validation SOA.Duplication` green; `linter.all` clean except the
Mathlib-upstreaming linters (import counts, "consider moving"); axioms in
lanes/validation-axioms.log (all `[propext, Classical.choice, Quot.sound]`), driver
lanes/validation-axioms.lean.

## Validation.lean (namespace SOA.General)
Worlds `X × V`, prior `μX.prod μV` (both `SFinite`; `μV` may be infinite), life
`K : V → O → H → ℝ≥0∞`, bridge `Bridge.liftEnv bX` (ignores `V`).
- `jointDep_prod_eq_of_factor`: Tonelli on rectangles `E ×ˢ F`, for a bridge with
  `b.sel (x, v) o = bX.sel x o * β v` (the precise factorisation needed; other observers'
  bridge weights unconstrained since their life weight is 0).
- `postDep_prod_eq_labelPost_of_factor`, `postDep_liftEnv_eq_labelPost`: headline.
- `postDep_liftEnv_univ_prod`: environment marginal = `bayesPost μV (K · o h)`.
- Instance: X = Bool fair coin, O = Bool, census bridge, V = ℝ with Lebesgue (improper),
  life 2 on [0,1], 1 on (1,2], 0 on magic worlds (Icc 0 2)ᶜ (`volume_magicWorlds = ∞`);
  `physicsLife_nonconst` (old constant-weight theorem does not apply);
  posterior on heads `(1+2⁻¹)⁻¹`, posterior of magic worlds 0.
- Negatives: `postDep_correlatedPrior_ne_labelPost` (correlated prior with fair marginals,
  `map_fst/snd_correlatedPrior`), `postDep_lifeOnCoin_ne_labelPost` (product prior, life
  depends on X). Both 2/3 vs 1/2.

## Duplication.lean
General (SOA.General): `cellPost`, `labelProb`, `preLabelPost`,
`post_eq_preLabelPost_of_shared`, `preLabelPost_eq_sum_cellPost`, `labelProb_mul_labelPost`,
`preLabelPost_eq_sum_labelProb_mul_labelPost` (law of total probability over label),
`sum_labelProb`.
Concrete (SOA.Duplication, reusing SOA.Coin/SOA.Side): census = `censusBridge occupants`,
slot = `addressBridge (· ∈ occupants ·) 1`. Cells census 1/2,1/4,1/4 (heads-B 0); slot 1/3
each. `post_{census,slot}_heads_of_{shared,exclusive}`: 1/2→2/3 and 1/3→1/2 for every
shared / A-exclusive history; `roomLife` instance. Martingale: `*_heads_eq_average`,
`census_average_values : 2⁻¹ = 3/4*(2/3) + 4⁻¹*0`, `slot_average_values : 3⁻¹ = 2/3*2⁻¹ + 3⁻¹*0`.

## Not done / caveats
- Measurability assumed as `AEMeasurable` of the `o`-components only.
- `ennreal_arith` is a local macro (toReal + norm_num) for ℝ≥0∞ numerals.
- `fairBool` is a second fair-coin measure alongside General's `uniform`; Bool has no
  existing fair measure in General.
