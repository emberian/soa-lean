# Lane N: Neal's full non-indexical conditioning (FNC)

File: SOA/FNC.lean (new, namespace `SOA.FNC`, imports `SOA.ContentAddressed`). No existing
file edited. Axioms driver: lanes/fnc-axioms.lean, output lanes/fnc-axioms.log.
Source read: source/neal/neal2006.txt §§2.2, 2.3, 3.1-3.4, 6 (opening); source/comments.md
(OMN hkwNiJDM48jAPG5ds, Armstrong mBmgxmfMTWsnLRbdZ).

## Model (Neal §2.3, §3.2)
- worlds `W`, measure `μ`; candidate observers `O` (Fintype); `S w : Finset O` = observers
  sharing my coarse history in `w`.
- fine detail: every observer's detail iid `ν` on `D` (`detailLaw μ ν = μ.prod (pi ν)`),
  my detail `x`, so `ε = ν{x}`.
- `someMatch S x = {(w,d) | ∃ o ∈ S w, d o = x}`; `fncPost μ ν S x E` = conditional
  probability of `E ×ˢ univ` given `someMatch` in `detailLaw`. This is Neal's definition
  verbatim ("conditioning only on the fact that someone in the universe with your memories
  exists").
- closed form `fncPostOf μ n p E = ∫_E (1-(1-p w)^{n w}) / ∫ (…)` (`fncPost_eq_fncPostOf`,
  from `pi_someMatch`: P(somebody in S matches) = 1-(1-ν{x})^|S|).

## Results (all green)
1. Definition and identity with ours: `fncPost_eq_existPost`: FNC = `ContentAddressed.existPost`
   on the population `detailPop S` whose world includes everybody's detail. `fncPostOf_one`,
   `fncPostOf_one_eq_existPost`, `fncPostOf_one_eq_post_firstTarget`: at ε = 1 (no detail
   randomness) FNC is existential conditioning = first-match bridge.
2. Convergence (OMN; Neal eq. 12): `tendsto_fncPostOf`: per-observer probability `t·e w`,
   `e ≤ 1` measurable, `0 < ∫ e·n < ∞`, `t → 0` along any countably generated filter with
   `t ≠ 0` eventually ⇒ FNC → `ssaSiaPost μ n e E = ∫_E e·n / ∫ e·n` (Neal's "SSA+SIA").
   `tendsto_fncPostOf_countPost` (e = 1, SIA by counting = `ContentAddressed.siaPost` by
   `countPost_matching`, rfl), `tendsto_fncPostOf_pow` (ε = ε₀^m, m → ∞: "more observations").
   Proof: `matchProb (t e) n = t · e Σ_{k<n}(1-te)^k`, cancel t, dominated convergence with
   bound e·n.
3. Inconsistency: on `detailPop awake` (Beauty), `existPost_beauty_coarse` = 1/2 on the
   coarse history `[]`; `existPost_beauty_detail_lt`: `< 1/2` after every observation `[x]`
   unless ν{x} = 1; `beauty_not_lawOfTotalProbability`: for every q with Σq = 1,
   Σ q x · post[x] ≠ post[] (hypothesis: no x has ν{x} = 1, i.e. some detail randomness).
   `beauty_predictive_mass`: Σ_x P(somebody has x) + ½Σν{x}² = 3/2;
   `one_lt_beauty_predictive_mass`: > 1. Precise sense: each FNC posterior is a genuine
   conditional probability; the events "somebody has x" overlap across x (tails worlds), so
   they are not a partition and FNC credences are not a martingale in the observation.
   Since FNC *is* existPost on the detailed world, our existential conditioning fails the
   same way.
4. Bridges: `tendsto_fncPostOf_post_predHalt`: ε → 0 limit = `post` of the halting bridge
   `predHalt P (startsWith h)` (SIA). `fncPostOf_eq_labelPost_addressBridge`: for histories
   only one observer can have, FNC = fixed-address bridge (General.addressBridge) exactly at
   every ε ∈ (0,1]. So FNC interpolates from the first-match bridge (ε = 1) to the
   address/halting bridge (ε → 0); in between (Beauty, 1/(3-ε)) it is neither.

Checks: `lake env lean SOA/FNC.lean` clean (no warnings); `lake build SOA.FNC` green;
`linter.all` clean except Mathlib-upstreaming linters (import counts, `grind` suggestions);
all 26 headline theorems `[propext, Classical.choice, Quot.sound]`.
Non-vacuity of `∀ x, ν{x} ≠ 1`: `uniform_bool_singleton_ne_one` + example
(`1 < Σ_x P(somebody has x)` for a fair binary detail; the value is 5/4).

Instances: Beauty `fncPostOf_beauty`/`fncPost_beauty`: P(H) = (3-ε)⁻¹ exactly;
`tendsto_fncPostOf_beauty` → 1/3 (uses the general theorem); `fncPostOf_beauty_one` = 1/2;
`fncPostOf_beauty_ne_third` (negative test: never 1/3 at ε > 0). Sailor's Child
`fncPost_sailor` = 1/3 for every ν, x with ν{x} ≠ 0; `fncPost_sailor_told` = 1/2. Two
`example`s: world-dependent rarity (e = 1 heads, 1/2 tails, limit 1/2), and ε₀ = 1/2 pow
version (limit 1/3).

## True / false in the sources
- Neal "FNC gives 1/3 for Beauty": true only as ε → 0; exact value 1/(3-ε), 1/2 at ε = 1.
  He says so in substance ("assumes the chance … is extremely small").
- Neal "Sailor's Child 1/3": true exactly, for every ε (only one child shares my history).
- Neal "FNC = SSA+SIA if the universe is not excessively huge": true as the limit theorem,
  with finite nonzero expected match count `∫ e·n`.
- OMN "converges to SIA as you condition on more observations": true under: detail iid
  across observers and independent of the world, finite nonzero ∫ n. Not proved: what
  happens with ∫ n = ∞ (Neal §6, §7.2 infinite universes).
- Armstrong/OMN "not a consistent probability / violates law of total probability": true,
  in the sense of items 3 above. Neal's own eq. (6) (conditioning on "HTT was recorded")
  is FNC at the coarse level, which he calls invalid: consistent with the non-martingale
  property (the answer depends on how much detail you condition on).
