# Lane N (second quest): infinite universes

Files: SOA/Infinite.lean (new), SOA/DSIA.lean (new in the build tree: lane I's draft
lanes/DSIA-draft-from-laneI.lean copied verbatim, re-verified by me: builds, statements read,
no sorry; credit lane I for `simpson_uniform`, `dsiaPost_refine`, the anchor-ratio martingale
`sum_qObs_mul_anchorRatio` / `anchorRatio_uniform` / `anchorRatio_example` (4/3),
`simpson_tsum_*`, `not_summable_csia_divergent`, `dsiaPost_errors` (2/(3+ε²)) and the
trillion check). Axioms: lanes/infinite-axioms.lean -> lanes/infinite-axioms.log, all 41
headline names `[propext, Classical.choice, Quot.sound]`.
Sources read: Neal §6 opening, §7.2; post III (all); SOA post §3.1, §3.2.

## 1. FNC with infinite expected population (Neal §6, §7.2)
- `infinitePi_someMatch`: infinitely many iid candidates, ν{x} > 0 ⇒ P(∃ match) = 1 (exact,
  `Measure.infinitePi`). Neal §7.2 true.
- `matchProbE` (1 at ⊤); `tendsto_matchProbE`, `tendsto_fncPostOf_trunc`: every truncation
  `a k → n` (ℕ∞) gives the same limit `fncPostE`. FNC's infinite answer is
  truncation-independent.
- `fncPostE_top`: all worlds infinite ⇒ FNC = prior (Neal: "no effect"). `fnc_infiniteBeauty`:
  1/2 exactly and as the limit of (k, 2k) truncations (finite version: 1/(3-ε)).
- `fncPostE_ge`: an event with ≥ 1 candidate in each world keeps ≥ ε·prior. Neal §6
  ("preference for an infinite universe only very large, not infinite") true: the factor is
  at most 1/ε.
- `tendsto_fncPostOf_zero`: if ∫ n = ∞ (all worlds finite), the ε → 0 limit sends every
  hypothesis with finite ∫_E n to 0; instance `fncPostOf_fourPow_tendsto_zero` (Armstrong's
  4ⁿ/2⁻ⁿ). So the FNC → SIA convergence of SOA/FNC.lean really needs ∫ n < ∞.
- Neal's "ignore infinity" recommendation is a methodological choice, nothing to prove.

## 2. SIA and SSA in infinite worlds
- `tendsto_countPost_trunc_zero`: ∫ n = ∞ ⇒ along every truncation SIA loses every event of
  bounded truncated weight. `countPost_fourPowTrunc_tendsto_zero`: Armstrong's problem 1, no
  limit distribution. (I dropped an ℕ∞ `siaPostE` attempt: in ℝ≥0∞, ∞/∞ = 0 makes "SIA = 0"
  hold for every event, a junk-value artefact rather than a theorem.)
- Infinite Sleeping Beauty windows (`window a b`, `mem_window_eventually` exhaustion):
  `countPost_window` SIA heads = a/(2a+b); `ssaPost_window` SSA (ref. class Beauties, I am
  room 1 galaxy 0) heads = (a+b)/(2a+b); `countPost_window_scale` constant along the
  α(k+1), β(k+1) exhaustion; `window_answers_differ` (1/3, 2/5; 2/3, 3/5). Armstrong's
  problem 2 (no comparison of two countable infinities) made precise: the limit is fixed by
  the exhaustion, not the world.

## 3. D-SIA
- Definition (SOA/DSIA.lean, finite worlds, ℝ): weight p(w)/q_w², q_w² = Σ q_w(a)².
- "1/q_w² is finite even with infinitely many types": true (`simpson_tsum_pos`, lane I).
- "fixes infinite equal reweighting": true in the sense that D-SIA is defined once q_w is
  given, but q_w *is* the aggregation choice. `errorsQ_window`: Armstrong's "errors in one
  galaxy in a trillion" and "aggregate with a window over-weighting room 1" are the same input.
  `dsiaPost_errors_mem`: answers range over [1/2, 2/3] (2/3 iff galaxy pairing), versus SIA's
  (0, 1/2) for heads over windows. So D-SIA narrows but does not remove the
  aggregation dependence; Armstrong says the q_w encode structural assumptions, consistent.
- Modal control: `lintegral_dsiaW_le` (countable worlds, per-world finite type sets): total
  ≤ (Σ p)/λ². True.
- λ⋆q: `lamStar_sum`, `lamStar_mode_ge`, `lamStar_of_le`, `simpson_le_lamStar` ("from below":
  (λ⋆q)² ≥ q², nontrivial inequality, proved). `tendsto_dsiaPostC_lamStar`: converges to
  D-SIA when D-SIA is finite. `tendsto_dsiaPostC_lamStar_zero` + `dsia_fourPow`: when D-SIA
  diverges (Armstrong's example with uniform q, which he concedes), the approximations
  converge to nothing: every world → 0. So "any prior can be approximated from below by
  modally controlled priors" is true pointwise, but the approximating posteriors have no limit
  exactly when the original was ill-defined. That is not a fix of problem 1.
- Anchor martingale (lane I, re-verified): E[D] = 1 exactly, D ≢ 1.

## 4. SOA (post §3.2)
- `tjoint` (countably many observers). `tjoint_le`: Kraft (Σₒ sel ≤ 1) + lives ≤ 1 ⇒ weight
  ≤ prior: population cannot inflate a world. `tjoint_copied`: copies enter only via their
  lives (code-weighted average). `tjoint_copied_same`: one world = n copies = ℕ copies under
  any complete copy code (`tsum_halves`). `tjoint_copied_one_eq_top`: SIA's per-copy weight 1
  breaks Kraft, weight ∞.
- So Stuart's "totally indifferent to infinite vs finite populations unless this cashes out
  into an observation" was claimed true for Kraft bridges; the Fable audit refuted this (one shared Kraft code gives the infinite world 2/3, `sharedAddr_post`): complete per-world codes are census by construction. Remark: a Kraft
  bridge on an infinite world is a sub-probability q_w over observers, i.e. Armstrong's
  "mass SIA" with masses ≤ 1, without the 1/q_w² reweighting.
- Not formalised: "L never gives probability 0 to either" (a positivity property of P_L).
