import SOA.Bell.Behaviour
import SOA.Solomonoff.Prefix.MutualInformation
import SOA.Solomonoff.Prefix.ConditionalCoding

/-!
# Measurement dependence as algorithmic information

An individual-sequence version of `SOA.Bell.SettingInformation`. Run the CHSH game `n` times.
A local deterministic account of the run assigns to round `i` a hidden state `λᵢ`, a response
pattern `(a₀, a₁, b₀, b₁)` (Fine's sixteen deterministic local strategies), and the outcomes are
`aᵢ = λᵢ(xᵢ)`, `bᵢ = λᵢ(yᵢ)`. A round is won when `aᵢ ⊕ bᵢ = xᵢ ∧ yᵢ`; whatever `λᵢ` is, at most
three of the four settings win (`card_wins_le_three`). Let `W` be the number of rounds won and
`Lo = n - W` the number lost.

**Theorem** (`condK_le`). For an optimal conditional prefix machine and integers `u ≥ v ≥ 1`
there is a constant `c` such that for every hidden sequence `λ`, every `k`, and every settings
sequence `s` of the same length `n`,

  `K(s | λ, k) ≤ n log₂ (3u + v) - W log₂ u - Lo log₂ v + c`.

With `k = K(λ)` this bounds Gács's `I(λ* : s) = K(s) - K(s | λ, K(λ))` from below
(**`infoAbout_ge`**): a hidden-variable sequence that lets a local model win `W` of `n` rounds on
settings `s` must carry at least `K(s) - n log₂(3u+v) + W log₂ u + Lo log₂ v - c` bits of
algorithmic information about `s`. For algorithmically random settings (`K(s) ≥ 2n - d`) and
`t = u/v`, the per-round rate is `(W/n) log₂ t - log₂ ((3t+1)/4)`, whose supremum over `t` is the
binary relative entropy `D(W/n ‖ 3/4)` in bits: exactly the Shannon cost of
`SOA.Bell.SettingInformation.isLeast_settingInfo` (Hall–Branciard 2020, eq. (29)), now for a
single run and with no probability model of the settings at all. `infoAbout_ge` holds for any
prefix machines `V, V'`; it is a statement about Gács's `I(λ* : s)` when they are optimal.

The proof: `μ(s | λ) = ∏ᵢ (u if round i is won else v)/(3u+v)` is a computable conditional
semimeasure (`tsum_tilt_le_one`, which is where locality enters), so the conditional coding
theorem (`CondPrefixMachine.Optimal.le_twoPowNeg_K`) applies.

## Main results

* `card_wins_le_three`: a local deterministic strategy wins at most three of the four settings.
* `tilt`, `tsum_tilt_le_one`, `lowerSemicomputable_tilt`: the tilted conditional semimeasure.
* **`condK_le`**: the conditional complexity bound.
* **`infoAbout_ge`**: the algorithmic-information lower bound.
* `copycat_wins`: non-vacuity: for every settings sequence there is a hidden sequence (each `λᵢ`
  chosen among the strategies winning at `sᵢ`) winning every round.

## Fidelity

* The brief asked whether "a measurement-dependent λ must carry I(λ : settings) bits" could be
  made a theorem. What is proved: the hidden-variable *sequence* of a local deterministic model
  of an individual run carries algorithmic information about the *settings sequence* at least
  `K(s) - n log₂(3u+v) + W log₂ u + Lo log₂ v - c`, for every `u ≥ v ≥ 1`. It is informative
  exactly when `s` is close to incompressible and `W/n > 3/4`. Assumed: per-round local
  determinism (stochastic local models reduce to it by fixing their realised local randomness).
  Not assumed: anything about how `s` or `λ` were generated.
* What is not proved, and why: the "environment" form ("settings computed from high-complexity
  environment bits") is a special case of the hypothesis `K(s) ≥ 2n - d` only if the computation
  preserves complexity, which needs its own argument; it is not formalised. The rate `D(W/n‖3/4)`
  is reached only as a supremum over rational `t = u/v`; the theorem is stated for each `(u, v)`.
* Negative test (where locality enters): `card_wins_le_three` is false for the PR box, which wins
  all four settings (`prBox_wins_all`). With it the row sums of `μ` would be `4u/(3u+v) > 1` and the
  coding theorem would not apply; indeed no bound of this form can hold for nonlocal rounds,
  since a fixed PR box wins every round with a constant hidden sequence.
* Non-vacuity: `copycat_wins` (every round won, so the bound reads
  `K(s | λ, k) ≤ n log₂((3u+v)/u) + c`, which tends to `n log₂ 3` as `u/v → ∞`: given a winning
  strategy, one of three settings remains).

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness* (`source/w3/gacs-ait-notes.pdf`),
  formula (1.6.13) and §3.1 (via `SOA.Solomonoff.Prefix.ConditionalCoding` and
  `SOA.Solomonoff.Prefix.MutualInformation`).
* A. Fine, Phys. Rev. Lett. 48 (1982) 291–295 (deterministic local strategies as response
  patterns).
* M. J. W. Hall, Phys. Rev. A 84 (2011) 022102, arXiv:1102.4467, §VI.D (the Shannon value
  `≈ 0.0463` bits per CHSH round at the Tsirelson winning rate, matched by `D(q ‖ 3/4)`).
* M. J. W. Hall, C. Branciard, Phys. Rev. A 102 (2020) 052228, arXiv:2007.11903, §III.A (the
  Shannon optimum `D(q ‖ 3/4)` that this file transfers to individual runs).
-/

namespace SOA.Bell

open SOA.Solomonoff
open scoped ENNReal

/-- A deterministic local strategy `(a₀, a₁, b₀, b₁)`. -/
abbrev Strategy := Bool × Bool × Bool × Bool

/-- A pair of settings `(x, y)`. -/
abbrev Setting := Bool × Bool

/-- Whether strategy `l` wins the CHSH game at settings `s`: `a ⊕ b = x ∧ y`. -/
def wins (l : Strategy) (s : Setting) : Bool :=
  (pick s.1 l.1 l.2.1 ^^ pick s.2 l.2.2.1 l.2.2.2) == (s.1 && s.2)

/-- **A local deterministic strategy wins at most three of the four settings.** -/
theorem card_wins_le_three (l : Strategy) :
    (Finset.univ.filter fun s => wins l s = true).card ≤ 3 := by
  revert l; decide

/-- Negative test: the PR box (`a ⊕ b = x ∧ y` by fiat) wins all four settings, so the
three-of-four bound is exactly locality. -/
theorem prBox_wins_all (x y : Bool) :
    ∑ a, ∑ b, (if (a ^^ b) = (x && y) then prBox x y a b else 0) = 1 := by
  cases x <;> cases y <;> norm_num [prBox]

/-- The per-round tilt numerator: `u` if the round is won, `v` if lost. -/
def roundWt (u v : ℕ) (l : Strategy) (s : Setting) : ℕ := if wins l s then u else v

lemma sum_roundWt_le {u v : ℕ} (huv : v ≤ u) (l : Strategy) : ∑ s, roundWt u v l s ≤ 3 * u + v := by
  rcases l with ⟨a₀, a₁, b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    simp [roundWt, wins, pick, Fintype.sum_prod_type] <;> omega

/-- The tilted conditional semimeasure `μ(s | λ) = ∏ᵢ roundWt(λᵢ, sᵢ) / (3u + v)`, zero unless
the lengths agree. -/
noncomputable def tilt (u v : ℕ) : List Strategy → List Setting → ℝ≥0∞
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | l :: L, s :: S => (roundWt u v l s : ℝ≥0∞) / (3 * u + v : ℕ) * tilt u v L S

/-- **The tilt is a conditional semimeasure** (here locality enters, through
`card_wins_le_three`). -/
theorem tsum_tilt_le_one {u v : ℕ} (hv : 1 ≤ v) (huv : v ≤ u) (L : List Strategy) :
    ∑' S, tilt u v L S ≤ 1 := by
  induction L with
  | nil =>
    have : (fun S => tilt u v [] S) = fun S => if S = [] then 1 else 0 := by
      funext S; cases S <;> simp [tilt]
    rw [this, tsum_ite_eq]
  | cons l L ih =>
    have hinj : Function.Injective fun p : Setting × List Setting => p.1 :: p.2 :=
      fun p q h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    have hsupp : Function.support (tilt u v (l :: L)) ⊆
        Set.range fun p : Setting × List Setting => p.1 :: p.2 := by
      intro S hS
      cases S with
      | nil => exact absurd rfl hS
      | cons s S => exact ⟨(s, S), rfl⟩
    rw [← hinj.tsum_eq hsupp,
      tsum_prod (f := fun (s : Setting) (S : List Setting) => tilt u v (l :: L) (s :: S))]
    simp only [tilt, ENNReal.tsum_mul_left, tsum_fintype]
    have hc : ((3 * u + v : ℕ) : ℝ≥0∞) ≠ 0 := by norm_cast; omega
    calc ∑ s, (roundWt u v l s : ℝ≥0∞) / (3 * u + v : ℕ) * ∑' S, tilt u v L S
        ≤ ∑ s, (roundWt u v l s : ℝ≥0∞) / (3 * u + v : ℕ) * 1 :=
          Finset.sum_le_sum fun s _ => by gcongr
      _ = (∑ s, roundWt u v l s : ℕ) / (3 * u + v : ℕ) := by
          simp only [mul_one, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
      _ ≤ 1 := by
          rw [ENNReal.div_le_iff hc (ENNReal.natCast_ne_top _), one_mul]
          exact_mod_cast sum_roundWt_le huv l

/-! ### Computability -/

/-- The weight of a round given an optional setting (`0` when the settings run out). -/
def roundWtOpt (u v : ℕ) (p : Strategy × Option Setting) : ℕ :=
  match p.2 with
  | none => 0
  | some s => roundWt u v p.1 s

/-- One step of the left fold computing `(numerator, denominator, remaining settings)`. -/
def tiltStep (u v : ℕ) (st : ℕ × ℕ × List Setting) (l : Strategy) : ℕ × ℕ × List Setting :=
  (st.1 * roundWtOpt u v (l, st.2.2.head?), st.2.1 * (3 * u + v), st.2.2.tail)

/-- Numerator of the tilt along a hidden sequence (`0` if the settings run out). -/
def tiltNum (u v : ℕ) : List Strategy → List Setting → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | l :: L, s :: S => roundWt u v l s * tiltNum u v L S

/-- The settings left over after the hidden sequence is used up. -/
def tiltRest : List Strategy → List Setting → List Setting
  | [], S => S
  | _ :: _, [] => []
  | _ :: L, _ :: S => tiltRest L S

lemma tiltRest_nil (L : List Strategy) : tiltRest L [] = [] := by
  cases L <;> rfl

lemma foldl_tiltStep (u v : ℕ) (L : List Strategy) (a d : ℕ) (S : List Setting) :
    L.foldl (tiltStep u v) (a, d, S) =
      (a * tiltNum u v L S, d * (3 * u + v) ^ L.length, tiltRest L S) := by
  induction L generalizing a d S with
  | nil => simp [tiltNum, tiltRest]
  | cons l L ih =>
    cases S with
    | nil =>
      simp only [List.foldl_cons, tiltStep, List.head?_nil, roundWtOpt, mul_zero, List.tail_nil]
      rw [ih]
      simp [tiltNum, tiltRest_nil, pow_succ]
      ring
    | cons s S =>
      simp only [List.foldl_cons, tiltStep, List.head?_cons, roundWtOpt, List.tail_cons]
      rw [ih]
      simp only [tiltNum, tiltRest, List.length_cons, pow_succ]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring

/-- The computable rational form `(numerator, denominator)` of the tilt. -/
def tiltPair (u v : ℕ) (p : List Strategy × List Setting) : ℕ × ℕ :=
  let r := p.1.foldl (tiltStep u v) (1, 1, p.2)
  (r.1 * (1 - r.2.2.length), r.2.1)

lemma tilt_eq_tiltPair {u v : ℕ} (hv : 1 ≤ v) (L : List Strategy) (S : List Setting) :
    tilt u v L S = ((tiltPair u v (L, S)).1 : ℝ≥0∞) / (tiltPair u v (L, S)).2 := by
  simp only [tiltPair, foldl_tiltStep, one_mul]
  induction L generalizing S with
  | nil =>
    cases S with
    | nil => simp [tilt, tiltNum, tiltRest]
    | cons s S => simp [tilt, tiltNum, tiltRest]
  | cons l L ih =>
    cases S with
    | nil => simp [tilt, tiltNum, tiltRest]
    | cons s S =>
      simp only [tilt, tiltNum, tiltRest, List.length_cons, ih S]
      have hc : ((3 * u + v : ℕ) : ℝ≥0∞) ≠ 0 := by norm_cast; omega
      rw [pow_succ', mul_assoc (roundWt u v l s), Nat.cast_mul (roundWt u v l s),
        Nat.cast_mul (3 * u + v),
        ENNReal.mul_div_mul_comm (Or.inl hc) (Or.inl (ENNReal.natCast_ne_top _))]

theorem primrec_tiltPair (u v : ℕ) : Primrec (tiltPair u v) := by
  have hstep : Primrec₂ fun (_ : List Strategy × List Setting)
      (q : (ℕ × ℕ × List Setting) × Strategy) => tiltStep u v q.1 q.2 := by
    show Primrec fun z : (List Strategy × List Setting) × (ℕ × ℕ × List Setting) × Strategy =>
      tiltStep u v z.2.1 z.2.2
    have hst : Primrec fun z : (List Strategy × List Setting) × (ℕ × ℕ × List Setting) × Strategy =>
        z.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun z : (List Strategy × List Setting) × (ℕ × ℕ × List Setting) × Strategy =>
        z.2.2 := Primrec.snd.comp Primrec.snd
    have hrest := Primrec.snd.comp (Primrec.snd.comp hst)
    exact (Primrec.pair
      (Primrec.nat_mul.comp (Primrec.fst.comp hst)
        ((Primrec.dom_finite (roundWtOpt u v)).comp
          (Primrec.pair hl (Primrec.list_head?.comp hrest))))
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hst))
        (Primrec.const (3 * u + v))) (Primrec.list_tail.comp hrest))).of_eq fun z => rfl
  have hfold : Primrec fun p : List Strategy × List Setting =>
      p.1.foldl (fun st l => tiltStep u v st l) (1, 1, p.2) :=
    Primrec.list_foldl Primrec.fst
      (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 1) Primrec.snd)) hstep
  exact Primrec.pair
    (Primrec.nat_mul.comp (Primrec.fst.comp hfold)
      (Primrec.nat_sub.comp (Primrec.const 1)
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))))
    (Primrec.fst.comp (Primrec.snd.comp hfold))

/-- The tilt, as a conditional semimeasure with conditions `(λ, k)`, is lower semicomputable. -/
theorem lowerSemicomputable_tilt {u v : ℕ} (hv : 1 ≤ v) :
    LowerSemicomputable fun p : (List Strategy × ℕ) × List Setting => tilt u v p.1.1 p.2 := by
  have hc : Computable fun p : (List Strategy × ℕ) × List Setting => tiltPair u v (p.1.1, p.2) :=
    ((primrec_tiltPair u v).comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to_comp
  have e : (fun p : (List Strategy × ℕ) × List Setting => tilt u v p.1.1 p.2) =
      fun p => ((tiltPair u v (p.1.1, p.2)).1 : ℝ≥0∞) / (tiltPair u v (p.1.1, p.2)).2 :=
    funext fun p => tilt_eq_tiltPair hv _ _
  rw [e]
  exact LowerSemicomputable.of_computable hc

/-! ### The complexity bound -/

/-- The number of rounds won. -/
def winCount : List Strategy → List Setting → ℕ
  | l :: L, s :: S => (if wins l s then 1 else 0) + winCount L S
  | _, _ => 0

/-- The number of rounds lost. -/
def lossCount : List Strategy → List Setting → ℕ
  | l :: L, s :: S => (if wins l s then 0 else 1) + lossCount L S
  | _, _ => 0

lemma winCount_add_lossCount {L : List Strategy} {S : List Setting} (h : S.length = L.length) :
    winCount L S + lossCount L S = L.length := by
  induction L generalizing S with
  | nil => cases S <;> simp_all [winCount, lossCount]
  | cons l L ih =>
    cases S with
    | nil => simp at h
    | cons s S =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [winCount, lossCount, List.length_cons]
      have := ih h
      split_ifs <;> omega

/-- Closed form: `μ(s | λ) = u^W v^{Lo} / (3u + v)^n`. -/
lemma tilt_toReal {u v : ℕ} {L : List Strategy} {S : List Setting} (h : S.length = L.length) :
    (tilt u v L S).toReal =
      (u : ℝ) ^ winCount L S * (v : ℝ) ^ lossCount L S / ((3 * u + v : ℕ) : ℝ) ^ L.length := by
  induction L generalizing S with
  | nil => cases S <;> simp_all [tilt, winCount, lossCount]
  | cons l L ih =>
    cases S with
    | nil => simp at h
    | cons s S =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [tilt, winCount, lossCount, List.length_cons, ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ih h, roundWt]
      split_ifs <;> simp only [pow_succ, zero_add] <;>
        rw [pow_add] <;> ring

/-- **The conditional complexity bound.** For an optimal conditional prefix machine and integers
`u ≥ v ≥ 1` there is `c` with
`K(s | λ, k) ≤ n log₂(3u+v) - W log₂ u - Lo log₂ v + c` for all `λ`, `k` and `s` of length `n`. -/
theorem condK_le {W : CondPrefixMachine (List Strategy × ℕ) (List Setting)} (hW : W.Optimal)
    {u v : ℕ} (hv : 1 ≤ v) (huv : v ≤ u) :
    ∃ c : ℕ, ∀ (L : List Strategy) (k : ℕ) (S : List Setting), S.length = L.length →
      ((W.K (L, k) S).toNat : ℝ) ≤ L.length * Real.logb 2 ((3 * u + v : ℕ) : ℝ) -
        winCount L S * Real.logb 2 u - lossCount L S * Real.logb 2 v + c := by
  obtain ⟨c, hc⟩ := hW.le_twoPowNeg_K (μ := fun z S => tilt u v z.1 S) (lowerSemicomputable_tilt hv)
  refine ⟨c, fun L k S hlen => ?_⟩
  have h := hc (L, k) (tsum_tilt_le_one hv huv L) S
  have hK : W.K (L, k) S = ((W.K (L, k) S).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hW.K_lt_top _ _).ne).symm
  set κ := (W.K (L, k) S).toNat
  rw [hK, twoPowNeg_coe] at h
  have hR := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h
  rw [tilt_toReal hlen, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hR
  set n := L.length
  set W' := winCount L S
  set Lo := lossCount L S
  have hu : (1 : ℝ) ≤ u := by exact_mod_cast hv.trans huv
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hC : (0 : ℝ) < ((3 * u + v : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * u + v)
  have hA : (0 : ℝ) < (u : ℝ) ^ W' * (v : ℝ) ^ Lo := by positivity
  have key : (u : ℝ) ^ W' * (v : ℝ) ^ Lo * 2 ^ κ ≤ 2 ^ c * ((3 * u + v : ℕ) : ℝ) ^ n := by
    have hCn : (0 : ℝ) < ((3 * u + v : ℕ) : ℝ) ^ n := pow_pos hC n
    rw [div_le_iff₀ hCn] at hR
    have h2 : (2 : ℝ)⁻¹ ^ κ * 2 ^ κ = 1 := by rw [← mul_pow]; norm_num
    calc (u : ℝ) ^ W' * (v : ℝ) ^ Lo * 2 ^ κ
        ≤ 2 ^ c * 2⁻¹ ^ κ * ((3 * u + v : ℕ) : ℝ) ^ n * 2 ^ κ := by gcongr
      _ = 2 ^ c * ((3 * u + v : ℕ) : ℝ) ^ n * (2⁻¹ ^ κ * 2 ^ κ) := by ring
      _ = 2 ^ c * ((3 * u + v : ℕ) : ℝ) ^ n := by rw [h2, mul_one]
  have hl := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) key
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hl
  push_cast at hl ⊢
  linarith

/-- **Measurement dependence as algorithmic information.** In a local deterministic account of an
`n`-round CHSH run with settings `s` and hidden sequence `λ`, winning `W` rounds and losing `Lo`,

  `I(λ* : s) = K(s) - K(s | λ, K(λ)) ≥ K(s) - (n log₂(3u+v) - W log₂ u - Lo log₂ v) - c`

for every `u ≥ v ≥ 1` (with `c` depending on `u, v` and the machines). -/
theorem infoAbout_ge {V : PrefixMachine (List Strategy)} {V' : PrefixMachine (List Setting)}
    {W : CondPrefixMachine (List Strategy × ℕ) (List Setting)} (hW : W.Optimal)
    {u v : ℕ} (hv : 1 ≤ v) (huv : v ≤ u) :
    ∃ c : ℕ, ∀ (L : List Strategy) (S : List Setting), S.length = L.length →
      ((V'.KP S).toNat : ℝ) - (L.length * Real.logb 2 ((3 * u + v : ℕ) : ℝ) -
        winCount L S * Real.logb 2 u - lossCount L S * Real.logb 2 v) - c ≤
          (infoAbout V V' W L S : ℝ) := by
  obtain ⟨c, hc⟩ := condK_le hW hv huv
  refine ⟨c, fun L S hlen => ?_⟩
  have := hc L (V.KP L).toNat S hlen
  simp only [infoAbout, Int.cast_sub, Int.cast_natCast]
  linarith

/-- For algorithmically random settings, `K(s) ≥ 2n - d`, the information is linear in `n` once
`W/n` exceeds `3/4`: `I(λ* : s) ≥ n (2 - log₂(3u+v)) + W log₂ u + Lo log₂ v - c - d`. -/
theorem infoAbout_ge_of_random {V : PrefixMachine (List Strategy)}
    {V' : PrefixMachine (List Setting)} {W : CondPrefixMachine (List Strategy × ℕ) (List Setting)}
    (hW : W.Optimal) {u v : ℕ} (hv : 1 ≤ v) (huv : v ≤ u) :
    ∃ c : ℕ, ∀ (d : ℝ) (L : List Strategy) (S : List Setting), S.length = L.length →
      2 * L.length - d ≤ ((V'.KP S).toNat : ℝ) →
      L.length * (2 - Real.logb 2 ((3 * u + v : ℕ) : ℝ)) + winCount L S * Real.logb 2 u +
        lossCount L S * Real.logb 2 v - c - d ≤ (infoAbout V V' W L S : ℝ) := by
  obtain ⟨c, hc⟩ := infoAbout_ge (V := V) (V' := V') hW hv huv
  exact ⟨c, fun d L S hlen hS => by have := hc L S hlen; linarith⟩

/-! ### Non-vacuity -/

/-- A strategy winning at a given setting: the all-`false` strategy wins except at `(1, 1)`,
where `(a₀, a₁, b₀, b₁) = (0, 1, 0, 0)` wins. -/
def winner (s : Setting) : Strategy :=
  if s = (true, true) then (false, true, false, false) else (false, false, false, false)

lemma wins_winner (s : Setting) : wins (winner s) s = true := by
  revert s; decide

/-- **Non-vacuity**: for every settings sequence the copycat hidden sequence wins every round. -/
theorem copycat_wins (S : List Setting) :
    winCount (S.map winner) S = S.length ∧ lossCount (S.map winner) S = 0 := by
  induction S with
  | nil => simp [winCount, lossCount]
  | cons s S ih => simp [winCount, lossCount, wins_winner, ih, add_comm]

end SOA.Bell
