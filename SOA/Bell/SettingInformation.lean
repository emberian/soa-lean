import SOA.Bell.MeasurementDependence
import SOA.Solomonoff.Pinsker

set_option autoImplicit false

/-!
# Measurement dependence as Shannon information: the tight trade-off

Barrett and Gisin (2011) measure measurement dependence by the mutual information
`I(x, y : λ)` between the settings and the hidden variable. Here the settings are uniform on the
four CHSH pairs (the CHSH experiment) and `Λ` is finite. Write
`q = P(a ⊕ b = x ∧ y)` for the CHSH winning probability, so that `chsh = 8q - 4`
(`winProb_eq`).

**Theorem.** For every factorisable model and every `t ≥ 1`,

  `I(x, y : λ) ≥ q log t - log ((3t + 1)/4)`  (nats),

and for `3/4 ≤ q < 1` the choice `t = q / (3(1 - q))` gives

  `I(x, y : λ) ≥ D(q ‖ 3/4) = q log (q / (3/4)) + (1 - q) log ((1 - q)/(1/4))`,

which is **attained** by a deterministic local model for every such `q`. So `D(q ‖ 3/4)` is the
exact amount of setting information a local model needs to win the CHSH game with probability
`q`. At the Tsirelson value `q = (2 + √2)/4` this is `2 - H(q/3, q/3, q/3, 1 - q)` bits
`≈ 0.0463` bits, the value Hall (2011, eq. (37)) computes for his singlet model at the CHSH
settings.

**Provenance.** This is not new. Friedman, Guth, Hall, Kaiser and Gallicchio (2019, §VI.C)
conjectured that `(1/4)[3h(1 + V/6) + h(1 - V/2)]` bits (`h(x) = x log₂ x`, `V = chsh - 2`) is the
least mutual information of any locally causal model of CHSH violation `V`; Hall and Branciard
(2020, §III.A, eq. (29) and Table I) proved it: `I_R(S) = 2 - h((4-S)/8) - ((4+S)/8) log₂ 3` for
separable models with uniform settings, attained by their Table I. Both expressions are
`D(q ‖ 3/4) / log 2` with `q = (4 + S)/8` (`binKL_div_log_two`). What is ours is the machine-checked
proof and its route: a Donsker–Varadhan tilt per hidden state, where Hall–Branciard bound each
`H_λ(X, Y)` through the least setting probability at `λ`.

The proof is a Donsker–Varadhan (Gibbs) bound per hidden state, with the tilt `t^{win}`, using
the log-sum inequality of `SOA.Solomonoff.Pinsker`, and the fact that a local hidden state wins
at most three of the four settings (`sum_winAt_le_three`, a consequence of `chsh_le_point`).

## Main results

* `winProb_eq`: `q = 1/2 + chsh/8` for uniform settings.
* `sum_winAt_le_three`: a local hidden state wins at most three settings (in expectation).
* `donskerVaradhan_step`: the per-state Gibbs bound.
* **`settingInfo_ge`**: `q log t - log((3t+1)/4) ≤ I` for every `t ≥ 1`.
* **`binKL_le_settingInfo`**: `D(q ‖ 3/4) ≤ I` for `3/4 ≤ q < 1`.
* **`infoModel_settingInfo`, `infoModel_winProb`**: the attaining model.
* `isLeast_settingInfo`: `D(q ‖ 3/4)` is the least setting information of a factorisable model on
  `Fin 4` with winning probability `q` (Hall–Branciard 2020, eq. (29)).
* `binKL_div_log_two`: `D(q ‖ 3/4)` in bits is Hall–Branciard's `I_R(S)`.

## Fidelity

* Barrett–Gisin (eq. (4)): `I(x, y : λ) = H(x, y) + H(λ) - H(x, y, λ)`, for a joint
  `P(x, y, λ) = P(x, y) P(λ | x, y)`. `settingInfo` is the equivalent
  `∑ P(s, λ) log (P(s, λ) / (P(s) P(λ)))` with `P(s) = 1/4` and `P(s, λ) = ρ_s(λ)/4`, on a finite
  `Λ` with the counting measure. Excluded: nonuniform setting distributions, infinite `Λ`.
* Hall 2011, eq. (37): `I_CHSH(X, Y : Λ) = 2 - H(q/3, q/3, q/3, 1 - q) ≈ 0.0463 bits` with
  `q = (1 + 1/√2)/2`, for his model. In nats, `2 log 2 - H = D(q ‖ 3/4)` (expand both); our
  `infoModel q` is the finite skeleton of the same distribution (hidden state `j` loses exactly
  at setting `j`; `P(s | j) = q/3` on the three winning settings and `1 - q` on the losing one).
  It is exactly Hall–Branciard's Table I (`p = 1 - q`, `p(λ) = 1/4`). Hall 2011 does not claim
  optimality; Hall–Branciard 2020 prove it (eq. (29)), and `binKL_le_settingInfo` is that
  theorem: uniform settings, every factorisable (separable) model on a finite `Λ`.
* Negative test: the bound fails without factorisability
  (`settingInfo_ge_fails_without_factorisability`): the PR box as the response of one hidden state
  has `I = 0` and `q = 1`, and violates the bound at `t = 2`.
* Non-vacuity: `infoModel` satisfies every hypothesis and attains the bound.

## References

* J. Barrett, N. Gisin, Phys. Rev. Lett. 106 (2011) 100406, arXiv:1008.3612 (read; eq. (4)).
* M. J. W. Hall, Phys. Rev. A 84 (2011) 022102, arXiv:1102.4467 (read; §VI.D, eq. (37)).
* A. S. Friedman, A. H. Guth, M. J. W. Hall, D. I. Kaiser, J. Gallicchio, *Relaxed Bell
  inequalities with arbitrary measurement dependence for each observer*, Phys. Rev. A 99 (2019)
  012121, arXiv:1809.01307, doi:10.1103/PhysRevA.99.012121 (read: §VI.B–C, eqs. (57), (62),
  the optimality conjecture).
* M. J. W. Hall, C. Branciard, *Measurement-dependence cost for Bell nonlocality: causal versus
  retrocausal models*, Phys. Rev. A 102 (2020) 052228, arXiv:2007.11903,
  doi:10.1103/PhysRevA.102.052228 (read: §III.A, eqs.
  (22)–(31), Table I; the theorem proved here).
* M. D. Donsker, S. R. S. Varadhan's variational formula is used only in its finite Gibbs form,
  proved here from the log-sum inequality (no external source needed).
-/

namespace SOA.Bell

open MeasureTheory Real Finset

variable {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

namespace HVModel

variable (M : HVModel Λ Measure.count)

/-- The joint `P(s, λ) = ρ_s(λ) / 4` for uniform settings `s = (x, y)`. -/
noncomputable def joint (s : Bool × Bool) (l : Λ) : ℝ := M.dens s.1 s.2 l / 4

/-- The mutual information `I(x, y : λ)` (nats) for uniform settings. -/
noncomputable def settingInfo : ℝ :=
  ∑ s, ∑ l, M.joint s l * Real.log (M.joint s l / ((1 / 4) * ∑ s', M.joint s' l))

/-- The probability of winning the CHSH game at settings `(x, y)` and hidden state `λ`:
`P(a ⊕ b = x ∧ y | x, y, λ)`. -/
noncomputable def winAt (s : Bool × Bool) (l : Λ) : ℝ :=
  ∑ a, ∑ b, (if (a ^^ b) = (s.1 && s.2) then 1 else 0) * M.resp s.1 s.2 l a b

/-- The CHSH winning probability `q` for uniform settings. -/
noncomputable def winProb : ℝ := ∑ s, ∑ l, M.joint s l * M.winAt s l

lemma sum_dens (x y : Bool) : ∑ l, M.dens x y l = 1 := by
  simpa using M.dens_total x y

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
lemma winAt_nonneg (s l) : 0 ≤ M.winAt s l := by
  unfold winAt
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> simp [M.resp_nonneg]

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
lemma winAt_le_one (s l) : M.winAt s l ≤ 1 := by
  have h := M.resp_total s.1 s.2 l
  have h0 := M.resp_nonneg s.1 s.2 l
  simp only [winAt, Fintype.sum_bool] at h ⊢
  have := h0 true true; have := h0 true false; have := h0 false true; have := h0 false false
  split_ifs <;> linarith

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
lemma joint_nonneg (s l) : 0 ≤ M.joint s l := div_nonneg (M.dens_nonneg _ _ _) (by norm_num)

lemma sum_joint : ∑ l, ∑ s, M.joint s l = 1 := by
  rw [Finset.sum_comm]
  simp only [joint, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_dens]
  norm_num

/-- `q = 1/2 + chsh/8`: winning the CHSH game is the CHSH value, rescaled. -/
theorem winProb_eq : M.winProb = 1 / 2 + chsh M.prob true true / 8 := by
  have hc : ∀ x y, corr M.prob x y = ∑ l, M.dens x y l * M.corrAt x y l := fun x y => by
    rw [corr_prob]; simp
  have hs : ∀ x y, ∑ l, M.dens x y l = 1 := M.sum_dens
  simp only [winProb, chsh, chshSign, hc, joint, winAt, corrAt, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Bool.xor_true, Bool.xor_false, Bool.and_true, Bool.and_false, Bool.not_true,
    Bool.not_false]
  norm_num
  have hr := M.resp_total
  simp only [Fintype.sum_bool] at hr
  have e : ∀ x y, ∑ l, M.dens x y l * (M.resp x y l true true + M.resp x y l true false +
      (M.resp x y l false true + M.resp x y l false false)) = 1 := fun x y => by
    rw [← hs x y]; refine Finset.sum_congr rfl fun l _ => ?_; rw [hr x y l, mul_one]
  have e1 := e true true; have e2 := e true false; have e3 := e false true; have e4 := e false false
  simp only [mul_add, Finset.sum_add_distrib] at e1 e2 e3 e4
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
/-- **A local hidden state wins at most three of the four settings**, in expectation. -/
theorem sum_winAt_le_three (hf : M.Factorisable) (l : Λ) : ∑ s, M.winAt s l ≤ 3 := by
  obtain ⟨A, B, hA0, hA1, hB0, hB1, hAB⟩ := hf
  have hA := fun x => hA1 x l
  have hB := fun y => hB1 y l
  simp only [Fintype.sum_bool] at hA hB
  have key := chsh_le_point (P₁ := 1) (P₂ := 1) (P₃ := 1) (P₄ := 1) (r := 1)
    (A := A false l true - A false l false) (A' := A true l true - A true l false)
    (B := B false l true - B false l false) (B' := B true l true - B true l false)
    zero_le_one zero_le_one zero_le_one zero_le_one
    (abs_le.2 ⟨by linarith [hA0 false l true, hA0 false l false, hA false],
      by linarith [hA0 false l true, hA0 false l false, hA false]⟩)
    (abs_le.2 ⟨by linarith [hA0 true l true, hA0 true l false, hA true],
      by linarith [hA0 true l true, hA0 true l false, hA true]⟩)
    (abs_le.2 ⟨by linarith [hB0 false l true, hB0 false l false, hB false],
      by linarith [hB0 false l true, hB0 false l false, hB false]⟩)
    (abs_le.2 ⟨by linarith [hB0 true l true, hB0 true l false, hB true],
      by linarith [hB0 true l true, hB0 true l false, hB true]⟩)
    le_rfl le_rfl le_rfl le_rfl
  simp only [winAt, hAB, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.xor_true, Bool.xor_false, Bool.and_true, Bool.and_false, Bool.not_true,
    Bool.not_false]
  norm_num
  nlinarith [hA false, hA true, hB false, hB true]

end HVModel

/-- **The per-state Gibbs (Donsker–Varadhan) bound.** For weights `a ≥ 0` on the four settings
with total `A`, win probabilities `w ∈ [0, 1]` with `∑ w ≤ 3`, and `t ≥ 1`:
`log t · ∑ a w - A log ((3t+1)/4) ≤ ∑ a log (a / (A/4))`. -/
theorem donskerVaradhan_step {a w : Bool × Bool → ℝ} (ha : ∀ i, 0 ≤ a i) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hw3 : ∑ i, w i ≤ 3) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t * ∑ i, a i * w i - (∑ i, a i) * Real.log ((3 * t + 1) / 4) ≤
      ∑ i, a i * Real.log (a i / ((∑ j, a j) / 4)) := by
  set A := ∑ j, a j with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  rcases hA0.eq_or_lt with hA | hA
  · have hz : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 hA.symm i (Finset.mem_univ _)
    simp [hz, ← hA]
  have ht0 : 0 < t := by linarith
  set g : Bool × Bool → ℝ := fun i => t ^ w i
  have hg0 : ∀ i, 0 < g i := fun i => Real.rpow_pos_of_pos ht0 _
  have hg1 : ∀ i, g i ≤ 1 + w i * (t - 1) := fun i => by
    have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) (hw0 i) (hw1 i)
    simpa [g, mul_comm] using this
  have hG : ∑ i, g i ≤ 3 * t + 1 := by
    calc ∑ i, g i ≤ ∑ i, (1 + w i * (t - 1)) := Finset.sum_le_sum fun i _ => hg1 i
      _ = 4 + (∑ i, w i) * (t - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
      _ ≤ 3 * t + 1 := by nlinarith
  have hG0 : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg0 i) Finset.univ_nonempty
  -- log-sum with reference `q i = (A/4) g i`
  have hls := SOA.Solomonoff.sum_mul_log_div_le_sum (s := Finset.univ) (p := a)
    (q := fun i => A / 4 * g i) (fun i _ => ha i) (fun i _ => by have := hg0 i; positivity)
    (fun i _ _ => by have := hg0 i; positivity)
  rw [← Finset.mul_sum] at hls
  have e1 : A * Real.log (A / (A / 4 * ∑ i, g i)) = -(A * Real.log ((∑ i, g i) / 4)) := by
    rw [show A / (A / 4 * ∑ i, g i) = ((∑ i, g i) / 4)⁻¹ by field_simp, Real.log_inv]; ring
  have e2 : ∀ i, a i * Real.log (a i / (A / 4 * g i)) =
      a i * Real.log (a i / (A / 4)) - a i * w i * Real.log t := fun i => by
    rcases (ha i).eq_or_lt with h | h
    · simp [← h]
    · have := hg0 i
      rw [show a i / (A / 4 * g i) = a i / (A / 4) / g i by field_simp,
        Real.log_div (by positivity) this.ne', Real.log_rpow ht0]
      ring
  simp only [e2, Finset.sum_sub_distrib] at hls
  rw [e1] at hls
  have hlog : Real.log ((∑ i, g i) / 4) ≤ Real.log ((3 * t + 1) / 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have : (∑ i, a i * w i * Real.log t) = Real.log t * ∑ i, a i * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this] at hls
  nlinarith

namespace HVModel

variable (M : HVModel Λ Measure.count)

/-- **The setting information bound.** For a factorisable model with uniform settings and every
`t ≥ 1`: `q log t - log ((3t + 1)/4) ≤ I(x, y : λ)`. -/
theorem settingInfo_ge (hf : M.Factorisable) {t : ℝ} (ht : 1 ≤ t) :
    M.winProb * Real.log t - Real.log ((3 * t + 1) / 4) ≤ M.settingInfo := by
  have step := fun l => donskerVaradhan_step (a := fun s => M.joint s l) (w := fun s => M.winAt s l)
    (fun s => M.joint_nonneg s l) (fun s => M.winAt_nonneg s l) (fun s => M.winAt_le_one s l)
    (M.sum_winAt_le_three hf l) ht
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => step l
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [Finset.sum_comm (f := fun l s => M.joint s l * M.winAt s l), M.sum_joint, one_mul] at hsum
  have e : M.settingInfo = ∑ l, ∑ s, M.joint s l * Real.log (M.joint s l /
      ((∑ s', M.joint s' l) / 4)) := by
    rw [settingInfo, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
    congr 2; ring
  rw [e, winProb]
  linarith

end HVModel

/-- The binary relative entropy `D(q ‖ 3/4)` in nats. -/
noncomputable def binKL (q : ℝ) : ℝ :=
  q * Real.log (q / (3 / 4)) + (1 - q) * Real.log ((1 - q) / (1 / 4))

/-- The optimal tilt `t = q / (3(1 - q))` turns the bound into `D(q ‖ 3/4)`. -/
lemma tilt_eq_binKL {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    q * Real.log (q / (3 * (1 - q))) - Real.log ((3 * (q / (3 * (1 - q))) + 1) / 4) = binKL q := by
  have h1 : 0 < 1 - q := by linarith
  have e : (3 * (q / (3 * (1 - q))) + 1) / 4 = (4 * (1 - q))⁻¹ := by field_simp; ring
  rw [e, Real.log_inv, binKL, Real.log_div hq0.ne' (by positivity), Real.log_mul (by norm_num)
    h1.ne', Real.log_div hq0.ne' (by norm_num), Real.log_div h1.ne' (by norm_num),
    Real.log_mul (by norm_num) h1.ne', show (3 : ℝ) / 4 = 3 * 4⁻¹ by norm_num,
    show (1 : ℝ) / 4 = 4⁻¹ by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
  ring

/-- `D(q ‖ 3/4)` in bits is Hall–Branciard's `I_R(S) = 2 - h((4-S)/8) - ((4+S)/8) log₂ 3`
(their eq. (29), `h` the binary entropy, `q = (4 + S)/8`), and equally Hall 2011's
`2 - H(q/3, q/3, q/3, 1 - q)`. -/
lemma binKL_div_log_two {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    binKL q / Real.log 2 =
      2 - (-(1 - q) * Real.logb 2 (1 - q) - q * Real.logb 2 q) - q * Real.logb 2 3 := by
  have h1' : 0 < 1 - q := by linarith
  have hl : Real.log 2 ≠ 0 := by positivity
  simp only [binKL, Real.logb]
  rw [Real.log_div h0.ne' (by norm_num), Real.log_div h1'.ne' (by norm_num),
    show (3 : ℝ) / 4 = 3 / 2 ^ 2 by norm_num, show (1 : ℝ) / 4 = 1 / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_one]
  field_simp
  ring

/-- **`D(q ‖ 3/4)` setting information is necessary** to win the CHSH game with probability
`q ∈ [3/4, 1)` in a factorisable model. -/
theorem HVModel.binKL_le_settingInfo (M : HVModel Λ Measure.count) (hf : M.Factorisable)
    (hq : 3 / 4 ≤ M.winProb) (hq1 : M.winProb < 1) : binKL M.winProb ≤ M.settingInfo := by
  have hq0 : 0 < M.winProb := by linarith
  have ht : 1 ≤ M.winProb / (3 * (1 - M.winProb)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have := M.settingInfo_ge hf ht
  rwa [tilt_eq_binKL hq0 hq1] at this

/-! ### The attaining model -/

/-- The setting at which hidden state `j` loses: `j = 0, 1, 2, 3` lose at
`(1,1), (1,0), (0,1), (0,0)`. -/
def loseAt : Fin 4 → Bool × Bool
  | 0 => (true, true)
  | 1 => (true, false)
  | 2 => (false, true)
  | 3 => (false, false)

/-- Deterministic local strategies `(a₀, a₁, b₀, b₁)` losing exactly at `loseAt j`. -/
def loseStrategy : Fin 4 → Bool × Bool × Bool × Bool
  | 0 => (false, false, false, false)
  | 1 => (false, true, false, false)
  | 2 => (false, false, false, true)
  | 3 => (true, false, false, true)

lemma loseStrategy_win (j : Fin 4) (x y : Bool) :
    ((pick x (loseStrategy j).1 (loseStrategy j).2.1 ^^
      pick y (loseStrategy j).2.2.1 (loseStrategy j).2.2.2) = (x && y)) ↔ (x, y) ≠ loseAt j := by
  fin_cases j <;> cases x <;> cases y <;> decide

/-- The density of the attaining model: `ρ_s(j) = 1 - q` if `j` loses at `s`, else `q/3`. -/
noncomputable def infoDens (q : ℝ) (x y : Bool) (j : Fin 4) : ℝ :=
  if loseAt j = (x, y) then 1 - q else q / 3

/-- The attaining model (Hall's construction at the CHSH settings, made finite). -/
noncomputable def infoModel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : HVModel (Fin 4) Measure.count where
  dens := infoDens q
  dens_nonneg x y j := by unfold infoDens; split_ifs <;> linarith
  dens_integrable _ _ := Integrable.of_finite
  dens_total x y := by
    simp only [integral_count, infoDens, Fin.sum_univ_four]
    cases x <;> cases y <;> simp [loseAt] <;> ring
  resp x y j a b := if pick x (loseStrategy j).1 (loseStrategy j).2.1 = a ∧
    pick y (loseStrategy j).2.2.1 (loseStrategy j).2.2.2 = b then 1 else 0
  resp_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  resp_total x y j := by
    fin_cases j <;> cases x <;> cases y <;> simp only [Fintype.sum_bool, loseStrategy, pick] <;>
      norm_num
  resp_measurable _ _ _ _ := measurable_of_countable _

section infoModel

variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)

theorem infoModel_factorisable : (infoModel hq0 hq1).Factorisable := by
  refine ⟨fun x j a => if pick x (loseStrategy j).1 (loseStrategy j).2.1 = a then 1 else 0,
    fun y j b => if pick y (loseStrategy j).2.2.1 (loseStrategy j).2.2.2 = b then 1 else 0,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun x j => ?_,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun y j => ?_, fun x y j a b => ?_⟩
  · cases h : pick x (loseStrategy j).1 (loseStrategy j).2.1 <;> simp [h]
  · cases h : pick y (loseStrategy j).2.2.1 (loseStrategy j).2.2.2 <;> simp [h]
  · simp only [infoModel]; split_ifs <;> simp_all

theorem infoModel_deterministic : (infoModel hq0 hq1).Deterministic := by
  intro x y j a b; simp only [infoModel]; split_ifs <;> simp

theorem infoModel_winProb : (infoModel hq0 hq1).winProb = q := by
  simp only [HVModel.winProb, HVModel.joint, HVModel.winAt, infoModel, infoDens,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
  simp [loseAt, loseStrategy, pick]
  ring

theorem infoModel_settingInfo (hq0' : 0 < q) (hq1' : q < 1) :
    (infoModel hq0 hq1).settingInfo = binKL q := by
  have h1 : 0 < 1 - q := by linarith
  simp only [HVModel.settingInfo, HVModel.joint, infoModel, infoDens, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_four]
  simp [loseAt]
  have k1 : (1 - q) / 4 + q / 3 / 4 + (q / 3 / 4 + q / 3 / 4) = 1 / 4 := by ring
  have k2 : q / 3 / 4 + (1 - q) / 4 + (q / 3 / 4 + q / 3 / 4) = 1 / 4 := by ring
  have k3 : q / 3 / 4 + q / 3 / 4 + ((1 - q) / 4 + q / 3 / 4) = 1 / 4 := by ring
  have k4 : q / 3 / 4 + q / 3 / 4 + (q / 3 / 4 + (1 - q) / 4) = 1 / 4 := by ring
  have ea : q / 3 / 4 / (4⁻¹ * (1 / 4)) = q / (3 / 4) := by field_simp
  have eb : (1 - q) / 4 / (4⁻¹ * (1 / 4)) = (1 - q) / (1 / 4) := by field_simp
  rw [k1, k2, k3, k4, ea, eb, binKL]
  ring

end infoModel

/-- **The exact information cost of CHSH winning probability `q`** (Hall–Branciard 2020,
eq. (29), confirming the conjecture of Friedman et al. 2019): for `3/4 ≤ q < 1`, `D(q ‖ 3/4)` is
the least setting information of a factorisable model with winning probability `q` (the lower
bound `HVModel.binKL_le_settingInfo` holds on every finite `Λ`). -/
theorem isLeast_settingInfo {q : ℝ} (hq : 3 / 4 ≤ q) (hq1 : q < 1) :
    IsLeast {I | ∃ M : HVModel (Fin 4) Measure.count, M.Factorisable ∧ M.winProb = q ∧
      I = M.settingInfo} (binKL q) := by
  have hq0 : 0 ≤ q := by linarith
  refine ⟨⟨infoModel hq0 hq1.le, infoModel_factorisable _ _, infoModel_winProb _ _,
    (infoModel_settingInfo _ _ (by linarith) hq1).symm⟩, ?_⟩
  rintro I ⟨M, hf, hw, rfl⟩
  subst hw
  exact M.binKL_le_settingInfo hf hq hq1

/-- At the Tsirelson value: a factorisable model reproducing `chsh = 2√2` with uniform settings
carries at least `D((2+√2)/4 ‖ 3/4)` nats `= 2 - H(q/3, q/3, q/3, 1-q)` bits `≈ 0.0463` bits of
information about the settings (Hall 2011, eq. (37); Hall–Branciard 2020, eq. (31)), and this
is attained. -/
theorem HVModel.tsirelson_settingInfo (M : HVModel Λ Measure.count) (hf : M.Factorisable)
    (h : chsh M.prob true true = 2 * Real.sqrt 2) :
    binKL ((2 + Real.sqrt 2) / 4) ≤ M.settingInfo := by
  have hw : M.winProb = (2 + Real.sqrt 2) / 4 := by rw [M.winProb_eq, h]; ring
  have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [← hw]
  exact M.binKL_le_settingInfo hf (by rw [hw]; linarith) (by rw [hw]; linarith)

/-- **Negative test: factorisability is needed in `HVModel.settingInfo_ge`.** The PR box as the
response of a single hidden state carries no setting information, wins with probability `1`, and
violates the bound at `t = 2`. -/
theorem settingInfo_ge_fails_without_factorisability :
    ∃ M : HVModel Unit Measure.count, M.MeasIndependent ∧ M.settingInfo = 0 ∧ M.winProb = 1 ∧
      M.settingInfo < M.winProb * Real.log 2 - Real.log ((3 * 2 + 1) / 4) := by
  let M : HVModel Unit Measure.count :=
    { dens := fun _ _ _ => 1
      dens_nonneg := fun _ _ _ => zero_le_one
      dens_integrable := fun _ _ => Integrable.of_finite
      dens_total := fun _ _ => by simp
      resp := fun x y _ a b => prBox x y a b
      resp_nonneg := fun x y _ a b => prBox_isBehaviour.1 x y a b
      resp_total := fun x y _ => prBox_isBehaviour.2 x y
      resp_measurable := fun _ _ _ _ => measurable_const }
  have hp : M.prob = prBox := by funext x y a b; simp [HVModel.prob, M]
  have hI : M.settingInfo = 0 := by
    simp only [HVModel.settingInfo, HVModel.joint, M, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hq : M.winProb = 1 := by rw [M.winProb_eq, hp, chsh_prBox]; norm_num
  refine ⟨M, fun _ _ _ _ => Filter.EventuallyEq.rfl, hI, hq, ?_⟩
  rw [hI, hq, one_mul, ← Real.log_div (by norm_num) (by norm_num)]
  exact Real.log_pos (by norm_num)

end SOA.Bell
