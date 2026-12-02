import SOA.Bell.HiddenVariable

set_option autoImplicit false

/-!
# Relaxing measurement independence: Hall's tight trade-off and Brans's model

`SOA.Bell.HiddenVariable` proves that a factorisable model with measurement dependence at most
`m` (Hall's variational distance) has `|CHSH| ≤ 2 + 3m`, and trivially `≤ 4`. This file shows the
bound `min(2 + 3m, 4)` is **attained** for every `m ∈ [0, 2]` by deterministic local models
(Hall 2010, Tables I and II), so

  `max { CHSH of a local model with measurement dependence ≤ m } = min(2 + 3m, 4)`,

and records the consequences Hall draws: the PR value `4` needs `m ≥ 2/3` (giving up a third of
measurement independence, `F = 1 - m/2 = 2/3`), and the Tsirelson value `2√2` needs
`m ≥ 2(√2 - 1)/3 ≈ 0.276` (`F ≈ 86%`), attained. At the other end, Brans's model: every
behaviour whatsoever, signalling or not, has a deterministic factorisable model once the hidden
variable may fix the settings (`m = 2`).

## Main results

* `hallModelI`, `hallModelII`: Hall's Tables I and II as deterministic local models on `Fin 5`.
* **`hall_tight`**: for `0 ≤ m ≤ 2` there is a deterministic factorisable model whose measurement
  dependence is exactly `m` (`MDBound m`, attained by a pair of settings) and whose CHSH value is
  `min (2 + 3m) 4`.
* **`isGreatest_chsh`**: together with `abs_chsh_le_two_add_three_mul`, `min (2 + 3m) 4` is the
  greatest CHSH value of a factorisable model with measurement dependence at most `m` (over
  models on `Fin 5`; the upper bound holds on every `(Λ, μ)`).
* `mdBound_two`: every model has measurement dependence at most `2`.
* `two_thirds_le_of_chsh_eq_four`, `singlet_threshold_le`, `exists_chsh_eq_two_sqrt_two`: Hall's
  thresholds `2/3` and `2(√2 - 1)/3`, the second attained.
* **`brans_model`**: every behaviour has a deterministic factorisable model (Brans 1988), whose
  measurement dependence is maximal (`brans_mdDist`).
* `exists_local_deterministic_chsh_eq_four`: the negative test for `abs_chsh_le_two` (measurement
  independence cannot be dropped).

## Fidelity

* Hall 2010, eq. (11): "For any value 0 ≤ M ≤ 2, a deterministic no-signalling model is
  constructed below which has degree of measurement independence M, and for which
  E = min{2 + 3M, 4}"; with Hall 2011, App. B ("It still remains to show that the bound in
  Eq. (B8) is tight … Table II of Ref. [14] … M = 2 − 4p … Table I … M = 2p"). Proved as
  `hall_tight`, with Hall's tables (outcome signs `a = b = c = d = e = 1`), `p = m/2` for
  `m ≤ 2/3` and `p = (2 - m)/4` for `m ≥ 2/3`.
* Hall 2010: "Noting that E = 2√2 in Eq. (11) for M = M_singlet, it similarly follows that
  F_singlet represents the maximum fraction of measurement independence possible for any
  no-signalling deterministic model of the singlet state." Proved: any local model reaching
  `2√2` has `m ≥ 2(√2-1)/3` (`singlet_threshold_le`), and Table I with `p = (√2-1)/3` reaches
  `2√2` with that `m` (`exists_chsh_eq_two_sqrt_two`). Hall's continuous model reproducing *all*
  singlet correlations `-x·y` (eqs. (6)–(10)) is not formalised: only its CHSH consequence.
* Brans 1988 (abstract, ADS): "a fully causal hidden variable model can be produced for which a
  properly chosen spread of hidden variables gives precisely the same prediction as standard
  quantum theory." Barrett–Gisin 2011: "if the measurement settings are not random, but are in
  fact determined by the local variables, then arbitrary correlations can be reproduced [11]".
  Proved for every behaviour (`brans_model`), not only quantum ones. Brans's paper itself was not
  available; the construction is the one Barrett–Gisin and Hall 2011 (§V.B: "the underlying
  variable λ in fact completely determines the joint measurement settings … this model easily
  generalises to any set of statistical correlations") describe.
* Non-vacuity: `hall_tight` is the non-vacuity instance of the upper bound, at every `m`.

## References

* M. J. W. Hall, Phys. Rev. Lett. 105 (2010) 250404, arXiv:1007.5518 (read; Tables I, II,
  eqs. (3), (4), (9)–(11)).
* M. J. W. Hall, Phys. Rev. A 84 (2011) 022102, arXiv:1102.4467 (read; §V.B, App. B).
* C. H. Brans, *Bell's theorem does not eliminate fully causal hidden variables*, Int. J. Theor.
  Phys. 27 (1988) 219–226, doi:10.1007/BF00670750 (abstract only, via ADS; metadata verified via
  Crossref).
* J. Barrett, N. Gisin, *How much measurement independence is needed to demonstrate
  nonlocality?*, Phys. Rev. Lett. 106 (2011) 100406, arXiv:1008.3612 (read).
-/

namespace SOA.Bell

open MeasureTheory

namespace HVModel

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} (M : HVModel Λ μ)

/-- Every model has measurement dependence at most `2`. -/
theorem mdBound_two : M.MDBound 2 := by
  intro x y x' y'
  have i := M.dens_integrable
  calc ∫ l, |M.dens x y l - M.dens x' y' l| ∂μ ≤ ∫ l, (M.dens x y l + M.dens x' y' l) ∂μ :=
        integral_mono ((i x y).sub (i x' y')).abs ((i x y).add (i x' y')) fun l => by
          have := M.dens_nonneg x y l; have := M.dens_nonneg x' y' l
          rw [abs_le]; constructor <;> linarith
    _ = 2 := by rw [integral_add (i x y) (i x' y'), M.dens_total, M.dens_total]; norm_num

end HVModel

/-! ### Hall's Tables I and II -/

/-- Alice's deterministic outcomes in Hall's tables (`a = b = c = d = e = 1`): `X` is always `+1`;
`X'` is `-1` on `λ₂` and `λ₄`. Indices `0, …, 4` are `λ₁, …, λ₅`. -/
def hallA : Bool → Fin 5 → Bool
  | false, _ => true
  | true, k => !(k = 1 ∨ k = 3)

/-- Bob's outcomes: `Y` is `-1` on `λ₄`, `Y'` is `-1` on `λ₃`. -/
def hallB : Bool → Fin 5 → Bool
  | false, k => !(k = 3)
  | true, k => !(k = 2)

/-- The hidden state on which the density of the settings `(x, y)` vanishes: Hall's `λ_k` with
`j + k = 5`, where `j = 1, 2, 3, 4` labels `(X,Y), (X,Y'), (X',Y), (X',Y')`. -/
def hallZero : Bool → Bool → Fin 5
  | false, false => 3
  | false, true => 2
  | true, false => 1
  | true, true => 0

/-- The hidden state with weight `p` in Table II: `λ_j` for settings `j`. -/
def hallDiag : Bool → Bool → Fin 5
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- Hall's Table I density (`0 ≤ p ≤ 1/3`). -/
noncomputable def hallDensI (p : ℝ) (x y : Bool) (k : Fin 5) : ℝ :=
  if k = 4 then 1 - 3 * p else if k = hallZero x y then 0 else p

/-- Hall's Table II density (`0 ≤ p ≤ 1/3`). -/
noncomputable def hallDensII (p : ℝ) (x y : Bool) (k : Fin 5) : ℝ :=
  if k = 4 then 0 else if k = hallZero x y then 0 else if k = hallDiag x y then p else (1 - p) / 2

/-- A deterministic local model on `Fin 5` with Hall's outcomes and a given density. -/
noncomputable def hallModel (d : Bool → Bool → Fin 5 → ℝ) (h0 : ∀ x y k, 0 ≤ d x y k)
    (h1 : ∀ x y, ∑ k, d x y k = 1) : HVModel (Fin 5) Measure.count where
  dens := d
  dens_nonneg := h0
  dens_integrable _ _ := Integrable.of_finite
  dens_total x y := by simpa using h1 x y
  resp x y k a b := if hallA x k = a ∧ hallB y k = b then 1 else 0
  resp_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  resp_total x y k := by
    cases h : hallA x k <;> cases h' : hallB y k <;> simp only [Fintype.sum_bool] <;>
      norm_num
  resp_measurable _ _ _ _ := measurable_of_countable _

section hallModel

variable {d : Bool → Bool → Fin 5 → ℝ} (h0 : ∀ x y k, 0 ≤ d x y k)
  (h1 : ∀ x y, ∑ k, d x y k = 1)

lemma hallModel_factorisable : (hallModel d h0 h1).Factorisable := by
  refine ⟨fun x k a => if hallA x k = a then 1 else 0, fun y k b => if hallB y k = b then 1 else 0,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun x k => ?_,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun y k => ?_, fun x y k a b => ?_⟩
  · cases h : hallA x k <;> simp [h]
  · cases h : hallB y k <;> simp [h]
  · simp only [hallModel]; split_ifs <;> simp_all

lemma hallModel_deterministic : (hallModel d h0 h1).Deterministic := by
  intro x y k a b; simp only [hallModel]; split_ifs <;> simp

lemma hallModel_corr (x y : Bool) :
    corr (hallModel d h0 h1).prob x y = ∑ k, d x y k * (sgn (hallA x k) * sgn (hallB y k)) := by
  rw [HVModel.corr_prob]
  simp only [integral_count, HVModel.corrAt, hallModel]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hallA x k <;> cases hallB y k <;> simp

end hallModel

section tables

variable {p : ℝ}

lemma hallDensI_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) (x y k) : 0 ≤ hallDensI p x y k := by
  unfold hallDensI; split_ifs <;> linarith

lemma hallDensI_total (x y) : ∑ k, hallDensI p x y k = 1 := by
  cases x <;> cases y <;> simp [hallDensI, Fin.sum_univ_five, hallZero] <;> ring

lemma hallDensII_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) (x y k) : 0 ≤ hallDensII p x y k := by
  unfold hallDensII; split_ifs <;> linarith

lemma hallDensII_total (x y) : ∑ k, hallDensII p x y k = 1 := by
  cases x <;> cases y <;> simp [hallDensII, Fin.sum_univ_five, hallZero, hallDiag] <;> ring

/-- Hall's Table I. -/
noncomputable def hallModelI (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) : HVModel (Fin 5) Measure.count :=
  hallModel (hallDensI p) (hallDensI_nonneg hp0 hp1) fun _ _ => hallDensI_total _ _

/-- Hall's Table II. -/
noncomputable def hallModelII (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) : HVModel (Fin 5) Measure.count :=
  hallModel (hallDensII p) (hallDensII_nonneg hp0 hp1) fun _ _ => hallDensII_total _ _

/-- Table I: `⟨XY⟩ = ⟨XY'⟩ = ⟨X'Y⟩ = 1`, `⟨X'Y'⟩ = 1 - 6p`, so `E = 2 + 6p`. -/
theorem chsh_hallModelI (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    chsh (hallModelI hp0 hp1).prob true true = 2 + 6 * p := by
  simp only [hallModelI, chsh, chshSign, hallModel_corr, Fintype.sum_bool, Fin.sum_univ_five]
  simp [hallDensI, hallA, hallB, hallZero]
  ring

/-- Table II: `E = 4`. -/
theorem chsh_hallModelII (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    chsh (hallModelII hp0 hp1).prob true true = 4 := by
  simp only [hallModelII, chsh, chshSign, hallModel_corr, Fintype.sum_bool, Fin.sum_univ_five]
  simp [hallDensII, hallA, hallB, hallZero, hallDiag]
  ring

/-- Table I has measurement dependence `M = 2p`, attained by `(X, Y)` and `(X, Y')`. -/
theorem hallModelI_md (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    (hallModelI hp0 hp1).MDBound (2 * p) ∧
      ∫ k, |(hallModelI hp0 hp1).dens false false k - (hallModelI hp0 hp1).dens false true k|
        ∂Measure.count = 2 * p := by
  have ha : |p| = p := abs_of_nonneg hp0
  refine ⟨fun x y x' y' => ?_, ?_⟩
  · simp only [hallModelI, hallModel, integral_count, Fin.sum_univ_five]
    cases x <;> cases y <;> cases x' <;> cases y' <;>
      simp [hallDensI, hallZero, ha] <;> linarith
  · simp only [hallModelI, hallModel, integral_count, Fin.sum_univ_five]
    simp [hallDensI, hallZero, ha]; ring

/-- Table II has measurement dependence `M = 2 - 4p`, attained by `(X, Y)` and `(X, Y')`. -/
theorem hallModelII_md (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    (hallModelII hp0 hp1).MDBound (2 - 4 * p) ∧
      ∫ k, |(hallModelII hp0 hp1).dens false false k - (hallModelII hp0 hp1).dens false true k|
        ∂Measure.count = 2 - 4 * p := by
  have ha : |p| = p := abs_of_nonneg hp0
  have hb : |(1 - p) / 2| = (1 - p) / 2 := abs_of_nonneg (by linarith)
  have hc : |p - (1 - p) / 2| = (1 - 3 * p) / 2 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have hd : |(1 - p) / 2 - p| = (1 - 3 * p) / 2 := by
    rw [abs_of_nonneg (by linarith)]; ring
  refine ⟨fun x y x' y' => ?_, ?_⟩
  · simp only [hallModelII, hallModel, integral_count, Fin.sum_univ_five]
    cases x <;> cases y <;> cases x' <;> cases y' <;>
      simp [hallDensII, hallZero, hallDiag, ha, hb, hc, hd] <;> linarith
  · simp only [hallModelII, hallModel, integral_count, Fin.sum_univ_five]
    simp [hallDensII, hallZero, hallDiag, hb, hc, hd]; ring

end tables

/-- **Hall's trade-off is tight** (Hall 2010, eq. (11); Hall 2011, App. B). For every
`0 ≤ m ≤ 2` there is a deterministic factorisable model on `Fin 5` whose measurement dependence is
exactly `m` and whose CHSH value is `min (2 + 3m) 4`. -/
theorem hall_tight {m : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) :
    ∃ M : HVModel (Fin 5) Measure.count, M.Factorisable ∧ M.Deterministic ∧ M.MDBound m ∧
      ∫ k, |M.dens false false k - M.dens false true k| ∂Measure.count = m ∧
      chsh M.prob true true = min (2 + 3 * m) 4 := by
  rcases le_total m (2 / 3) with h | h
  · have hp0 : 0 ≤ m / 2 := by linarith
    have hp1 : m / 2 ≤ 1 / 3 := by linarith
    obtain ⟨hmd, heq⟩ := hallModelI_md hp0 hp1
    refine ⟨hallModelI hp0 hp1, hallModel_factorisable _ _, hallModel_deterministic _ _, ?_, ?_, ?_⟩
    · simpa [mul_div_cancel₀] using hmd
    · rw [heq]; ring
    · rw [chsh_hallModelI, min_eq_left (by linarith)]; ring
  · have hp0 : 0 ≤ (2 - m) / 4 := by linarith
    have hp1 : (2 - m) / 4 ≤ 1 / 3 := by linarith
    obtain ⟨hmd, heq⟩ := hallModelII_md hp0 hp1
    refine ⟨hallModelII hp0 hp1, hallModel_factorisable _ _, hallModel_deterministic _ _, ?_, ?_, ?_⟩
    · intro x y x' y'; have := hmd x y x' y'; linarith
    · rw [heq]; ring
    · rw [chsh_hallModelII, min_eq_right (by linarith)]

/-- **The maximal CHSH value under measurement dependence `m`** is `min (2 + 3m) 4`: it bounds
every factorisable model on every `(Λ, μ)` (`abs_chsh_le_two_add_three_mul`, `abs_chsh_le_four`)
and is attained on `Fin 5`. -/
theorem isGreatest_chsh {m : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) :
    IsGreatest {E | ∃ M : HVModel (Fin 5) Measure.count, M.Factorisable ∧ M.MDBound m ∧
      E = chsh M.prob true true} (min (2 + 3 * m) 4) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hf, -, hmd, -, hE⟩ := hall_tight hm0 hm2
    exact ⟨M, hf, hmd, hE.symm⟩
  · rintro E ⟨M, hf, hmd, rfl⟩
    exact le_min (le_of_abs_le (M.abs_chsh_le_two_add_three_mul hf hmd true true))
      (le_of_abs_le (abs_chsh_le_four M.prob_isBehaviour true true))

section consequences

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

/-- Maximal violation `4` needs measurement dependence at least `2/3`: at least a third of
measurement independence (`F = 1 - m/2 ≤ 2/3`) must be given up. -/
theorem two_thirds_le_of_chsh_eq_four (M : HVModel Λ μ) (hf : M.Factorisable) {m : ℝ}
    (hm : M.MDBound m) {x₀ y₀ : Bool} (h4 : chsh M.prob x₀ y₀ = 4) : 2 / 3 ≤ m := by
  have := le_of_abs_le (M.abs_chsh_le_two_add_three_mul hf hm x₀ y₀)
  linarith

/-- Hall's singlet threshold: reaching the Tsirelson value `2√2` needs measurement dependence at
least `2(√2 - 1)/3 ≈ 0.276` (`F ≤ (4 - √2)/3 ≈ 86%`). -/
theorem singlet_threshold_le (M : HVModel Λ μ) (hf : M.Factorisable) {m : ℝ}
    (hm : M.MDBound m) {x₀ y₀ : Bool} (h : 2 * Real.sqrt 2 ≤ chsh M.prob x₀ y₀) :
    2 * (Real.sqrt 2 - 1) / 3 ≤ m := by
  have := le_of_abs_le (M.abs_chsh_le_two_add_three_mul hf hm x₀ y₀)
  linarith

end consequences

/-- The singlet threshold is attained: Table I with `p = (√2 - 1)/3` reaches `2√2` with measurement
dependence exactly `2(√2 - 1)/3`. -/
theorem exists_chsh_eq_two_sqrt_two :
    ∃ M : HVModel (Fin 5) Measure.count, M.Factorisable ∧ M.Deterministic ∧
      M.MDBound (2 * (Real.sqrt 2 - 1) / 3) ∧ chsh M.prob true true = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hp0 : 0 ≤ (Real.sqrt 2 - 1) / 3 := by linarith
  have hp1 : (Real.sqrt 2 - 1) / 3 ≤ 1 / 3 := by linarith
  refine ⟨hallModelI hp0 hp1, hallModel_factorisable _ _, hallModel_deterministic _ _, ?_, ?_⟩
  · have := (hallModelI_md hp0 hp1).1
    intro x y x' y'; have := this x y x' y'; linarith
  · rw [chsh_hallModelI]; ring

/-- **Negative test for `abs_chsh_le_two`**: measurement independence cannot be dropped. A
deterministic factorisable model (Hall's Table I at `p = 1/3`) reaches the algebraic maximum. -/
theorem exists_local_deterministic_chsh_eq_four :
    ∃ M : HVModel (Fin 5) Measure.count, M.Factorisable ∧ M.Deterministic ∧
      chsh M.prob true true = 4 := by
  refine ⟨hallModelI (p := 1 / 3) (by norm_num) le_rfl, hallModel_factorisable _ _,
    hallModel_deterministic _ _, ?_⟩
  rw [chsh_hallModelI]; norm_num

/-! ### Brans's model -/

/-- Hidden states of Brans's model: the settings and the outcomes `(x, y, a, b)`. -/
abbrev BransState := Bool × Bool × Bool × Bool

/-- **Brans's fully causal model** of an arbitrary behaviour `p`: the hidden variable carries the
settings and the outcomes, `p(λ | x, y) = [λ_{xy} = (x, y)] p(λ_{ab} | x, y)`, and each party
reads its own outcome off `λ`. -/
noncomputable def bransModel (p : Table) (hp : IsBehaviour p) : HVModel BransState Measure.count where
  dens x y l := if l.1 = x ∧ l.2.1 = y then p x y l.2.2.1 l.2.2.2 else 0
  dens_nonneg x y l := by split_ifs <;> simp [hp.1]
  dens_integrable _ _ := Integrable.of_finite
  dens_total x y := by
    rw [integral_count, ← hp.2 x y]
    simp only [Fintype.sum_prod_type]
    cases x <;> cases y <;> simp
  resp _ _ l a b := if l.2.2.1 = a ∧ l.2.2.2 = b then 1 else 0
  resp_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  resp_total _ _ l := by
    rcases l with ⟨_, _, a, b⟩
    cases a <;> cases b <;> simp only [Fintype.sum_bool] <;> norm_num
  resp_measurable _ _ _ _ := measurable_of_countable _

section brans

variable {p : Table} (hp : IsBehaviour p)

/-- **Brans (1988)**: every behaviour, signalling or not, is the behaviour of a deterministic,
factorisable hidden-variable model, once the hidden variable may determine the settings. -/
theorem brans_model :
    (bransModel p hp).prob = p ∧ (bransModel p hp).Factorisable ∧
      (bransModel p hp).Deterministic := by
  refine ⟨?_, ?_, ?_⟩
  · funext x y a b
    simp only [HVModel.prob, bransModel, integral_count, Fintype.sum_prod_type]
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  · refine ⟨fun _ l a => if l.2.2.1 = a then 1 else 0, fun _ l b => if l.2.2.2 = b then 1 else 0,
      fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun x l => ?_,
      fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun y l => ?_, fun x y l a b => ?_⟩
    · cases h : l.2.2.1 <;> simp [h]
    · cases h : l.2.2.2 <;> simp [h]
    · simp only [bransModel]; split_ifs <;> simp_all
  · intro x y l a b; simp only [bransModel]; split_ifs <;> simp

/-- Brans's model has the maximal measurement dependence `2`: distinct settings have disjoint
hidden-state supports. -/
theorem brans_mdDist {x y x' y' : Bool} (hne : (x, y) ≠ (x', y')) :
    ∫ l, |(bransModel p hp).dens x y l - (bransModel p hp).dens x' y' l| ∂Measure.count = 2 := by
  have h1 := hp.2 x y
  have h2 := hp.2 x' y'
  have n := hp.1
  simp only [Fintype.sum_bool] at h1 h2
  simp only [bransModel, integral_count, Fintype.sum_prod_type, Fintype.sum_bool]
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp at hne ⊢ <;>
    simp only [abs_of_nonneg (n _ _ _ _)] <;> linarith

end brans

end SOA.Bell
