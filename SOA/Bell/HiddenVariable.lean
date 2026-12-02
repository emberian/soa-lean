import SOA.Bell.Fine

set_option autoImplicit false

/-!
# Hidden-variable models, factorisability and measurement (in)dependence

A hidden-variable model for the CHSH scenario has a variable `λ` in a measurable space `Λ`, a
density `ρ_{xy}(λ) = p(λ | x, y)` with respect to a reference measure `μ` for each pair of
settings, and a response `p(a, b | x, y, λ)`. Its behaviour is
`p(a, b | x, y) = ∫ ρ_{xy}(λ) p(a, b | x, y, λ) dμ(λ)` (Hall 2010, eq. (1); Hall 2011, eq. (25)).
Two assumptions are kept separate and explicit:

* **factorisability** (Bell locality): `p(a, b | x, y, λ) = p(a | x, λ) p(b | y, λ)`;
* **measurement independence**: `ρ_{xy} = ρ_{x'y'}` (a.e.), i.e. `p(λ | x, y) = p(λ)`.

Measurement dependence is quantified by Hall's variational distance
`M = sup ∫ |ρ_{xy} - ρ_{x'y'}| dμ` (Hall 2010, eq. (3); Hall 2011, eq. (26)); `MDBound M m`
says `M ≤ m`.

## Main results

* `chsh_le_point`: the pointwise CHSH bound `T(λ) ≤ ∑ ρ_j(λ) - 2 · hallR ρ(λ)` for local
  responses, with Hall's lower estimate `hallR ≤ min_j ρ_j` (`hallR_le`).
* **`abs_chsh_le_two_add_three_mul`** (Hall's relaxed Bell–CHSH inequality, the case of
  local models): a factorisable model with measurement dependence at most `m` has
  `|chsh| ≤ 2 + 3 m`, for all eight CHSH expressions.
* **`abs_chsh_le_two`** (CHSH 1969 / Bell): factorisable and measurement independent ⇒
  `|chsh| ≤ 2`.
* `HVModel.ofJoint`: Fine's canonical deterministic model on the sixteen response patterns.
* **`tfae_local_joint_chsh`**: for a no-signalling behaviour, the following are equivalent:
  a factorisable measurement-independent model; a *deterministic* one (on a finite `Λ`); a global
  joint distribution; the eight CHSH inequalities (Fine 1982, Props. (1)–(3)).
* Negative tests: `prBox_not_local` (the PR box is no-signalling but has no local
  measurement-independent model), and each hypothesis of `abs_chsh_le_two` is needed:
  `exists_measIndependent_not_factorisable_chsh_eq_four` (drop factorisability) and
  `SOA.Bell.exists_local_deterministic_chsh_eq_four` in `SOA.Bell.MeasurementDependence` (drop
  measurement independence).

## Fidelity

* Hall 2011, Theorem (eqs. (38)–(39)): "If an underlying model exists, having values of
  indeterminism, signaling and measurement dependence of at most I, S and M, respectively, then
  ⟨XY⟩ + ⟨XY'⟩ + ⟨X'Y⟩ − ⟨X'Y'⟩ ≤ B(I, S, M)", with `B(0, 0, M) = 2 + 3M` for `M < 2/3`.
  `abs_chsh_le_two_add_three_mul` proves the `I = S = 0` row for the wider class of
  *factorisable* (local stochastic) models, which Hall's `I = 0` excludes; the proof is Hall's
  Appendix B (eqs. (B1)–(B6)) with the deterministic bound (B1) replaced by the bilinear bound
  `chsh_le_point`. The extra generality is formal rather than substantive: a factorisable model
  becomes deterministic with the same `M` by adjoining its local randomness to `λ` (uniformly,
  independent of the settings); handling it directly just avoids that construction. Excluded: the `I > 0`, `S > 0` rows (indeterministic and signalling models).
  The bound is stated with `|·|` and for all eight sign patterns; Hall states one pattern.
* `M` is Hall's: densities with respect to an arbitrary reference measure (Hall writes `∫ dλ`;
  "Integration is replaced by summation over discrete ranges of λ" is `μ = count`). The bound
  holds with the supremum over all pairs of settings; Hall's proof uses only the four pairs that
  differ in one party's setting (`(1,2), (3,4), (1,3), (2,4)` in his labels), and so does ours.
* Fine 1982 Prop. (3): "There exists a factorizable stochastic hidden-variables model for a
  correlation experiment if and only if there exists a deterministic hidden-variables model".
  Here as items 1 ⇔ 2 of `tfae_local_joint_chsh`.

## References

* J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics 1 (1964) 195–200 (cited as in
  Hall 2010, ref. [8]; not read).
* J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, Phys. Rev. Lett. 23 (1969) 880–884,
  doi:10.1103/PhysRevLett.23.880.
* A. Fine, Phys. Rev. Lett. 48 (1982) 291–295, doi:10.1103/PhysRevLett.48.291.
* M. J. W. Hall, *Local deterministic model of singlet state correlations based on relaxing
  measurement independence*, Phys. Rev. Lett. 105 (2010) 250404, arXiv:1007.5518,
  doi:10.1103/PhysRevLett.105.250404 (read).
* M. J. W. Hall, *Relaxed Bell inequalities and Kochen–Specker theorems*, Phys. Rev. A 84
  (2011) 022102, arXiv:1102.4467, doi:10.1103/PhysRevA.84.022102 (read; §V.B, §VII.A, App. B).
-/

namespace SOA.Bell

open MeasureTheory Finset

/-- A hidden-variable model of the CHSH scenario on `(Λ, μ)`. -/
structure HVModel (Λ : Type*) [MeasurableSpace Λ] (μ : Measure Λ) where
  /-- `ρ x y λ = p(λ | x, y)`, a density with respect to `μ`. -/
  dens : Bool → Bool → Λ → ℝ
  dens_nonneg : ∀ x y l, 0 ≤ dens x y l
  dens_integrable : ∀ x y, Integrable (dens x y) μ
  dens_total : ∀ x y, ∫ l, dens x y l ∂μ = 1
  /-- `resp x y λ a b = p(a, b | x, y, λ)`. -/
  resp : Bool → Bool → Λ → Bool → Bool → ℝ
  resp_nonneg : ∀ x y l a b, 0 ≤ resp x y l a b
  resp_total : ∀ x y l, ∑ a, ∑ b, resp x y l a b = 1
  resp_measurable : ∀ x y a b, Measurable fun l => resp x y l a b

namespace HVModel

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} (M : HVModel Λ μ)

/-- The behaviour of the model, `p(a, b | x, y) = ∫ ρ_{xy}(λ) p(a, b | x, y, λ) dμ`. -/
noncomputable def prob : Table := fun x y a b => ∫ l, M.dens x y l * M.resp x y l a b ∂μ

/-- **Factorisability** (Bell locality): `p(a, b | x, y, λ) = p(a | x, λ) p(b | y, λ)` with local
response probabilities. -/
def Factorisable : Prop :=
  ∃ (A B : Bool → Λ → Bool → ℝ), (∀ x l a, 0 ≤ A x l a) ∧ (∀ x l, ∑ a, A x l a = 1) ∧
    (∀ y l b, 0 ≤ B y l b) ∧ (∀ y l, ∑ b, B y l b = 1) ∧
    ∀ x y l a b, M.resp x y l a b = A x l a * B y l b

/-- **Determinism**: every response probability is `0` or `1`. -/
def Deterministic : Prop := ∀ x y l a b, M.resp x y l a b = 0 ∨ M.resp x y l a b = 1

/-- **Measurement independence**: `p(λ | x, y) = p(λ | x', y')` (`μ`-a.e.). -/
def MeasIndependent : Prop := ∀ x y x' y', M.dens x y =ᵐ[μ] M.dens x' y'

/-- Hall's measurement dependence is at most `m`: `∫ |ρ_{xy} - ρ_{x'y'}| dμ ≤ m` for all pairs. -/
def MDBound (m : ℝ) : Prop := ∀ x y x' y', ∫ l, |M.dens x y l - M.dens x' y' l| ∂μ ≤ m

lemma resp_le_one (x y l a b) : M.resp x y l a b ≤ 1 := by
  have h := M.resp_total x y l
  have h0 := M.resp_nonneg x y l
  simp only [Fintype.sum_bool] at h
  cases a <;> cases b <;> linarith [h0 true true, h0 true false, h0 false true, h0 false false]

lemma integrable_dens_mul_resp (x y a b) :
    Integrable (fun l => M.dens x y l * M.resp x y l a b) μ :=
  (M.dens_integrable x y).mul_bdd (c := 1) (M.resp_measurable x y a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun l => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [M.resp_nonneg x y l a b], M.resp_le_one x y l a b⟩)

omit [MeasurableSpace Λ] in
lemma _root_.SOA.Bell.integral_sum_sum {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    {f : Bool → Bool → Λ → ℝ} (hf : ∀ a b, Integrable (f a b) μ) :
    ∫ l, ∑ a, ∑ b, f a b l ∂μ = ∑ a, ∑ b, ∫ l, f a b l ∂μ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hf a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hf a b]

theorem prob_isBehaviour : IsBehaviour M.prob := by
  refine ⟨fun x y a b => integral_nonneg fun l =>
    mul_nonneg (M.dens_nonneg x y l) (M.resp_nonneg x y l a b), fun x y => ?_⟩
  have h := integral_sum_sum (f := fun a b l => M.dens x y l * M.resp x y l a b)
    (M.integrable_dens_mul_resp x y)
  simp only [prob]
  rw [← h, ← M.dens_total x y]
  congr 1; funext l
  simp only [← Finset.mul_sum, M.resp_total x y l, mul_one]

/-- The correlator at `λ`: `∑ sgn a · sgn b · p(a, b | x, y, λ)`. -/
def corrAt (x y : Bool) (l : Λ) : ℝ := ∑ a, ∑ b, sgn a * sgn b * M.resp x y l a b

lemma corrAt_eq (x y : Bool) (l : Λ) :
    M.corrAt x y l = M.resp x y l true true - M.resp x y l true false - M.resp x y l false true +
      M.resp x y l false false := by
  simp [corrAt]; ring

lemma integrable_dens_mul_corrAt (x y) :
    Integrable (fun l => M.dens x y l * M.corrAt x y l) μ := by
  have hi := M.integrable_dens_mul_resp x y
  have : (fun l => M.dens x y l * M.corrAt x y l) = fun l =>
      M.dens x y l * M.resp x y l true true - M.dens x y l * M.resp x y l true false -
        M.dens x y l * M.resp x y l false true + M.dens x y l * M.resp x y l false false := by
    funext l; rw [corrAt_eq]; ring
  rw [this]
  exact (((hi _ _).sub (hi _ _)).sub (hi _ _)).add (hi _ _)

lemma corr_prob (x y : Bool) : corr M.prob x y = ∫ l, M.dens x y l * M.corrAt x y l ∂μ := by
  have h := integral_sum_sum (μ := μ)
    (f := fun a b l => sgn a * sgn b * (M.dens x y l * M.resp x y l a b))
    fun a b => (M.integrable_dens_mul_resp x y a b).const_mul _
  simp only [integral_const_mul] at h
  have e : (fun l => M.dens x y l * M.corrAt x y l) =
      fun l => ∑ a, ∑ b, sgn a * sgn b * (M.dens x y l * M.resp x y l a b) := by
    funext l; simp only [corrAt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, h]
  rfl

/-- The CHSH integrand. -/
def chshAt (x₀ y₀ : Bool) (l : Λ) : ℝ :=
  ∑ x, ∑ y, chshSign x₀ y₀ x y * (M.dens x y l * M.corrAt x y l)

lemma chsh_prob (x₀ y₀ : Bool) : chsh M.prob x₀ y₀ = ∫ l, M.chshAt x₀ y₀ l ∂μ := by
  have hi : ∀ x y, Integrable (fun l => chshSign x₀ y₀ x y * (M.dens x y l * M.corrAt x y l)) μ :=
    fun x y => (M.integrable_dens_mul_corrAt x y).const_mul _
  have h := integral_sum_sum hi
  simp only [integral_const_mul] at h
  simp only [chsh, chshAt, corr_prob]
  exact h.symm

end HVModel

/-! ### The pointwise bound -/

/-- Hall's lower estimate of `min(w, x, y, z)` (Hall 2011, eq. (B6)). -/
noncomputable def hallR (w x y z : ℝ) : ℝ :=
  (w + x + y + z) / 4 - |w - x| / 4 - |y - z| / 4 - |w - y| / 2 - |x - z| / 2

lemma hallR_le (w x y z : ℝ) :
    hallR w x y z ≤ w ∧ hallR w x y z ≤ x ∧ hallR w x y z ≤ y ∧ hallR w x y z ≤ z := by
  unfold hallR
  have := le_abs_self (w - x); have := neg_abs_le (w - x)
  have := le_abs_self (y - z); have := neg_abs_le (y - z)
  have := le_abs_self (w - y); have := neg_abs_le (w - y)
  have := le_abs_self (x - z); have := neg_abs_le (x - z)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma mul_le_abs {c B : ℝ} (hB : |B| ≤ 1) : c * B ≤ |c| := by
  calc c * B ≤ |c * B| := le_abs_self _
    _ = |c| * |B| := abs_mul _ _
    _ ≤ |c| * 1 := by gcongr
    _ = |c| := mul_one _

/-- **The pointwise CHSH bound for local responses**: for weights `P₁, …, P₄ ≥ 0` and local
expectations in `[-1, 1]`, `P₁AB + P₂AB' + P₃A'B - P₄A'B' ≤ ∑ Pⱼ - 2r` whenever `r ≤ Pⱼ` for all
`j`. With `r = min Pⱼ` and `±1` values this is Hall's (B1)–(B2); the bilinear form extends it to
stochastic local responses. -/
theorem chsh_le_point {P₁ P₂ P₃ P₄ A A' B B' r : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂) (h₃ : 0 ≤ P₃)
    (h₄ : 0 ≤ P₄) (hA : |A| ≤ 1) (hA' : |A'| ≤ 1) (hB : |B| ≤ 1) (hB' : |B'| ≤ 1)
    (r₁ : r ≤ P₁) (r₂ : r ≤ P₂) (r₃ : r ≤ P₃) (r₄ : r ≤ P₄) :
    P₁ * A * B + P₂ * A * B' + P₃ * A' * B - P₄ * A' * B' ≤ P₁ + P₂ + P₃ + P₄ - 2 * r := by
  have e : P₁ * A * B + P₂ * A * B' + P₃ * A' * B - P₄ * A' * B' =
      (P₁ * B + P₂ * B') * A + (P₃ * B - P₄ * B') * A' := by ring
  rw [e]
  have k1 := mul_le_abs (c := P₁ * B + P₂ * B') hA
  have k2 := mul_le_abs (c := P₃ * B - P₄ * B') hA'
  have hB1 := abs_le.1 hB
  have m13 := mul_le_abs (c := P₁ - P₃) hB
  have m24 := mul_le_abs (c := P₂ - P₄) hB'
  have m13' := mul_le_abs (c := P₃ - P₁) hB
  have m24' := mul_le_abs (c := P₄ - P₂) hB'
  have hB'1 := abs_le.1 hB'
  rw [abs_sub_comm] at m13' m24'
  -- `|P₂ - P₄| ≤ P₂ + P₄ - 2r` and `|P₁ - P₃| ≤ P₁ + P₃ - 2r`
  have a24 : |P₂ - P₄| ≤ P₂ + P₄ - 2 * r := abs_le.2 ⟨by linarith, by linarith⟩
  have a13 : |P₁ - P₃| ≤ P₁ + P₃ - 2 * r := abs_le.2 ⟨by linarith, by linarith⟩
  have nB1 : (P₁ + P₃) * B ≤ P₁ + P₃ := by nlinarith
  have nB2 : -((P₁ + P₃) * B) ≤ P₁ + P₃ := by nlinarith
  have nB3 : (P₂ + P₄) * B' ≤ P₂ + P₄ := by nlinarith
  have nB4 : -((P₂ + P₄) * B') ≤ P₂ + P₄ := by nlinarith
  rcases abs_cases (P₁ * B + P₂ * B') with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases abs_cases (P₃ * B - P₄ * B') with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1] at k1 <;> rw [e2] at k2 <;> nlinarith

/-! ### Hall's relaxed CHSH inequality for local models -/

section hall

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

/-- Integrating the pointwise bound. -/
lemma integral_le_two_add_three_mul {P₁ P₂ P₃ P₄ T : Λ → ℝ} {m : ℝ}
    (i₁ : Integrable P₁ μ) (i₂ : Integrable P₂ μ) (i₃ : Integrable P₃ μ) (i₄ : Integrable P₄ μ)
    (iT : Integrable T μ) (t₁ : ∫ l, P₁ l ∂μ = 1) (t₂ : ∫ l, P₂ l ∂μ = 1)
    (t₃ : ∫ l, P₃ l ∂μ = 1) (t₄ : ∫ l, P₄ l ∂μ = 1)
    (hT : ∀ l, T l ≤ P₁ l + P₂ l + P₃ l + P₄ l - 2 * hallR (P₁ l) (P₂ l) (P₃ l) (P₄ l))
    (d₁₂ : ∫ l, |P₁ l - P₂ l| ∂μ ≤ m) (d₃₄ : ∫ l, |P₃ l - P₄ l| ∂μ ≤ m)
    (d₁₃ : ∫ l, |P₁ l - P₃ l| ∂μ ≤ m) (d₂₄ : ∫ l, |P₂ l - P₄ l| ∂μ ≤ m) :
    ∫ l, T l ∂μ ≤ 2 + 3 * m := by
  have e : ∀ l, P₁ l + P₂ l + P₃ l + P₄ l - 2 * hallR (P₁ l) (P₂ l) (P₃ l) (P₄ l) =
      (1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l) + (1 / 2) * |P₁ l - P₂ l| +
        (1 / 2) * |P₃ l - P₄ l| + |P₁ l - P₃ l| + |P₂ l - P₄ l| := by
    intro l; unfold hallR; ring
  have a₁₂ : Integrable (fun l => |P₁ l - P₂ l|) μ := (i₁.sub i₂).abs
  have a₃₄ : Integrable (fun l => |P₃ l - P₄ l|) μ := (i₃.sub i₄).abs
  have a₁₃ : Integrable (fun l => |P₁ l - P₃ l|) μ := (i₁.sub i₃).abs
  have a₂₄ : Integrable (fun l => |P₂ l - P₄ l|) μ := (i₂.sub i₄).abs
  have i₁₂ : Integrable (fun l => P₁ l + P₂ l) μ := i₁.add i₂
  have i₁₂₃ : Integrable (fun l => P₁ l + P₂ l + P₃ l) μ := i₁₂.add i₃
  have iS : Integrable (fun l => P₁ l + P₂ l + P₃ l + P₄ l) μ := i₁₂₃.add i₄
  have g₁ : Integrable (fun l => (1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l)) μ := iS.const_mul _
  have b₁₂ : Integrable (fun l => (1 / 2) * |P₁ l - P₂ l|) μ := a₁₂.const_mul _
  have b₃₄ : Integrable (fun l => (1 / 2) * |P₃ l - P₄ l|) μ := a₃₄.const_mul _
  have g₂ : Integrable (fun l => (1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l) +
      (1 / 2) * |P₁ l - P₂ l|) μ := g₁.add b₁₂
  have g₃ : Integrable (fun l => (1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l) +
      (1 / 2) * |P₁ l - P₂ l| + (1 / 2) * |P₃ l - P₄ l|) μ := g₂.add b₃₄
  have g₄ : Integrable (fun l => (1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l) +
      (1 / 2) * |P₁ l - P₂ l| + (1 / 2) * |P₃ l - P₄ l| + |P₁ l - P₃ l|) μ := g₃.add a₁₃
  calc ∫ l, T l ∂μ
      ≤ ∫ l, ((1 / 2) * (P₁ l + P₂ l + P₃ l + P₄ l) + (1 / 2) * |P₁ l - P₂ l| +
          (1 / 2) * |P₃ l - P₄ l| + |P₁ l - P₃ l| + |P₂ l - P₄ l|) ∂μ := by
        exact integral_mono iT (g₄.add a₂₄) fun l => (hT l).trans_eq (e l)
    _ = (1 / 2) * (1 + 1 + 1 + 1) + (1 / 2) * ∫ l, |P₁ l - P₂ l| ∂μ +
          (1 / 2) * ∫ l, |P₃ l - P₄ l| ∂μ + ∫ l, |P₁ l - P₃ l| ∂μ + ∫ l, |P₂ l - P₄ l| ∂μ := by
        rw [integral_add g₄ a₂₄, integral_add g₃ a₁₃, integral_add g₂ b₃₄, integral_add g₁ b₁₂,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_add i₁₂₃ i₄,
          integral_add i₁₂ i₃, integral_add i₁ i₂, t₁, t₂, t₃, t₄]
    _ ≤ 2 + 3 * m := by linarith

namespace HVModel

variable (M : HVModel Λ μ)

lemma integrable_chshAt (x₀ y₀ : Bool) : Integrable (M.chshAt x₀ y₀) μ := by
  unfold chshAt
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    (M.integrable_dens_mul_corrAt x y).const_mul _

/-- Local expectations of a factorisable model. -/
lemma corrAt_eq_of_factorisable {A B : Bool → Λ → Bool → ℝ}
    (hf : ∀ x y l a b, M.resp x y l a b = A x l a * B y l b) (x y : Bool) (l : Λ) :
    M.corrAt x y l = (∑ a, sgn a * A x l a) * (∑ b, sgn b * B y l b) := by
  simp only [corrAt, hf, Fintype.sum_bool]; ring

omit [MeasurableSpace Λ] in
private lemma abs_local_le_one {A : Λ → Bool → ℝ} {l : Λ} (h0 : ∀ a, 0 ≤ A l a) (h1 : ∑ a, A l a = 1) :
    |∑ a, sgn a * A l a| ≤ 1 := by
  simp only [Fintype.sum_bool, sgn_true, sgn_false] at h1 ⊢
  rw [abs_le]; constructor <;> linarith [h0 true, h0 false]

/-- One CHSH expression, from above, for a factorisable model with measurement dependence
at most `m`. -/
lemma chsh_le_two_add_three_mul (hf : M.Factorisable) {m : ℝ} (hm : M.MDBound m)
    (x₀ y₀ : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    s * chsh M.prob x₀ y₀ ≤ 2 + 3 * m := by
  obtain ⟨A, B, hA0, hA1, hB0, hB1, hAB⟩ := hf
  set a : Bool → Λ → ℝ := fun x l => s * ∑ a, sgn a * A x l a
  set b : Bool → Λ → ℝ := fun y l => ∑ b, sgn b * B y l b
  have ha : ∀ x l, |a x l| ≤ 1 := fun x l => by
    simp only [a, abs_mul]
    rcases hs with rfl | rfl <;> simpa using abs_local_le_one (hA0 x l) (hA1 x l)
  have hb : ∀ y l, |b y l| ≤ 1 := fun y l => abs_local_le_one (hB0 y l) (hB1 y l)
  have hT : ∀ l, s * M.chshAt x₀ y₀ l =
      ∑ x, ∑ y, chshSign x₀ y₀ x y * (M.dens x y l * (a x l * b y l)) := fun l => by
    simp only [chshAt, M.corrAt_eq_of_factorisable hAB, a, b, Fintype.sum_bool]
    ring
  have iT : Integrable (fun l => s * M.chshAt x₀ y₀ l) μ := (M.integrable_chshAt x₀ y₀).const_mul s
  rw [M.chsh_prob, ← integral_const_mul]
  have i := M.dens_integrable
  have t := M.dens_total
  have n := M.dens_nonneg
  cases x₀ <;> cases y₀
  · -- minus on `(false, false)`
    refine integral_le_two_add_three_mul (i true true) (i true false) (i false true)
      (i false false) iT (t _ _) (t _ _) (t _ _) (t _ _) (fun l => ?_) (hm _ _ _ _) (hm _ _ _ _)
      (hm _ _ _ _) (hm _ _ _ _)
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hallR_le (M.dens true true l) (M.dens true false l)
      (M.dens false true l) (M.dens false false l)
    rw [hT]; simp only [Fintype.sum_bool, chshSign]; simp only [Bool.true_eq_false, 
      and_self, and_false, and_true, ite_false, ite_true]
    have := chsh_le_point (n true true l) (n true false l) (n false true l) (n false false l)
      (ha true l) (ha false l) (hb true l) (hb false l) r₁ r₂ r₃ r₄
    linarith
  · -- minus on `(false, true)`
    refine integral_le_two_add_three_mul (i true false) (i true true) (i false false)
      (i false true) iT (t _ _) (t _ _) (t _ _) (t _ _) (fun l => ?_) (hm _ _ _ _) (hm _ _ _ _)
      (hm _ _ _ _) (hm _ _ _ _)
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hallR_le (M.dens true false l) (M.dens true true l)
      (M.dens false false l) (M.dens false true l)
    rw [hT]; simp only [Fintype.sum_bool, chshSign]; simp only [Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_false, and_true, ite_false, ite_true]
    have := chsh_le_point (n true false l) (n true true l) (n false false l) (n false true l)
      (ha true l) (ha false l) (hb false l) (hb true l) r₁ r₂ r₃ r₄
    linarith
  · -- minus on `(true, false)`
    refine integral_le_two_add_three_mul (i false true) (i false false) (i true true)
      (i true false) iT (t _ _) (t _ _) (t _ _) (t _ _) (fun l => ?_) (hm _ _ _ _) (hm _ _ _ _)
      (hm _ _ _ _) (hm _ _ _ _)
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hallR_le (M.dens false true l) (M.dens false false l)
      (M.dens true true l) (M.dens true false l)
    rw [hT]; simp only [Fintype.sum_bool, chshSign]; simp only [Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_false, and_true, ite_false, ite_true]
    have := chsh_le_point (n false true l) (n false false l) (n true true l) (n true false l)
      (ha false l) (ha true l) (hb true l) (hb false l) r₁ r₂ r₃ r₄
    linarith
  · -- minus on `(true, true)`: the canonical expression
    refine integral_le_two_add_three_mul (i false false) (i false true) (i true false)
      (i true true) iT (t _ _) (t _ _) (t _ _) (t _ _) (fun l => ?_) (hm _ _ _ _) (hm _ _ _ _)
      (hm _ _ _ _) (hm _ _ _ _)
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hallR_le (M.dens false false l) (M.dens false true l)
      (M.dens true false l) (M.dens true true l)
    rw [hT]; simp only [Fintype.sum_bool, chshSign]; simp only [Bool.false_eq_true,
      and_self, and_false, and_true, ite_false, ite_true]
    have := chsh_le_point (n false false l) (n false true l) (n true false l) (n true true l)
      (ha false l) (ha true l) (hb false l) (hb true l) r₁ r₂ r₃ r₄
    linarith

/-- **Hall's relaxed Bell–CHSH inequality for local models** (Hall 2011, Theorem, row
`I = S = 0`; Hall 2010, eq. (11) optimality): a factorisable model whose measurement dependence
is at most `m` satisfies `|chsh| ≤ 2 + 3m` for every CHSH expression. -/
theorem abs_chsh_le_two_add_three_mul (hf : M.Factorisable) {m : ℝ} (hm : M.MDBound m)
    (x₀ y₀ : Bool) : |chsh M.prob x₀ y₀| ≤ 2 + 3 * m := by
  rw [abs_le]
  have h1 := M.chsh_le_two_add_three_mul hf hm x₀ y₀ 1 (Or.inl rfl)
  have h2 := M.chsh_le_two_add_three_mul hf hm x₀ y₀ (-1) (Or.inr rfl)
  constructor <;> linarith

lemma mdBound_zero_of_measIndependent (hmi : M.MeasIndependent) : M.MDBound 0 := by
  intro x y x' y'
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  · filter_upwards [hmi x y x' y'] with l hl
    simp [hl]

/-- **The CHSH inequality** (Clauser–Horne–Shimony–Holt 1969, from Bell 1964): a factorisable,
measurement-independent hidden-variable model satisfies all eight CHSH inequalities. -/
theorem abs_chsh_le_two (hf : M.Factorisable) (hmi : M.MeasIndependent) (x₀ y₀ : Bool) :
    |chsh M.prob x₀ y₀| ≤ 2 := by
  simpa using M.abs_chsh_le_two_add_three_mul hf (M.mdBound_zero_of_measIndependent hmi) x₀ y₀

/-- A factorisable, measurement-independent model never signals. -/
theorem noSignalling_prob (hf : M.Factorisable) (hmi : M.MeasIndependent) :
    NoSignalling M.prob := by
  obtain ⟨A, B, -, hA1, -, hB1, hAB⟩ := hf
  have hi := M.integrable_dens_mul_resp
  have key : ∀ x y x' y' (f : Λ → ℝ), Integrable (fun l => M.dens x y l * f l) μ →
      ∫ l, M.dens x y l * f l ∂μ = ∫ l, M.dens x' y' l * f l ∂μ := fun x y x' y' f _ =>
    integral_congr_ae (by filter_upwards [hmi x y x' y'] with l hl; simp [hl])
  constructor
  · intro x a
    simp only [prob, Fintype.sum_bool]
    rw [← integral_add (hi _ _ _ _) (hi _ _ _ _), ← integral_add (hi _ _ _ _) (hi _ _ _ _)]
    have e : ∀ y, (fun l => M.dens x y l * M.resp x y l a true + M.dens x y l * M.resp x y l a false)
        = fun l => M.dens x y l * A x l a := fun y => by
      funext l; have := hB1 y l; simp only [Fintype.sum_bool] at this
      rw [hAB, hAB]; linear_combination (M.dens x y l * A x l a) * this
    rw [e, e]
    exact key x false x true _ (by rw [← e]; exact (hi _ _ _ _).add (hi _ _ _ _))
  · intro y b
    simp only [prob, Fintype.sum_bool]
    rw [← integral_add (hi _ _ _ _) (hi _ _ _ _), ← integral_add (hi _ _ _ _) (hi _ _ _ _)]
    have e : ∀ x, (fun l => M.dens x y l * M.resp x y l true b + M.dens x y l * M.resp x y l false b)
        = fun l => M.dens x y l * B y l b := fun x => by
      funext l; have := hA1 x l; simp only [Fintype.sum_bool] at this
      rw [hAB, hAB]; linear_combination (M.dens x y l * B y l b) * this
    rw [e, e]
    exact key false y true y _ (by rw [← e]; exact (hi _ _ _ _).add (hi _ _ _ _))

end HVModel

end hall

/-! ### Fine's canonical deterministic model -/

/-- The sixteen response patterns `(a₀, a₁, b₀, b₁)`. -/
abbrev Pattern := Bool × Bool × Bool × Bool

/-- Fine's canonical deterministic model of a global joint `J` (Fine 1982, the paragraph after
eq. (3)): `Λ` is the set of sixteen response patterns, `ρ = J` for every pair of settings, and
`A_x(λ) = λ_{a_x}`, `B_y(λ) = λ_{b_y}`. -/
noncomputable def HVModel.ofJoint (J : Bool → Bool → Bool → Bool → ℝ)
    (h0 : ∀ a₀ a₁ b₀ b₁, 0 ≤ J a₀ a₁ b₀ b₁) (h1 : ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, J a₀ a₁ b₀ b₁ = 1) :
    HVModel Pattern Measure.count where
  dens _ _ l := J l.1 l.2.1 l.2.2.1 l.2.2.2
  dens_nonneg _ _ l := h0 _ _ _ _
  dens_integrable _ _ := Integrable.of_finite
  dens_total _ _ := by simpa [Fintype.sum_prod_type] using h1
  resp x y l a b := if pick x l.1 l.2.1 = a ∧ pick y l.2.2.1 l.2.2.2 = b then 1 else 0
  resp_nonneg _ _ _ _ _ := by split_ifs <;> norm_num
  resp_total x y l := by
    rcases l with ⟨a₀, a₁, b₀, b₁⟩
    cases x <;> cases y <;> cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
      simp only [pick, Fintype.sum_bool] <;> norm_num
  resp_measurable _ _ _ _ := measurable_of_countable _

namespace HVModel

variable {J : Bool → Bool → Bool → Bool → ℝ} (h0 : ∀ a₀ a₁ b₀ b₁, 0 ≤ J a₀ a₁ b₀ b₁)
  (h1 : ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, J a₀ a₁ b₀ b₁ = 1)

theorem ofJoint_prob : (ofJoint J h0 h1).prob = jointMarg J := by
  funext x y a b
  simp only [prob, ofJoint, integral_count, Fintype.sum_prod_type, jointMarg, mul_ite, mul_one,
    mul_zero]

theorem ofJoint_factorisable : (ofJoint J h0 h1).Factorisable := by
  refine ⟨fun x l a => if pick x l.1 l.2.1 = a then 1 else 0,
    fun y l b => if pick y l.2.2.1 l.2.2.2 = b then 1 else 0,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun x l => ?_, fun _ _ _ => by dsimp only; split_ifs <;> norm_num, fun y l => ?_,
    fun x y l a b => ?_⟩
  · cases h : pick x l.1 l.2.1 <;> simp [h]
  · cases h : pick y l.2.2.1 l.2.2.2 <;> simp [h]
  · simp only [ofJoint]; split_ifs <;> simp_all

theorem ofJoint_deterministic : (ofJoint J h0 h1).Deterministic := by
  intro x y l a b; simp only [ofJoint]; split_ifs <;> simp

theorem ofJoint_measIndependent : (ofJoint J h0 h1).MeasIndependent :=
  fun _ _ _ _ => Filter.EventuallyEq.rfl

end HVModel

/-! ### The equivalence -/

/-- A factorisable, measurement-independent model of `p` exists (on some measurable space). -/
def IsLocal (p : Table) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (μ : Measure Λ) (M : HVModel Λ μ),
    M.Factorisable ∧ M.MeasIndependent ∧ M.prob = p

/-- A deterministic, factorisable, measurement-independent model of `p` exists on a finite
`Λ` with the counting measure. -/
def IsLocalDeterministic (p : Table) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : MeasurableSpace Λ) (_ : MeasurableSingletonClass Λ)
    (M : HVModel Λ Measure.count),
    M.Factorisable ∧ M.Deterministic ∧ M.MeasIndependent ∧ M.prob = p

/-- **Bell locality, joint distributions and CHSH coincide** (Fine 1982, Props. (1)–(3)). For a
no-signalling behaviour the following are equivalent: (1) a factorisable measurement-independent
hidden-variable model; (2) a deterministic one with finitely many hidden states; (3) a global
joint distribution of `A₀, A₁, B₀, B₁`; (4) all eight CHSH inequalities. -/
theorem tfae_local_joint_chsh {p : Table} (hb : IsBehaviour p) (hns : NoSignalling p) :
    List.TFAE [IsLocal p, IsLocalDeterministic p, ∃ J, IsGlobalJoint p J,
      ∀ x₀ y₀, |chsh p x₀ y₀| ≤ 2] := by
  tfae_have 1 → 4 := by
    rintro ⟨Λ, _, μ, M, hf, hmi, rfl⟩
    exact M.abs_chsh_le_two hf hmi
  tfae_have 4 → 3 := (exists_isGlobalJoint_iff_chsh hb hns).2
  tfae_have 3 → 2 := by
    rintro ⟨J, hJ0, rfl⟩
    have h1 : ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, J a₀ a₁ b₀ b₁ = 1 := by
      have := hb.2 false false
      simpa [jointMarg_ff, Fintype.sum_bool, add_assoc, add_comm, add_left_comm] using this
    exact ⟨Pattern, inferInstance, inferInstance, inferInstance, HVModel.ofJoint J hJ0 h1,
      HVModel.ofJoint_factorisable hJ0 h1, HVModel.ofJoint_deterministic hJ0 h1,
      HVModel.ofJoint_measIndependent hJ0 h1, HVModel.ofJoint_prob hJ0 h1⟩
  tfae_have 2 → 1 := by
    rintro ⟨Λ, _, _, _, M, hf, -, hmi, hp⟩
    exact ⟨Λ, _, _, M, hf, hmi, hp⟩
  tfae_finish

/-- **The PR box is no-signalling but not local**: no factorisable, measurement-independent
model on any measurable space reproduces it. -/
theorem prBox_not_local : ¬ IsLocal prBox := by
  rintro ⟨Λ, _, μ, M, hf, hmi, hp⟩
  have := M.abs_chsh_le_two hf hmi true true
  rw [hp, chsh_prBox] at this
  norm_num at this

/-- Negative test (factorisability is needed in `abs_chsh_le_two`): with a single hidden state
and the PR box as the response, the model is measurement independent and reaches `4`. -/
theorem exists_measIndependent_not_factorisable_chsh_eq_four :
    ∃ M : HVModel Unit Measure.count, M.MeasIndependent ∧ ¬ M.Factorisable ∧
      chsh M.prob true true = 4 := by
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
  refine ⟨M, fun _ _ _ _ => Filter.EventuallyEq.rfl, fun hf => ?_, by rw [hp, chsh_prBox]⟩
  have := M.abs_chsh_le_two hf (fun _ _ _ _ => Filter.EventuallyEq.rfl) true true
  rw [hp, chsh_prBox] at this
  norm_num at this

end SOA.Bell
