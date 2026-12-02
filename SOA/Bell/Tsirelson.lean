import SOA.Bell.Behaviour

set_option autoImplicit false

/-!
# Quantum behaviours and Tsirelson's bound

A quantum model of the CHSH scenario, in the commuting-operator form: a real `*`-algebra `R`
(for instance complex `n × n` matrices, or `B(H)`), a state `ω` (an `ℝ`-linear functional with
`ω 1 = 1` and `ω (x⋆ x) ≥ 0`), and `±1`-valued observables `A₀, A₁` for Alice and `B₀, B₁` for
Bob (self-adjoint involutions) with `[A_x, B_y] = 0`. Its behaviour is
`p(a, b | x, y) = ω(P_a(A_x) P_b(B_y))` with spectral projections `P_±(X) = (1 ± X)/2`.

## Main results

* `QuantumModel.prob_isBehaviour`, `QuantumModel.prob_noSignalling`,
  `QuantumModel.corr_prob`: a quantum model gives a no-signalling behaviour with correlators
  `⟨A_x B_y⟩ = ω(A_x B_y)`.
* `sos_identity`: the sum-of-squares identity
  `(√2 A₀ - B₀ - B₁)² + (√2 A₁ - B₀ + B₁)² = 8 - 2√2 (A₀B₀ + A₀B₁ + A₁B₀ - A₁B₁)`.
* **`QuantumModel.abs_chsh_le`** (Tsirelson 1980): `|chsh p x₀ y₀| ≤ 2√2` for every CHSH
  expression of a quantum behaviour.
* **`tsirelson_attained`**: the two-qubit model (maximally entangled state, `A₀ = Z`, `A₁ = X`,
  `B₀ = (Z + X)/√2`, `B₁ = (Z - X)/√2`) reaches `2√2`.
* `prBox_not_quantum`: the PR box (CHSH value `4`) is no quantum behaviour.

## Fidelity

* Tsirelson's theorem in the CHSH case: the maximum of
  `⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩` over quantum models is `2√2`. Proved in the
  commuting-operator framework (which contains the tensor-product one), for `±1` observables
  (two-outcome projective measurements; POVMs are excluded here, since a two-outcome POVM's
  `E_+ - E_-` is a contraction, not an involution). The proof is the standard sum of squares, not
  Tsirelson's original Grothendieck-inequality argument.
* The attaining model is computed on `ℝ⁴ = ℝ² ⊗ ℝ²`: all operators are real, and the state
  `ψ = (|00⟩ + |11⟩)/√2` gives `ω(σ ⊗ τ) = (1/2) ∑ σᵢⱼ τᵢⱼ`.
* Negative test: the PR box shows that no-signalling alone does not imply the bound.
* Non-vacuity: `tsirelson_attained` satisfies every hypothesis and makes the bound an equality.

## References

* B. S. Cirel'son, *Quantum generalizations of Bell's inequality*, Lett. Math. Phys. 4 (1980)
  93–100, doi:10.1007/BF00417500 (metadata verified via Crossref; not read).
* S. Popescu, D. Rohrlich, Found. Phys. 24 (1994) 379–385, doi:10.1007/BF02058098.
* M. J. W. Hall, Phys. Rev. A 84 (2011) 022102, arXiv:1102.4467, §VI (the singlet correlations
  `-x·y`, read).
-/

namespace SOA.Bell

open Finset

/-- A quantum model of the CHSH scenario on a real `*`-algebra `R`. -/
structure QuantumModel (R : Type*) [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R] where
  /-- The state. -/
  state : R →ₗ[ℝ] ℝ
  state_one : state 1 = 1
  state_pos : ∀ x, 0 ≤ state (star x * x)
  /-- Alice's observables. -/
  A : Bool → R
  /-- Bob's observables. -/
  B : Bool → R
  A_sa : ∀ x, star (A x) = A x
  A_sq : ∀ x, A x * A x = 1
  B_sa : ∀ y, star (B y) = B y
  B_sq : ∀ y, B y * B y = 1
  comm : ∀ x y, B y * A x = A x * B y

section algebra

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

/-- The spectral projection `P_s(X) = (1 + s X)/2` for `s = ±1`. -/
noncomputable def specProj (s : ℝ) (X : R) : R := (1 / 2 : ℝ) • (1 + s • X)

omit [StarRing R] [StarModule ℝ R] in
lemma sum_specProj (X : R) : ∑ a, specProj (sgn a) X = 1 := by
  simp only [Fintype.sum_bool, specProj, sgn_true, sgn_false]
  rw [← smul_add]
  match_scalars <;> norm_num

omit [StarRing R] [StarModule ℝ R] in
lemma sum_sgn_smul_specProj (X : R) : ∑ a, sgn a • specProj (sgn a) X = X := by
  simp only [Fintype.sum_bool, specProj, sgn_true, sgn_false]
  match_scalars <;> norm_num

omit [StarRing R] [StarModule ℝ R] in
lemma specProj_mul_self {X : R} (hX : X * X = 1) (a : Bool) :
    specProj (sgn a) X * specProj (sgn a) X = specProj (sgn a) X := by
  cases a <;>
  · simp only [specProj, sgn_true, sgn_false, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      one_mul, mul_one, hX]
    match_scalars <;> norm_num

lemma star_specProj {X : R} (hX : star X = X) (s : ℝ) : star (specProj s X) = specProj s X := by
  simp [specProj, star_add, star_smul, hX]

omit [StarRing R] [StarModule ℝ R] in
lemma specProj_comm {X Y : R} (h : Y * X = X * Y) (s t : ℝ) :
    specProj t Y * specProj s X = specProj s X * specProj t Y := by
  simp only [specProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h]
  match_scalars <;> ring

omit [StarRing R] [StarModule ℝ R] in
/-- **The sum-of-squares identity** behind Tsirelson's bound. -/
theorem sos_identity {A₀ A₁ B₀ B₁ : R} (hA0 : A₀ * A₀ = 1) (hA1 : A₁ * A₁ = 1)
    (hB0 : B₀ * B₀ = 1) (hB1 : B₁ * B₁ = 1) (c00 : B₀ * A₀ = A₀ * B₀) (c01 : B₁ * A₀ = A₀ * B₁)
    (c10 : B₀ * A₁ = A₁ * B₀) (c11 : B₁ * A₁ = A₁ * B₁) :
    (Real.sqrt 2 • A₀ - (B₀ + B₁)) * (Real.sqrt 2 • A₀ - (B₀ + B₁)) +
        (Real.sqrt 2 • A₁ - (B₀ - B₁)) * (Real.sqrt 2 • A₁ - (B₀ - B₁)) =
      (8 : ℝ) • (1 : R) - (2 * Real.sqrt 2) • (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hA0, hA1, hB0,
    hB1, c00, c01, c10, c11]
  match_scalars <;> nlinarith [hc]

/-- **Tsirelson's bound**, canonical form: for a state and commuting `±1` observables,
`ω(A₀B₀ + A₀B₁ + A₁B₀ - A₁B₁) ≤ 2√2`. -/
theorem tsirelson_le (ω : R →ₗ[ℝ] ℝ) (h1 : ω 1 = 1) (hpos : ∀ x, 0 ≤ ω (star x * x))
    {A₀ A₁ B₀ B₁ : R} (sA0 : star A₀ = A₀) (sA1 : star A₁ = A₁) (sB0 : star B₀ = B₀)
    (sB1 : star B₁ = B₁) (hA0 : A₀ * A₀ = 1) (hA1 : A₁ * A₁ = 1)
    (hB0 : B₀ * B₀ = 1) (hB1 : B₁ * B₁ = 1) (c00 : B₀ * A₀ = A₀ * B₀) (c01 : B₁ * A₀ = A₀ * B₁)
    (c10 : B₀ * A₁ = A₁ * B₀) (c11 : B₁ * A₁ = A₁ * B₁) :
    ω (A₀ * B₀) + ω (A₀ * B₁) + ω (A₁ * B₀) - ω (A₁ * B₁) ≤ 2 * Real.sqrt 2 := by
  set X := Real.sqrt 2 • A₀ - (B₀ + B₁)
  set Y := Real.sqrt 2 • A₁ - (B₀ - B₁)
  have sX : star X = X := by simp [X, star_sub, star_add, star_smul, sA0, sB0, sB1]
  have sY : star Y = Y := by simp [Y, star_sub, star_smul, sA1, sB0, sB1]
  have hX := hpos X
  have hY := hpos Y
  rw [sX] at hX; rw [sY] at hY
  have e := congrArg ω (sos_identity hA0 hA1 hB0 hB1 c00 c01 c10 c11)
  rw [map_add] at e
  simp only [map_sub, map_smul, map_add, h1, smul_eq_mul] at e
  have hs : 0 < Real.sqrt 2 := by positivity
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

end algebra

namespace QuantumModel

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R] (Q : QuantumModel R)

/-- The behaviour `p(a, b | x, y) = ω(P_a(A_x) P_b(B_y))`. -/
noncomputable def prob : Table := fun x y a b =>
  Q.state (specProj (sgn a) (Q.A x) * specProj (sgn b) (Q.B y))

theorem prob_isBehaviour : IsBehaviour Q.prob := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · set P := specProj (sgn a) (Q.A x)
    set P' := specProj (sgn b) (Q.B y)
    have hc : P' * P = P * P' := specProj_comm (Q.comm x y) _ _
    have e : star (P * P') * (P * P') = P * P' := by
      rw [star_mul, star_specProj (Q.B_sa y), star_specProj (Q.A_sa x)]
      calc P' * P * (P * P') = P' * (P * P) * P' := by noncomm_ring
        _ = P' * P * P' := by rw [specProj_mul_self (Q.A_sq x)]
        _ = P * P' * P' := by rw [hc]
        _ = P * (P' * P') := by noncomm_ring
        _ = P * P' := by rw [specProj_mul_self (Q.B_sq y)]
    have := Q.state_pos (P * P')
    rw [e] at this
    exact this
  · simp only [prob, ← map_sum, ← Finset.mul_sum, sum_specProj, mul_one,
      Q.state_one]

theorem prob_noSignalling : NoSignalling Q.prob := by
  constructor
  · intro x a
    simp only [prob, ← map_sum, ← Finset.mul_sum, sum_specProj]
  · intro y b
    simp only [prob, ← map_sum, ← Finset.sum_mul, sum_specProj]

/-- The correlators of a quantum behaviour are `ω(A_x B_y)`. -/
theorem corr_prob (x y : Bool) : corr Q.prob x y = Q.state (Q.A x * Q.B y) := by
  conv_rhs => rw [← sum_sgn_smul_specProj (Q.A x), ← sum_sgn_smul_specProj (Q.B y)]
  simp only [corr, prob, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma key (s : ℝ) (hs : s * s = 1) (u v : Bool) :
    s * (Q.state (Q.A u * Q.B v) + Q.state (Q.A u * Q.B (!v)) + Q.state (Q.A (!u) * Q.B v) -
      Q.state (Q.A (!u) * Q.B (!v))) ≤ 2 * Real.sqrt 2 := by
  have hsq : ∀ x, (s • Q.A x) * (s • Q.A x) = 1 := fun x => by
    rw [smul_mul_smul_comm, hs, Q.A_sq, one_smul]
  have hsa : ∀ x, star (s • Q.A x) = s • Q.A x := fun x => by rw [star_smul, Q.A_sa, star_trivial]
  have hcm : ∀ x y, Q.B y * (s • Q.A x) = (s • Q.A x) * Q.B y := fun x y => by
    rw [mul_smul_comm, smul_mul_assoc, Q.comm]
  have := tsirelson_le Q.state Q.state_one Q.state_pos (hsa u) (hsa (!u)) (Q.B_sa v)
    (Q.B_sa (!v)) (hsq u) (hsq (!u)) (Q.B_sq v) (Q.B_sq (!v)) (hcm _ _) (hcm _ _) (hcm _ _)
    (hcm _ _)
  simp only [smul_mul_assoc, map_smul, smul_eq_mul] at this
  linarith

/-- **Tsirelson's bound** (Cirel'son 1980): every CHSH expression of a quantum behaviour is at
most `2√2` in absolute value. -/
theorem abs_chsh_le (x₀ y₀ : Bool) : |chsh Q.prob x₀ y₀| ≤ 2 * Real.sqrt 2 := by
  have k := Q.key
  rw [abs_le]
  have p1 : (1 : ℝ) * 1 = 1 := by norm_num
  have m1 : (-1 : ℝ) * -1 = 1 := by norm_num
  cases x₀ <;> cases y₀ <;>
    simp only [chsh, chshSign, corr_prob, Fintype.sum_bool, Bool.true_eq_false,
      Bool.false_eq_true, and_false, and_true, ite_false,
      ite_true] <;> constructor
  · have := k (-1) m1 true true; simp only [Bool.not_true] at this; linarith
  · have := k 1 p1 true true; simp only [Bool.not_true] at this; linarith
  · have := k (-1) m1 true false; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k 1 p1 true false; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k (-1) m1 false true; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k 1 p1 false true; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k (-1) m1 false false; simp only [Bool.not_false] at this; linarith
  · have := k 1 p1 false false; simp only [Bool.not_false] at this; linarith

end QuantumModel

/-- A behaviour is quantum if some quantum model on some real `*`-algebra produces it. -/
def IsQuantum (p : Table) : Prop :=
  ∃ (R : Type) (_ : Ring R) (_ : StarRing R) (_ : Algebra ℝ R) (_ : StarModule ℝ R)
    (Q : QuantumModel R), Q.prob = p

/-- **The PR box is not quantum**, although it is no-signalling. -/
theorem prBox_not_quantum : ¬ IsQuantum prBox := by
  rintro ⟨R, _, _, _, _, Q, hQ⟩
  have h := le_of_abs_le (Q.abs_chsh_le true true)
  rw [hQ, chsh_prBox] at h
  have : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ### The two-qubit model attaining `2√2` -/

section twoQubit

open Matrix Kronecker

/-- Two-qubit operators, `ℝ² ⊗ ℝ²`. -/
abbrev Op4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

/-- The maximally entangled state `ψ = (|00⟩ + |11⟩)/√2`, as a functional:
`ω(M) = ⟨ψ, M ψ⟩`. -/
noncomputable def phiPlus : Op4 →ₗ[ℝ] ℝ where
  toFun M := (M (0, 0) (0, 0) + M (0, 0) (1, 1) + M (1, 1) (0, 0) + M (1, 1) (1, 1)) / 2
  map_add' M N := by simp only [Matrix.add_apply]; ring
  map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma phiPlus_pos (X : Op4) : 0 ≤ phiPlus (star X * X) := by
  simp only [phiPlus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.star_apply,
    star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X (0, 0) (0, 0) + X (0, 0) (1, 1)),
    sq_nonneg (X (0, 1) (0, 0) + X (0, 1) (1, 1)), sq_nonneg (X (1, 0) (0, 0) + X (1, 0) (1, 1)),
    sq_nonneg (X (1, 1) (0, 0) + X (1, 1) (1, 1))]

lemma phiPlus_kron (σ τ : Matrix (Fin 2) (Fin 2) ℝ) :
    phiPlus (σ ⊗ₖ τ) = (σ 0 0 * τ 0 0 + σ 0 1 * τ 0 1 + σ 1 0 * τ 1 0 + σ 1 1 * τ 1 1) / 2 := by
  simp [phiPlus, Matrix.kroneckerMap_apply]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
/-- `(Z + X)/√2`. -/
noncomputable def obsB0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
/-- `(Z - X)/√2`. -/
noncomputable def obsB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Real.sqrt 2, -(1 / Real.sqrt 2); -(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]

private lemma inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
lemma obsB0_sq : obsB0 * obsB0 = 1 := by
  have h := inv_sqrt_two_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [obsB0, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith
lemma obsB1_sq : obsB1 * obsB1 = 1 := by
  have h := inv_sqrt_two_sq
  ext i j; fin_cases i <;> fin_cases j <;> simp [obsB1, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

lemma star_pauliZ : star pauliZ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.star_apply]
lemma star_pauliX : star pauliX = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.star_apply]
lemma star_obsB0 : star obsB0 = obsB0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [obsB0, Matrix.star_apply]
lemma star_obsB1 : star obsB1 = obsB1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [obsB1, Matrix.star_apply]

/-- Alice's two-qubit observables `Z ⊗ 1`, `X ⊗ 1`. -/
noncomputable def qA (x : Bool) : Op4 := (if x then pauliX else pauliZ) ⊗ₖ 1
/-- Bob's two-qubit observables `1 ⊗ (Z ± X)/√2`. -/
noncomputable def qB (y : Bool) : Op4 := 1 ⊗ₖ (if y then obsB1 else obsB0)

private lemma kron_sq {σ τ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ * σ = 1) (hτ : τ * τ = 1) :
    (σ ⊗ₖ τ) * (σ ⊗ₖ τ) = (1 : Op4) := by
  rw [← mul_kronecker_mul, hσ, hτ, one_kronecker_one]

private lemma star_kron {σ τ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : star σ = σ) (hτ : star τ = τ) :
    star (σ ⊗ₖ τ) = σ ⊗ₖ τ := by
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, hσ, hτ]

/-- The two-qubit quantum model of the optimal CHSH experiment. -/
noncomputable def twoQubit : QuantumModel Op4 where
  state := phiPlus
  state_one := by simp [phiPlus]
  state_pos := phiPlus_pos
  A := qA
  B := qB
  A_sa x := by cases x <;> exact star_kron (by simp [star_pauliZ, star_pauliX]) (by simp)
  A_sq x := by cases x <;> exact kron_sq (by simp [pauliZ_sq, pauliX_sq]) (by simp)
  B_sa y := by cases y <;> exact star_kron (by simp) (by simp [star_obsB0, star_obsB1])
  B_sq y := by cases y <;> exact kron_sq (by simp) (by simp [obsB0_sq, obsB1_sq])
  comm x y := by
    simp only [qA, qB, ← mul_kronecker_mul, one_mul, mul_one]

/-- **Tsirelson's bound is attained**: the two-qubit model reaches `2√2`. -/
theorem tsirelson_attained : chsh twoQubit.prob true true = 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [chsh, chshSign, QuantumModel.corr_prob, Fintype.sum_bool]
  simp only [twoQubit, qA, qB, ← mul_kronecker_mul, one_mul, mul_one, phiPlus_kron]
  simp [pauliZ, pauliX, obsB0, obsB1]
  field_simp
  linarith

/-- Hence the quantum maximum of the canonical CHSH expression is exactly `2√2`. -/
theorem isGreatest_quantum_chsh :
    IsGreatest {E | ∃ p, IsQuantum p ∧ E = chsh p true true} (2 * Real.sqrt 2) := by
  refine ⟨⟨twoQubit.prob, ⟨Op4, _, _, _, _, twoQubit, rfl⟩, tsirelson_attained.symm⟩, ?_⟩
  rintro E ⟨p, ⟨R, _, _, _, _, Q, rfl⟩, rfl⟩
  exact le_of_abs_le (Q.abs_chsh_le true true)

end twoQubit

end SOA.Bell
