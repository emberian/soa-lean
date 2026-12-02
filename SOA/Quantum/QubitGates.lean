import SOA.Quantum.Instrument

set_option autoImplicit false

/-!
# Shared Real-to-Complex Projector Lifting, Qubit Gates, and Bell States

Shared qubit-level primitives and real-to-complex lifting helpers used across
`SOA.Quantum.LocalFriendliness`, `SOA.Quantum.SelfEvidence`, and
`SOA.Quantum.FermionicFock`:

* Real-matrix embedding helpers: `map_ofReal_kronecker`, `map_ofReal_one`,
  `map_ofReal_conjTranspose`, `trace_re_map_ofReal`, `pureState_mat_ofReal`.
* `povmOfRealProjector`: lifts any real symmetric idempotent matrix `P` (`Pᵀ = P`, `P * P = P`)
  to a projective binary `POVM n Bool` (`true ↦ P`, `false ↦ 1 - P`), together with its
  involution specialization `povmOfRealInvolution` and canonical single-qubit POVMs
  `zQubitPOVM`, `xQubitPOVM`, `rotQubitPOVM`, `coinQubitPOVM`.
* Canonical qubit unitaries: single-qubit Hadamard `hadamardQubit` and two-qubit controlled-NOT
  `cnotReal` / `cnot` (`|a, b⟩ ↦ |a, b ⊕ a⟩`).
* Maximally entangled Bell pair `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`: `phiPlusVecReal`, `phiPlusVec`,
  `phiPlusDensity`, `phiPlusMatReal`, and `trace_phiPlusMatReal_kronecker`.
-/

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Real-to-Complex Matrix Lifting and Projective Binary POVMs -/

section RealObservableLift

lemma map_ofReal_kronecker {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    A.map Complex.ofRealHom ⊗ₖ B.map Complex.ofRealHom =
      (A ⊗ₖ B).map Complex.ofRealHom := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

lemma map_ofReal_one (n : Type*) [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofRealHom = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom := by
  ext i j
  simp [conjTranspose_apply, transpose_apply]

lemma trace_re_map_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (A.map Complex.ofRealHom).trace.re = A.trace := by
  simp [Matrix.trace, ← Complex.ofReal_sum]

lemma pureState_mat_ofReal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ)
    (hv : ∑ i, Complex.normSq (v i : ℂ) = 1) :
    (DensityOp.pureState (fun i => (v i : ℂ)) hv).mat =
      (vecMulVec v v).map Complex.ofRealHom := by
  ext i j
  unfold DensityOp.pureState
  simp [vecMulVec_apply]

/-- Every real symmetric idempotent matrix `P` (`Pᵀ = P`, `P * P = P`) lifts to a positive
semidefinite complex matrix `P.map Complex.ofRealHom`. -/
theorem posSemidef_map_ofReal_of_symm_idem {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    (P.map Complex.ofRealHom).PosSemidef := by
  have hher : (P.map Complex.ofRealHom)ᴴ = P.map Complex.ofRealHom := by
    rw [map_ofReal_conjTranspose, hPsym]
  have hidem : P.map Complex.ofRealHom * P.map Complex.ofRealHom = P.map Complex.ofRealHom := by
    rw [← Matrix.map_mul, hPidem]
  have hpos := posSemidef_conjTranspose_mul_self (P.map Complex.ofRealHom)
  rwa [hher, hidem] at hpos

/-- Lift any real orthogonal projector `P : Matrix n n ℝ` (`Pᵀ = P`, `P * P = P`) to the binary
projective `POVM n Bool` with `true ↦ P` and `false ↦ 1 - P`. -/
noncomputable def povmOfRealProjector {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) : POVM n Bool where
  effect b := (if b then P else 1 - P).map Complex.ofRealHom
  posSemidef b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hQsym : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
      have hQidem : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hPidem]; abel
      exact posSemidef_map_ofReal_of_symm_idem hQsym hQidem
    · simp only [↓reduceIte]
      exact posSemidef_map_ofReal_of_symm_idem hPsym hPidem
  sum_eq_one := by
    rw [← map_ofReal_one n]
    ext i j
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply,
      Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by ring)

@[simp]
lemma povmOfRealProjector_true {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    povmOfRealProjector P hPsym hPidem true = P.map Complex.ofRealHom := rfl

@[simp]
lemma povmOfRealProjector_false {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    povmOfRealProjector P hPsym hPidem false = (1 - P).map Complex.ofRealHom := rfl

theorem povmOfRealProjector_isProjective {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P) :
    (povmOfRealProjector P hPsym hPidem).IsProjective := by
  have hQidem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPidem]; abel
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPidem, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPidem, sub_self]
  intro a b
  cases a <;> cases b <;>
    simp only [povmOfRealProjector_true, povmOfRealProjector_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ← Matrix.map_mul,
      hPidem, hQidem, hPQ, hQP]
  · ext i j; simp
  · ext i j; simp

/-- Lift any real self-adjoint involution `X : Matrix n n ℝ` (`star X = X`, `X * X = 1`) to a
complex projective binary `POVM n Bool` via spectral projections `P_±(X) = (1 ± X)/2`. -/
noncomputable def povmOfRealInvolution {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hsa : star X = X) (hsq : X * X = 1) : POVM n Bool :=
  povmOfRealProjector (SOA.Bell.specProj 1 X)
    (by
      have hPs : star (SOA.Bell.specProj 1 X) = SOA.Bell.specProj 1 X :=
        SOA.Bell.star_specProj hsa 1
      ext i j
      have hij := congrFun (congrFun hPs i) j
      simpa [Matrix.star_apply, transpose_apply] using hij)
    (by simpa [SOA.Bell.sgn_true] using SOA.Bell.specProj_mul_self hsq true)

lemma povmOfRealInvolution_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hsa : star X = X) (hsq : X * X = 1) (b : Bool) :
    povmOfRealInvolution X hsa hsq b =
      (SOA.Bell.specProj (SOA.Bell.sgn b) X).map Complex.ofRealHom := by
  cases b
  · change (1 - SOA.Bell.specProj 1 X).map Complex.ofRealHom =
      (SOA.Bell.specProj (SOA.Bell.sgn false) X).map Complex.ofRealHom
    rw [SOA.Bell.sgn_false]
    congr 1
    have hsum : SOA.Bell.specProj 1 X + SOA.Bell.specProj (-1) X = 1 := by
      simpa [Fintype.sum_bool] using SOA.Bell.sum_specProj X
    exact (eq_sub_of_add_eq' hsum).symm
  · rfl

lemma povmObs_povmOfRealInvolution {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hsa : star X = X) (hsq : X * X = 1) :
    povmObs (povmOfRealInvolution X hsa hsq) = X.map Complex.ofRealHom := by
  have hobs := SOA.Bell.sum_sgn_smul_specProj X
  ext i j
  have hij := congrFun (congrFun hobs i) j
  simp only [Fintype.sum_bool, SOA.Bell.sgn_true, SOA.Bell.sgn_false, one_smul, neg_one_smul,
    Matrix.add_apply, Matrix.neg_apply] at hij
  simp only [povmObs, povmOfRealInvolution_apply, SOA.Bell.sgn_true, SOA.Bell.sgn_false,
    Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (by linarith)

/-- Single-qubit computational (`Z`) basis binary POVM (`true ↦ |0⟩⟨0|`, `false ↦ |1⟩⟨1|`). -/
noncomputable def zQubitPOVM : POVM (Fin 2) Bool :=
  povmOfRealInvolution SOA.Bell.pauliZ SOA.Bell.star_pauliZ SOA.Bell.pauliZ_sq

/-- Single-qubit Hadamard (`X`) basis binary POVM (`true ↦ |+⟩⟨+|`, `false ↦ |-⟩⟨-|`). -/
noncomputable def xQubitPOVM : POVM (Fin 2) Bool :=
  povmOfRealInvolution SOA.Bell.pauliX SOA.Bell.star_pauliX SOA.Bell.pauliX_sq

/-- Single-qubit rotated binary POVMs `(Z ± X)/√2` (`y = false ↦ obsB0`, `y = true ↦ obsB1`). -/
noncomputable def rotQubitPOVM (y : Bool) : POVM (Fin 2) Bool :=
  if y then povmOfRealInvolution SOA.Bell.obsB1 SOA.Bell.star_obsB1 SOA.Bell.obsB1_sq
  else povmOfRealInvolution SOA.Bell.obsB0 SOA.Bell.star_obsB0 SOA.Bell.obsB0_sq

lemma zQubitPOVM_apply (b : Bool) :
    zQubitPOVM b = (SOA.Bell.specProj (SOA.Bell.sgn b) SOA.Bell.pauliZ).map Complex.ofRealHom :=
  povmOfRealInvolution_apply _ _ _ b

lemma xQubitPOVM_apply (b : Bool) :
    xQubitPOVM b = (SOA.Bell.specProj (SOA.Bell.sgn b) SOA.Bell.pauliX).map Complex.ofRealHom :=
  povmOfRealInvolution_apply _ _ _ b

lemma rotQubitPOVM_apply (y b : Bool) :
    rotQubitPOVM y b =
      (SOA.Bell.specProj (SOA.Bell.sgn b) (if y then SOA.Bell.obsB1 else SOA.Bell.obsB0)).map
        Complex.ofRealHom := by
  cases y <;> simp [rotQubitPOVM, povmOfRealInvolution_apply]

lemma povmObs_zQubitPOVM : povmObs zQubitPOVM = SOA.Bell.pauliZ.map Complex.ofRealHom :=
  povmObs_povmOfRealInvolution _ _ _

lemma povmObs_xQubitPOVM : povmObs xQubitPOVM = SOA.Bell.pauliX.map Complex.ofRealHom :=
  povmObs_povmOfRealInvolution _ _ _

lemma povmObs_rotQubitPOVM (y : Bool) :
    povmObs (rotQubitPOVM y) =
      (if y then SOA.Bell.obsB1 else SOA.Bell.obsB0).map Complex.ofRealHom := by
  cases y <;> simp [rotQubitPOVM, povmObs_povmOfRealInvolution]

/-- Fair-coin binary POVM `E(b) = (1/2) I` on a qubit. -/
noncomputable def coinQubitPOVM : POVM (Fin 2) Bool where
  effect _ := ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom
  posSemidef _ := by
    have heq : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
    rw [heq]
    exact PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  sum_eq_one := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

end RealObservableLift

/-! ### Canonical Qubit Gates (`H`, `CNOT`) and Bell State `|Φ⁺⟩` -/

section GatesAndBellState

/-- Single-qubit Hadamard unitary `H = (Z + X)/√2` (`SOA.Bell.obsB0` lifted to `ℂ`). -/
noncomputable def hadamardQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  SOA.Bell.obsB0.map Complex.ofRealHom

lemma hadamardQubit_conjTranspose : hadamardQubitᴴ = hadamardQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardQubit, SOA.Bell.obsB0]

lemma hadamardQubit_unitary : hadamardQubit * hadamardQubitᴴ = 1 := by
  rw [hadamardQubit_conjTranspose, hadamardQubit, ← Matrix.map_mul, SOA.Bell.obsB0_sq]
  exact map_ofReal_one (Fin 2)

/-- Real two-qubit controlled-NOT matrix `|a, b⟩ ↦ |a, b ⊕ a⟩` on `Fin 2 × Fin 2`. -/
def cnotReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- Complex two-qubit controlled-NOT gate `|a, b⟩ ↦ |a, b ⊕ a⟩` on `Fin 2 × Fin 2`. -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cnotReal.map Complex.ofRealHom

lemma cnotReal_transpose : cnotRealᵀ = cnotReal := by
  ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
  fin_cases s₁ <;> fin_cases m₁ <;> fin_cases s₂ <;> fin_cases m₂ <;> simp [cnotReal]

lemma cnotReal_mul_self : cnotReal * cnotReal = 1 := by
  ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
  fin_cases s₁ <;> fin_cases m₁ <;> fin_cases s₂ <;> fin_cases m₂ <;>
    simp [cnotReal, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cnot_conjTranspose : cnotᴴ = cnot := by
  rw [cnot, map_ofReal_conjTranspose, cnotReal_transpose]

theorem cnot_mul_self : cnot * cnot = 1 := by
  rw [cnot, ← Matrix.map_mul, cnotReal_mul_self, map_ofReal_one]

theorem cnot_unitary : cnot * cnotᴴ = 1 := by
  rw [cnot_conjTranspose]; exact cnot_mul_self

/-- Real vector of the maximally entangled two-qubit state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def phiPlusVecReal : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 1 / Real.sqrt 2
  | (0, 1) => 0
  | (1, 0) => 0
  | (1, 1) => 1 / Real.sqrt 2

/-- Maximally entangled two-qubit state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` as a complex vector. -/
noncomputable def phiPlusVec : Fin 2 × Fin 2 → ℂ :=
  fun p => (phiPlusVecReal p : ℂ)

lemma phiPlusVec_norm : ∑ p : Fin 2 × Fin 2, Complex.normSq (phiPlusVec p) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, phiPlusVec, phiPlusVecReal,
    Complex.normSq_ofReal]
  field_simp
  linarith

/-- Density operator `|Φ⁺⟩⟨Φ⁺|` of the maximally entangled two-qubit Bell state. -/
noncomputable def phiPlusDensity : DensityOp (Fin 2 × Fin 2) :=
  DensityOp.pureState phiPlusVec phiPlusVec_norm

/-- Real density matrix of `|Φ⁺⟩⟨Φ⁺|` (free of `√2`). -/
noncomputable def phiPlusMatReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0

lemma phiPlusDensity_mat_eq_map :
    phiPlusDensity.mat = phiPlusMatReal.map Complex.ofRealHom := by
  have hpure : phiPlusDensity.mat =
      (vecMulVec phiPlusVecReal phiPlusVecReal).map Complex.ofRealHom := by
    unfold phiPlusDensity phiPlusVec
    exact pureState_mat_ofReal _ _
  rw [hpure]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [vecMulVec_apply, phiPlusVecReal, phiPlusMatReal, hsq]

lemma trace_phiPlusMatReal_kronecker (σ τ : Matrix (Fin 2) (Fin 2) ℝ) :
    (phiPlusMatReal * (σ ⊗ₖ τ)).trace = SOA.Bell.phiPlus (σ ⊗ₖ τ) := by
  simp only [SOA.Bell.phiPlus_kron, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, phiPlusMatReal, Matrix.kronecker_apply,
    Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
  ring

end GatesAndBellState

/-- Maximally mixed single-qubit state `I₂ / 2 = (1/2)|0⟩⟨0| + (1/2)|1⟩⟨1|`. -/
noncomputable def maximallyMixedQubit : DensityOp (Fin 2) :=
  DensityOp.mix (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (DensityOp.basisState 0) (DensityOp.basisState 1)

@[simp] lemma maximallyMixedQubit_mat_apply (i j : Fin 2) :
    maximallyMixedQubit.mat i j = if i = j then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [maximallyMixedQubit, DensityOp.mix_mat,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, DensityOp.basisState_mat_apply]

/-- Environment-to-agent CNOT gate `|a, e⟩ ↦ |a + e, e⟩` flipping the agent qubit from the
environment register `e`. -/
def cnotEnvToAgent : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 + q.2 ∧ p.2 = q.2 then 1 else 0

lemma cnotEnvToAgent_unitary : cnotEnvToAgent * cnotEnvToAgentᴴ = 1 := by
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [cnotEnvToAgent, conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

end SOA.Quantum

#print axioms SOA.Quantum.posSemidef_map_ofReal_of_symm_idem
#print axioms SOA.Quantum.povmOfRealProjector_isProjective
#print axioms SOA.Quantum.cnot_unitary
#print axioms SOA.Quantum.phiPlusVec_norm
