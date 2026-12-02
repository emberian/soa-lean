import SOA.Bell.Tsirelson
import SOA.Stream.Death
import SOA.Bounded.Dist
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-!
# Complex Density Operators, POVMs, Quantum Instruments, and Stream Measures

Finite-dimensional operational quantum mechanics over `ℂ` (`Matrix n n ℂ`), extending the commuting-involution bound of `SOA.Bell.Tsirelson` and connecting sequential quantum
measurement directly to the finite-stream semimeasures of `SOA.Stream.Semimeasure` and
`SOA.Stream.Death`:

* `DensityOp n`: positive-semidefinite complex matrices `ρ : Matrix n n ℂ` of unit trace, with pure
  states `|ψ⟩⟨ψ|`, computational basis states, convex mixtures, isometric/unitary conjugation, and
  Kronecker tensor products.
* `POVM n α`: positive operator-valued measures `E : α → Matrix n n ℂ` (`(E a).PosSemidef`,
  `∑ a, E a = 1`), the Born rule `bornProb ρ E a = (Tr(ρ E_a)).re` (`0 ≤ bornProb`, `∑ = 1`), and
  **Naimark's dilation theorem** (`naimarkPVM`, `naimarkIsometry`, `naimark_bornProb_eq`).
* **POVM Tsirelson bound** (`abs_chsh_bipartitePOVM_le`): for *any* finite-dimensional bipartite
  complex density operator `ρ` and *any* binary POVMs `EA, EB`, every CHSH expression obeys
  `|chsh| ≤ 2√2`, proved directly via the contraction sum-of-squares identity
  `1 - (E_+ - E_-)² = 4 E_+ E_- ≥ 0`.
* `SelectiveInstrument n α` and `QuantumInstrument n α`: trace-nonincreasing and trace-preserving
  Kraus quantum instruments, inducing multi-step observation probabilities
  `streamProb ρ inst : List α → ℝ≥0∞` that form a genuine `SOA.Stream.IsSemimeasure`
  (`isSemimeasure_streamProb`, linking quantum post-selection to `SOA.Stream.normPred`) and, in the
  trace-preserving case, a `SOA.Stream.IsMeasure` (`isMeasure_streamProb`).
* **Müller (2020), Example A.1** (`ludersInstrument`, `isMeasure_ludersStreamProb`,
  `luders_applyMat_decohered`): unitary evolution on `H_Q ⊗ H_O` followed by Lüders projective
  measurement on the output register generates a classical stream measure while decohering the
  output basis.

## References

* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University
  Press (2000), §2.2.6 (POVMs), §8.2.3 (Kraus operators and quantum instruments).
* B. S. Cirel'son, *Quantum generalizations of Bell's inequality*, Lett. Math. Phys. 4 (1980)
  93–100, doi:10.1007/BF00417500.
* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020), arXiv:1712.01826, Appendix Example A.1.
-/

namespace Matrix.PosSemidef

open scoped MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

lemma conjTranspose_sqrt (_h : A.PosSemidef) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

lemma sqrt_mul_sqrt (h : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A h.nonneg

end Matrix.PosSemidef

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker ENNReal

/-! ### Matrix, Kronecker, and positive-semidefinite trace helpers over `ℂ` -/

section Helpers

theorem sum_kronecker {ι l m n p : Type*} (s : Finset ι) (f : ι → Matrix l m ℂ)
    (B : Matrix n p ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem kronecker_sum {ι l m n p : Type*} (A : Matrix l m ℂ) (s : Finset ι)
    (g : ι → Matrix n p ℂ) : A ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, (A ⊗ₖ g i) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem sub_kronecker {l m n p : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [sub_mul]

theorem kronecker_sub {l m n p : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix n p ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [mul_sub]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace of a positive-semidefinite complex matrix has nonnegative real part and zero
imaginary part. -/
lemma posSemidef_trace_re_nonneg_and_im_zero {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re ∧ A.trace.im = 0 := by
  have h := Complex.nonneg_iff.mp hA.trace_nonneg
  exact ⟨h.1, h.2.symm⟩

/-- The trace of a product of two positive-semidefinite matrices is nonnegative in `ℂ`
(`Tr(A B) = Tr(√B A √B) ≥ 0`). -/
theorem trace_mul_posSemidef_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  set S := CFC.sqrt B
  have hcyc : (A * B).trace = (S * A * Sᴴ).trace := by
    rw [← hB.sqrt_mul_sqrt, hB.conjTranspose_sqrt, ← Matrix.mul_assoc, Matrix.trace_mul_comm (A * S) S, Matrix.mul_assoc]
  rw [hcyc]
  exact (hA.mul_mul_conjTranspose_same S).trace_nonneg

lemma trace_mul_posSemidef_re_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hA hB)).1

end Helpers

/-! ### Density operators -/

/-- A quantum density operator on a finite index type `n`: a Hermitian positive-semidefinite
complex matrix `ρ : Matrix n n ℂ` with `Tr(ρ) = 1`. -/
structure DensityOp (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The underlying `n × n` complex matrix. -/
  mat : Matrix n n ℂ
  /-- Positive semidefiniteness (which includes Hermiticity). -/
  posSemidef : mat.PosSemidef
  /-- Unit trace normalisation. -/
  trace_eq_one : mat.trace = 1

namespace DensityOp

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

@[ext]
theorem ext {ρ₁ ρ₂ : DensityOp n} (h : ρ₁.mat = ρ₂.mat) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr

theorem isHermitian (ρ : DensityOp n) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

@[simp]
theorem trace_re (ρ : DensityOp n) : ρ.mat.trace.re = 1 := by
  rw [ρ.trace_eq_one]; rfl

@[simp]
theorem trace_im (ρ : DensityOp n) : ρ.mat.trace.im = 0 := by
  rw [ρ.trace_eq_one]; rfl

/-- Pure state density operator `|ψ⟩⟨ψ|` for a unit vector `ψ : n → ℂ` (`∑ i, ‖ψ i‖² = 1`). -/
noncomputable def pureState (ψ : n → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) : DensityOp n where
  mat := vecMulVec ψ (star ψ)
  posSemidef := posSemidef_vecMulVec_self_star ψ
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, Complex.mul_conj]
    exact_mod_cast hψ

/-- Computational basis pure state `|i⟩⟨i|`. -/
noncomputable def basisState (i : n) : DensityOp n :=
  pureState (Pi.single i 1) (by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi)

@[simp]
lemma basisState_mat_apply (i j k : n) :
    (basisState i).mat j k = if j = i ∧ k = i then 1 else 0 := by
  simp only [basisState, pureState, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- Finite convex combination `∑ i, p.pmf i • ρ i` of density operators weighted by `p : Bounded.Dist ι`. -/
noncomputable def convexSum {ι : Type*} [Fintype ι] (p : Bounded.Dist ι)
    (ρ : ι → DensityOp n) : DensityOp n where
  mat := ∑ i, p.pmf i • (ρ i).mat
  posSemidef := posSemidef_sum Finset.univ fun i _ => (ρ i).posSemidef.smul (p.nonneg i)
  trace_eq_one := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_eq_one, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
      p.sum_eq_one, Complex.ofReal_one]

/-- Binary convex combination, indexed by the two Boolean outcomes. -/
noncomputable def mix {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ρ₁ ρ₂ : DensityOp n) : DensityOp n :=
  convexSum (ι := Bool) ⟨fun b => cond b p q, fun b => by cases b <;> first | exact hq | exact hp,
    by simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using hpq⟩ (fun b => cond b ρ₁ ρ₂)

@[simp] theorem mix_mat {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ρ₁ ρ₂ : DensityOp n) : (mix hp hq hpq ρ₁ ρ₂).mat = p • ρ₁.mat + q • ρ₂.mat := by
  simp [mix, convexSum]

lemma basisState_mul_basisState (i j : n) :
    (basisState i).mat * (basisState j).mat = if i = j then (basisState i).mat else 0 := by
  ext r c
  simp only [Matrix.mul_apply, basisState_mat_apply]
  by_cases h : i = j <;> by_cases hr : r = i <;> by_cases hc : c = j <;>
    simp_all [mul_ite, basisState_mat_apply]
  grind

/-- Include the computational basis along an embedding of its labels. -/
def basisInclusion (e : n ↪ m) : Matrix m n ℂ :=
  (1 : Matrix m m ℂ).submatrix (Equiv.refl m) e

omit [Fintype n] [DecidableEq n] in
lemma basisInclusion_compress (e : n ↪ m) (A : Matrix m m ℂ) :
    (basisInclusion e)ᴴ * A * basisInclusion e = A.submatrix e e := by
  simp only [basisInclusion, conjTranspose_submatrix, conjTranspose_one,
    one_submatrix_mul, mul_submatrix_one, submatrix_submatrix]
  rfl

omit [Fintype n] in
lemma basisInclusion_isometry (e : n ↪ m) : (basisInclusion e)ᴴ * basisInclusion e = 1 := by
  simpa only [Matrix.mul_one, submatrix_one _ e.injective] using basisInclusion_compress e 1

/-- Isometric conjugation `V ρ Vᴴ` along an isometry `V : Matrix m n ℂ` (`Vᴴ * V = 1`). -/
noncomputable def conjIsometry (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (ρ : DensityOp n) :
    DensityOp m where
  mat := V * ρ.mat * Vᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same V
  trace_eq_one := by
    rw [Matrix.trace_mul_comm (V * ρ.mat) Vᴴ, ← Matrix.mul_assoc, hV, one_mul, ρ.trace_eq_one]

/-- Pull an observable back along the state isometry inside a trace pairing. -/
lemma trace_conjIsometry_mul (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (ρ : DensityOp n)
    (A : Matrix m m ℂ) :
    ((ρ.conjIsometry V hV).mat * A).trace = (ρ.mat * (Vᴴ * A * V)).trace := by
  change (V * ρ.mat * Vᴴ * A).trace = _
  rw [Matrix.mul_assoc V ρ.mat Vᴴ, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]

/-- Unitary conjugation `U ρ Uᴴ` (`U * Uᴴ = 1`). -/
noncomputable def conjUnitary (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (ρ : DensityOp n) :
    DensityOp n :=
  ρ.conjIsometry U (mul_eq_one_comm.mp hU)

@[simp]
lemma conjUnitary_mat (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (ρ : DensityOp n) :
    (ρ.conjUnitary U hU).mat = U * ρ.mat * Uᴴ := rfl

/-- Tensor (Kronecker) product `ρ₁ ⊗ₖ ρ₂` of two density operators. -/
noncomputable def kronecker (ρ₁ : DensityOp n) (ρ₂ : DensityOp m) : DensityOp (n × m) where
  mat := ρ₁.mat ⊗ₖ ρ₂.mat
  posSemidef := ρ₁.posSemidef.kronecker ρ₂.posSemidef
  trace_eq_one := by rw [Matrix.trace_kronecker, ρ₁.trace_eq_one, ρ₂.trace_eq_one, mul_one]

end DensityOp

/-! ### POVMs, the Born rule, and Naimark dilation -/

/-- A positive operator-valued measure (POVM) on Hilbert space `n` with finite outcome alphabet `α`:
each effect `E a` is positive semidefinite and `∑ a, E a = 1`. -/
structure POVM (n α : Type*) [Fintype n] [DecidableEq n] [Fintype α] where
  /-- The effect matrix for outcome `a`. -/
  effect : α → Matrix n n ℂ
  /-- Every effect is positive semidefinite. -/
  posSemidef : ∀ a, (effect a).PosSemidef
  /-- Completeness relation `∑ a, E a = I`. -/
  sum_eq_one : ∑ a, effect a = 1

namespace POVM

variable {n m α β : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype α] [Fintype β]

instance : CoeFun (POVM n α) fun _ => α → Matrix n n ℂ := ⟨POVM.effect⟩

@[ext]
theorem ext {E₁ E₂ : POVM n α} (h : ∀ a, E₁ a = E₂ a) : E₁ = E₂ := by
  cases E₁; cases E₂; congr; funext a; exact h a

theorem isHermitian (E : POVM n α) (a : α) : (E a).IsHermitian :=
  (E.posSemidef a).isHermitian

/-- A POVM is *projective* (a projection-valued measure, PVM) when its effects are mutually
orthogonal projections. -/
def IsProjective [DecidableEq α] (E : POVM n α) : Prop :=
  ∀ a b, E a * E b = if a = b then E a else 0

/-- Tensor product of two POVMs `(E₁ ⊗ₖ E₂)(a, b) = E₁(a) ⊗ₖ E₂(b)`. -/
noncomputable def kronecker (E₁ : POVM n α) (E₂ : POVM m β) : POVM (n × m) (α × β) where
  effect p := E₁ p.1 ⊗ₖ E₂ p.2
  posSemidef p := (E₁.posSemidef p.1).kronecker (E₂.posSemidef p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← kronecker_sum, E₂.sum_eq_one, ← sum_kronecker, E₁.sum_eq_one, one_kronecker_one]

/-- Projective readout of a function on computational basis labels. -/
def ofFunction [DecidableEq α] (f : n → α) : POVM n α where
  effect a := diagonal fun i => if f i = a then 1 else 0
  posSemidef a := PosSemidef.diagonal fun i => by split_ifs <;> simp
  sum_eq_one := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.sum_apply, Matrix.one_apply, h]

theorem ofFunction_isProjective [DecidableEq α] (f : n → α) : (ofFunction f).IsProjective := by
  intro a b
  change diagonal _ * diagonal _ = _
  rw [diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply congrArg diagonal
    funext i
    by_cases h : f i = a <;> simp [h]
  · rw [ite_eq_right hab, ← diagonal_zero]
    apply congrArg diagonal
    funext i
    by_cases h : f i = a <;> simp [h, hab]

/-- Measurement in the computational basis. -/
abbrev computationalBasis : POVM n n := ofFunction id

theorem computationalBasis_isProjective : (computationalBasis (n := n)).IsProjective :=
  ofFunction_isProjective id

/-- Transport all effects along a unitary change of basis. -/
noncomputable def conjUnitary (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (E : POVM n α) :
    POVM n α where
  effect a := U * E a * Uᴴ
  posSemidef a := (E.posSemidef a).mul_mul_conjTranspose_same U
  sum_eq_one := by rw [← Finset.sum_mul, ← Finset.mul_sum, E.sum_eq_one, mul_one, hU]

end POVM

section LocalMeasurements

variable {m α : Type*} [Fintype m] [DecidableEq m] [Fintype α]

/-- Lifting an internal agent POVM `E : POVM m α` to `E_a ⊗ I_k` on `m × k`. -/
noncomputable def POVM.liftLeft (k : Type*) [Fintype k] [DecidableEq k] (E : POVM m α) :
    POVM (m × k) α where
  effect a := E a ⊗ₖ (1 : Matrix k k ℂ)
  posSemidef a := (E.posSemidef a).kronecker PosSemidef.one
  sum_eq_one := by rw [← sum_kronecker, E.sum_eq_one, one_kronecker_one]

@[simp] theorem POVM.liftLeft_ofFunction {k : Type*} [Fintype k] [DecidableEq k] [DecidableEq α]
    (f : m → α) : (POVM.ofFunction f).liftLeft k = POVM.ofFunction (f ∘ Prod.fst) := by
  apply POVM.ext
  intro a
  change diagonal _ ⊗ₖ diagonal (fun _ : k => (1 : ℂ)) = diagonal _
  simp only [diagonal_kronecker_diagonal, mul_one, Function.comp_apply]

/-- Measure the right register of a bipartite system. -/
noncomputable def POVM.liftRight (k : Type*) [Fintype k] [DecidableEq k] (E : POVM m α) :
    POVM (k × m) α where
  effect a := (1 : Matrix k k ℂ) ⊗ₖ E a
  posSemidef a := PosSemidef.one.kronecker (E.posSemidef a)
  sum_eq_one := by rw [← kronecker_sum, E.sum_eq_one, one_kronecker_one]

end LocalMeasurements

/-- **The Born rule**: outcome probability `P(a | ρ, E) = Re Tr(ρ E_a)`. -/
noncomputable def bornProb {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (ρ : DensityOp n) (E : POVM n α) (a : α) : ℝ :=
  (Matrix.trace (ρ.mat * E a)).re

section BornRule

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

theorem bornProb_convexSum {ι : Type*} [Fintype ι] (p : Bounded.Dist ι) (ρ : ι → DensityOp n)
    (E : POVM n α) (a : α) :
    bornProb (DensityOp.convexSum p ρ) E a = ∑ i, p.pmf i * bornProb (ρ i) E a := by
  simp [bornProb, DensityOp.convexSum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]

theorem bornProb_basisState_ofFunction [DecidableEq α] (f : n → α) (i : n) (a : α) :
    bornProb (DensityOp.basisState i) (POVM.ofFunction f) a = if f i = a then 1 else 0 := by
  unfold bornProb
  rw [Matrix.trace, Finset.sum_eq_single i]
  · by_cases h : f i = a <;> simp [POVM.ofFunction, Matrix.mul_diagonal, h]
  · intro j _ hj; simp [POVM.ofFunction, Matrix.mul_diagonal, hj]
  · simp

/-- Readout of a basis function pushes the squared amplitudes forward to the outcomes. -/
theorem bornProb_pureState_ofFunction [DecidableEq α] (ψ : n → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (f : n → α) (a : α) : bornProb (DensityOp.pureState ψ hψ) (POVM.ofFunction f) a =
      ∑ i, Complex.normSq (ψ i) * (if f i = a then 1 else 0) := by
  simp only [bornProb, DensityOp.pureState, POVM.ofFunction, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_diagonal, vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.re_sum]
  exact sum_congr rfl fun i _ => by by_cases h : f i = a <;> simp [h]

theorem bornProb_conjUnitary (U : Matrix n n ℂ) (hU : U * Uᴴ = 1)
    (ρ : DensityOp n) (E : POVM n α) (a : α) :
    bornProb (ρ.conjUnitary U hU) (E.conjUnitary U hU) a = bornProb ρ E a := by
  have h := mul_eq_one_comm.mp hU
  unfold bornProb DensityOp.conjUnitary
  rw [DensityOp.trace_conjIsometry_mul]
  change (ρ.mat * (Uᴴ * (U * E a * Uᴴ) * U)).trace.re = _
  rw [mul_assoc Uᴴ _ U, mul_assoc (U * E a) Uᴴ U, h, mul_one, ← mul_assoc Uᴴ U, h, one_mul]

theorem bornProb_nonneg (ρ : DensityOp n) (E : POVM n α) (a : α) :
    0 ≤ bornProb ρ E a :=
  trace_mul_posSemidef_re_nonneg ρ.posSemidef (E.posSemidef a)

theorem sum_bornProb (ρ : DensityOp n) (E : POVM n α) :
    ∑ a, bornProb ρ E a = 1 := by
  simp only [bornProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    E.sum_eq_one, mul_one, ρ.trace_re]

/-- The finite outcome distribution of a measurement. -/
noncomputable def bornDist (ρ : DensityOp n) (E : POVM n α) : Bounded.Dist α :=
  ⟨bornProb ρ E, bornProb_nonneg ρ E, sum_bornProb ρ E⟩

theorem bornProb_le_one (ρ : DensityOp n) (E : POVM n α) (a : α) :
    bornProb ρ E a ≤ 1 := by
  rw [← sum_bornProb ρ E]
  exact Finset.single_le_sum (fun b _ => bornProb_nonneg ρ E b) (Finset.mem_univ a)

/-- On a pure state `|ψ⟩⟨ψ|`, `bornProb` equals the quadratic form `Re ⟨ψ, E_a ψ⟩`. -/
theorem bornProb_pureState (ψ : n → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (E : POVM n α) (a : α) :
    bornProb (DensityOp.pureState ψ hψ) E a = (star ψ ⬝ᵥ (E a *ᵥ ψ)).re := by
  simp only [bornProb, DensityOp.pureState, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    vecMulVec_apply, dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end BornRule

/-! #### Naimark's dilation theorem -/

section Naimark

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]

/-- The dilated projective measurement `|a⟩⟨a| ⊗ I_n` on `α × n`. -/
noncomputable def naimarkPVM (n α : Type*) [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α] : POVM (α × n) α where
  effect a := POVM.computationalBasis a ⊗ₖ (1 : Matrix n n ℂ)
  posSemidef a := (POVM.computationalBasis.posSemidef a).kronecker PosSemidef.one
  sum_eq_one := by
    rw [← sum_kronecker, POVM.computationalBasis.sum_eq_one, one_kronecker_one]

theorem naimarkPVM_isProjective : (naimarkPVM n α).IsProjective := by
  intro a b
  change (POVM.computationalBasis a ⊗ₖ (1 : Matrix n n ℂ)) *
      (POVM.computationalBasis b ⊗ₖ (1 : Matrix n n ℂ)) = _
  rw [← mul_kronecker_mul, one_mul, POVM.computationalBasis_isProjective]
  split_ifs with hab
  · rfl
  · rw [zero_kronecker]

/-- The Naimark isometry `V : Matrix (α × n) n ℂ`, defined blockwise by `V_{(a, i), j} = (√E_a)_{i, j}`. -/
noncomputable def naimarkIsometry (E : POVM n α) : Matrix (α × n) n ℂ :=
  fun p j => CFC.sqrt (E p.1) p.2 j

omit [DecidableEq α] in
theorem naimarkIsometry_conjTranspose_mul (E : POVM n α) :
    (naimarkIsometry E)ᴴ * naimarkIsometry E = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ a, (∑ k : n, (naimarkIsometry E)ᴴ i (a, k) * naimarkIsometry E (a, k) j) =
      E a i j := fun a => by
    have hrow : ∀ k : n, (naimarkIsometry E)ᴴ i (a, k) = (CFC.sqrt (E a))ᴴ i k := fun _ => rfl
    simp_rw [hrow, (E.posSemidef a).conjTranspose_sqrt]
    change (CFC.sqrt (E a) * CFC.sqrt (E a)) i j = E a i j
    rw [(E.posSemidef a).sqrt_mul_sqrt]
  simp_rw [hterm, ← Matrix.sum_apply, E.sum_eq_one]

/-- **Naimark's dilation theorem (operator form)**: `Vᴴ P_a V = E_a` for every outcome `a`, where
`P` is the projective measurement `naimarkPVM n α` and `V = naimarkIsometry E` is an isometry. -/
theorem naimark_effect_eq (E : POVM n α) (a : α) :
    (naimarkIsometry E)ᴴ * naimarkPVM n α a * naimarkIsometry E = E a := by
  let M : Matrix (α × n) n ℂ := fun p j => if p.1 = a then CFC.sqrt (E a) p.2 j else 0
  have hPV : naimarkPVM n α a * naimarkIsometry E = M := by
    ext ⟨b, k⟩ j
    simp only [M, Matrix.mul_apply, Fintype.sum_prod_type, naimarkPVM, POVM.computationalBasis, POVM.ofFunction, id_eq,
      Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, naimarkIsometry]
    by_cases hba : b = a
    · subst hba
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · simp [hba]
  rw [Matrix.mul_assoc, hPV]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · have hrow : ∀ k : n, (naimarkIsometry E)ᴴ i (a, k) * M (a, k) j =
        (CFC.sqrt (E a))ᴴ i k * CFC.sqrt (E a) k j := fun k => by simp [M, naimarkIsometry]
    simp_rw [hrow, (E.posSemidef a).conjTranspose_sqrt]
    change (CFC.sqrt (E a) * CFC.sqrt (E a)) i j = E a i j
    rw [(E.posSemidef a).sqrt_mul_sqrt]
  · intro b _ hba
    exact Finset.sum_eq_zero fun k _ => by simp [M, hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Naimark's dilation theorem (Born probabilities)**: measuring the projectively dilated PVM
`naimarkPVM n α` on the isometrically embedded state `V ρ Vᴴ` reproduces `bornProb ρ E` exactly. -/
theorem naimark_bornProb_eq (ρ : DensityOp n) (E : POVM n α) (a : α) :
    bornProb (ρ.conjIsometry (naimarkIsometry E) (naimarkIsometry_conjTranspose_mul E))
      (naimarkPVM n α) a = bornProb ρ E a := by
  simp only [bornProb, DensityOp.conjIsometry]
  have hcyc : (naimarkIsometry E * ρ.mat * (naimarkIsometry E)ᴴ * naimarkPVM n α a).trace =
      (ρ.mat * ((naimarkIsometry E)ᴴ * naimarkPVM n α a * naimarkIsometry E)).trace := by
    calc (naimarkIsometry E * ρ.mat * (naimarkIsometry E)ᴴ * naimarkPVM n α a).trace
        = (naimarkIsometry E * (ρ.mat * (naimarkIsometry E)ᴴ * naimarkPVM n α a)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((ρ.mat * (naimarkIsometry E)ᴴ * naimarkPVM n α a) * naimarkIsometry E).trace :=
          Matrix.trace_mul_comm _ _
      _ = (ρ.mat * ((naimarkIsometry E)ᴴ * naimarkPVM n α a * naimarkIsometry E)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, naimark_effect_eq]

end Naimark

/-! ### Bipartite POVM Tsirelson bound -/

section POVMTsirelson

variable {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]

/-- The CHSH behaviour generated by a bipartite complex density state `ρ : DensityOp (nA × nB)` and
local binary POVMs `EA : Bool → POVM nA Bool`, `EB : Bool → POVM nB Bool`. -/
noncomputable def bipartitePOVMProb (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool) : SOA.Bell.Table :=
  fun x y a b => bornProb ρ ((EA x).kronecker (EB y)) (a, b)

theorem bipartitePOVMProb_isBehaviour (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool) :
    SOA.Bell.IsBehaviour (bipartitePOVMProb ρ EA EB) := by
  refine ⟨fun x y a b => bornProb_nonneg ρ _ (a, b), fun x y => ?_⟩
  simpa [bipartitePOVMProb, Fintype.sum_prod_type] using sum_bornProb ρ ((EA x).kronecker (EB y))

theorem bipartitePOVMProb_noSignalling (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool) :
    SOA.Bell.NoSignalling (bipartitePOVMProb ρ EA EB) := by
  constructor
  · intro x a
    simp only [bipartitePOVMProb, bornProb, POVM.kronecker, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.mul_sum, ← kronecker_sum, (EB false).sum_eq_one, (EB true).sum_eq_one]
  · intro y b
    simp only [bipartitePOVMProb, bornProb, POVM.kronecker, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.mul_sum, ← sum_kronecker, (EA false).sum_eq_one, (EA true).sum_eq_one]

/-- The Hermitian contraction observable `E(true) - E(false)` of a binary POVM. -/
noncomputable def povmObs {n : Type*} [Fintype n] [DecidableEq n] (E : POVM n Bool) :
    Matrix n n ℂ :=
  E true - E false

lemma isHermitian_povmObs {n : Type*} [Fintype n] [DecidableEq n] (E : POVM n Bool) :
    (povmObs E).IsHermitian :=
  (E.isHermitian true).sub (E.isHermitian false)

lemma povm_add_bool {n : Type*} [Fintype n] [DecidableEq n] (E : POVM n Bool) :
    E true + E false = 1 := by
  simpa [Fintype.sum_bool] using E.sum_eq_one

/-- **Binary POVM contraction identity**: `1 - (E_+ - E_-)² = 4 E_+ E_-`. -/
theorem one_sub_sq_povmObs_eq {n : Type*} [Fintype n] [DecidableEq n] (E : POVM n Bool) :
    (1 : Matrix n n ℂ) - povmObs E * povmObs E = (4 : ℝ) • (E true * E false) := by
  have hfalse : E false = 1 - E true := eq_sub_of_add_eq' (povm_add_bool E)
  have hring : (1 : Matrix n n ℂ) - (E true - (1 - E true)) * (E true - (1 - E true)) =
      (1 + 1 + 1 + 1) * (E true * (1 - E true)) := by noncomm_ring
  rw [povmObs, hfalse, hring]
  simp only [add_mul, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- **Every binary POVM bias observable is a contraction**: `1 - (povmObs E)²` is positive
semidefinite (`4 E_+ E_- = 4 √E_+ E_- √E_+ ≥ 0`). -/
theorem posSemidef_one_sub_sq_povmObs {n : Type*} [Fintype n] [DecidableEq n]
    (E : POVM n Bool) : ((1 : Matrix n n ℂ) - povmObs E * povmObs E).PosSemidef := by
  set S := CFC.sqrt (E true)
  have hfalse : E false = 1 - E true := eq_sub_of_add_eq' (povm_add_bool E)
  have hprod : E true * E false = S * E false * Sᴴ := by
    have hsa : Sᴴ = S := (E.posSemidef true).conjTranspose_sqrt
    have hsq : S * S = E true := (E.posSemidef true).sqrt_mul_sqrt
    rw [hfalse, hsa, ← hsq]
    noncomm_ring
  rw [one_sub_sq_povmObs_eq, hprod]
  exact ((E.posSemidef false).mul_mul_conjTranspose_same S).smul (show (0 : ℝ) ≤ 4 by norm_num)

/-- The correlator of a bipartite POVM behaviour is `Re Tr(ρ (povmObs (EA x) ⊗ₖ povmObs (EB y)))`. -/
theorem corr_bipartitePOVMProb (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool) (x y : Bool) :
    SOA.Bell.corr (bipartitePOVMProb ρ EA EB) x y =
      (Matrix.trace (ρ.mat * (povmObs (EA x) ⊗ₖ povmObs (EB y)))).re := by
  have hkron : ∑ a : Bool, ∑ b : Bool,
      (SOA.Bell.sgn a * SOA.Bell.sgn b : ℝ) • (EA x a ⊗ₖ EB y b) =
      povmObs (EA x) ⊗ₖ povmObs (EB y) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Fintype.sum_bool, SOA.Bell.sgn_true, SOA.Bell.sgn_false, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kronecker_apply, povmObs, Matrix.sub_apply, Complex.real_smul]
    push_cast
    ring
  rw [SOA.Bell.corr]
  simp only [bipartitePOVMProb, bornProb, POVM.kronecker]
  have hlin : ∑ a : Bool, ∑ b : Bool,
      SOA.Bell.sgn a * SOA.Bell.sgn b * (ρ.mat * (EA x a ⊗ₖ EB y b)).trace.re =
      (ρ.mat * ∑ a : Bool, ∑ b : Bool,
        (SOA.Bell.sgn a * SOA.Bell.sgn b : ℝ) • (EA x a ⊗ₖ EB y b)).trace.re := by
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, mul_smul_comm, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul, mul_assoc]
  rw [hlin, hkron]

/-- **Contraction sum-of-squares identity**: for commuting observables `A₀, A₁` and `B₀, B₁` on any
real algebra, adding the contraction defects `2(1 - A_x²)` and `2(1 - B_y²)` to the
Tsirelson squares yields `8·I - 2√2 · CHSH` without assuming `A_x² = 1` or `B_y² = 1`. -/
theorem sos_contraction_identity {R : Type*} [Ring R] [Algebra ℝ R]
    {A₀ A₁ B₀ B₁ : R}
    (c00 : B₀ * A₀ = A₀ * B₀) (c01 : B₁ * A₀ = A₀ * B₁)
    (c10 : B₀ * A₁ = A₁ * B₀) (c11 : B₁ * A₁ = A₁ * B₁) :
    let X := (Real.sqrt 2 : ℝ) • A₀ - (B₀ + B₁)
    let Y := (Real.sqrt 2 : ℝ) • A₁ - (B₀ - B₁)
    X * X + Y * Y + (2 : ℝ) • (1 - A₀ * A₀) + (2 : ℝ) • (1 - A₁ * A₁) +
        (2 : ℝ) • (1 - B₀ * B₀) + (2 : ℝ) • (1 - B₁ * B₁) =
      (8 : ℝ) • (1 : R) -
        (2 * Real.sqrt 2 : ℝ) • (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  dsimp only
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
    c00, c01, c10, c11, smul_smul, hc]
  match_scalars <;> nlinarith [hc]

/-- Core bound for Hermitian commuting contractions: `Re Tr(ρ · CHSH_op) ≤ 2√2`. -/
theorem trace_chsh_contraction_le {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : DensityOp m) {A₀ A₁ B₀ B₁ : Matrix m m ℂ}
    (hA0_sa : A₀.IsHermitian) (hA1_sa : A₁.IsHermitian)
    (hB0_sa : B₀.IsHermitian) (hB1_sa : B₁.IsHermitian)
    (hA0_con : (1 - A₀ * A₀).PosSemidef) (hA1_con : (1 - A₁ * A₁).PosSemidef)
    (hB0_con : (1 - B₀ * B₀).PosSemidef) (hB1_con : (1 - B₁ * B₁).PosSemidef)
    (c00 : B₀ * A₀ = A₀ * B₀) (c01 : B₁ * A₀ = A₀ * B₁)
    (c10 : B₀ * A₁ = A₁ * B₀) (c11 : B₁ * A₁ = A₁ * B₁) :
    (ρ.mat * (A₀ * B₀)).trace.re + (ρ.mat * (A₀ * B₁)).trace.re +
      (ρ.mat * (A₁ * B₀)).trace.re - (ρ.mat * (A₁ * B₁)).trace.re ≤ 2 * Real.sqrt 2 := by
  set X := (Real.sqrt 2 : ℝ) • A₀ - (B₀ + B₁)
  set Y := (Real.sqrt 2 : ℝ) • A₁ - (B₀ - B₁)
  have hX_sa : Xᴴ = X := by
    simp [X, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
      hA0_sa.eq, hB0_sa.eq, hB1_sa.eq]
  have hY_sa : Yᴴ = Y := by
    simp [Y, conjTranspose_sub, conjTranspose_smul, hA1_sa.eq, hB0_sa.eq, hB1_sa.eq]
  have hX2 : (X * X).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self X
    rwa [hX_sa] at h
  have hY2 : (Y * Y).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self Y
    rwa [hY_sa] at h
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hLHS_psd : (X * X + Y * Y + (2 : ℝ) • (1 - A₀ * A₀) + (2 : ℝ) • (1 - A₁ * A₁) +
      (2 : ℝ) • (1 - B₀ * B₀) + (2 : ℝ) • (1 - B₁ * B₁)).PosSemidef :=
    ((((hX2.add hY2).add (hA0_con.smul h2)).add (hA1_con.smul h2)).add
      (hB0_con.smul h2)).add (hB1_con.smul h2)
  have hnonneg := trace_mul_posSemidef_re_nonneg ρ.posSemidef hLHS_psd
  rw [sos_contraction_identity c00 c01 c10 c11] at hnonneg
  simp only [mul_sub, mul_add, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul, ρ.trace_re,
    mul_one] at hnonneg
  have hs : 0 < Real.sqrt 2 := by positivity
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma lift_povmObs_left (E : POVM nA Bool) (s : ℝ) (hs : s * s = 1) :
    let A : Matrix (nA × nB) (nA × nB) ℂ := (s • povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ)
    A.IsHermitian ∧ (1 - A * A).PosSemidef := by
  dsimp only
  have hsa : (s • povmObs E).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_povmObs E).eq, star_trivial]
  have hk_sa : ((s • povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hsa.eq, conjTranspose_one]
  have hsq : ((s • povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ)) *
      ((s • povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ)) =
      (povmObs E * povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ) := by
    rw [← mul_kronecker_mul, one_mul, smul_mul_smul_comm, hs, one_smul]
  have hsub : (1 : Matrix (nA × nB) (nA × nB) ℂ) -
      ((povmObs E * povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ)) =
      (1 - povmObs E * povmObs E) ⊗ₖ (1 : Matrix nB nB ℂ) := by
    rw [sub_kronecker, one_kronecker_one]
  refine ⟨hk_sa, ?_⟩
  rw [hsq, hsub]
  exact (posSemidef_one_sub_sq_povmObs E).kronecker PosSemidef.one

private lemma lift_povmObs_right (E : POVM nB Bool) :
    let B : Matrix (nA × nB) (nA × nB) ℂ := (1 : Matrix nA nA ℂ) ⊗ₖ povmObs E
    B.IsHermitian ∧ (1 - B * B).PosSemidef := by
  dsimp only
  have hk_sa : ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs E).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, (isHermitian_povmObs E).eq]
  have hsq : ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs E) * ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs E) =
      (1 : Matrix nA nA ℂ) ⊗ₖ (povmObs E * povmObs E) := by
    rw [← mul_kronecker_mul, one_mul]
  have hsub : (1 : Matrix (nA × nB) (nA × nB) ℂ) -
      ((1 : Matrix nA nA ℂ) ⊗ₖ (povmObs E * povmObs E)) =
      (1 : Matrix nA nA ℂ) ⊗ₖ (1 - povmObs E * povmObs E) := by
    rw [kronecker_sub, one_kronecker_one]
  refine ⟨hk_sa, ?_⟩
  rw [hsq, hsub]
  exact PosSemidef.one.kronecker (posSemidef_one_sub_sq_povmObs E)

private lemma povm_chsh_signed_le (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool)
    (s : ℝ) (hs : s * s = 1) (u v : Bool) :
    s * (SOA.Bell.corr (bipartitePOVMProb ρ EA EB) u v +
      SOA.Bell.corr (bipartitePOVMProb ρ EA EB) u (!v) +
      SOA.Bell.corr (bipartitePOVMProb ρ EA EB) (!u) v -
      SOA.Bell.corr (bipartitePOVMProb ρ EA EB) (!u) (!v)) ≤ 2 * Real.sqrt 2 := by
  obtain ⟨hA0_sa, hA0_con⟩ := lift_povmObs_left (nB := nB) (EA u) s hs
  obtain ⟨hA1_sa, hA1_con⟩ := lift_povmObs_left (nB := nB) (EA (!u)) s hs
  obtain ⟨hB0_sa, hB0_con⟩ := lift_povmObs_right (nA := nA) (EB v)
  obtain ⟨hB1_sa, hB1_con⟩ := lift_povmObs_right (nA := nA) (EB (!v))
  have hcomm : ∀ (x y : Bool),
      ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs (EB y)) *
        ((s • povmObs (EA x)) ⊗ₖ (1 : Matrix nB nB ℂ)) =
      ((s • povmObs (EA x)) ⊗ₖ (1 : Matrix nB nB ℂ)) *
        ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs (EB y)) := fun x y => by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, mul_one, one_mul]
  have hmul : ∀ (x y : Bool),
      (((s • povmObs (EA x)) ⊗ₖ (1 : Matrix nB nB ℂ)) *
        ((1 : Matrix nA nA ℂ) ⊗ₖ povmObs (EB y))) =
      s • (povmObs (EA x) ⊗ₖ povmObs (EB y)) := fun x y => by
    rw [← mul_kronecker_mul, mul_one, one_mul]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Complex.real_smul, mul_assoc]
  have htr := trace_chsh_contraction_le ρ hA0_sa hA1_sa hB0_sa hB1_sa
    hA0_con hA1_con hB0_con hB1_con (hcomm u v) (hcomm u (!v)) (hcomm (!u) v) (hcomm (!u) (!v))
  simp only [hmul, mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    ← corr_bipartitePOVMProb] at htr
  linarith

/-- **POVM Tsirelson Bound**: for *any* finite-dimensional bipartite complex density operator
`ρ : DensityOp (nA × nB)` and *any* local binary POVMs `EA, EB` (removing `Tsirelson.lean`'s
real-algebra and projective-involution restrictions), all eight CHSH expressions satisfy
`|chsh| ≤ 2√2`. -/
theorem abs_chsh_bipartitePOVM_le (ρ : DensityOp (nA × nB))
    (EA : Bool → POVM nA Bool) (EB : Bool → POVM nB Bool) (x₀ y₀ : Bool) :
    |SOA.Bell.chsh (bipartitePOVMProb ρ EA EB) x₀ y₀| ≤ 2 * Real.sqrt 2 := by
  have k := povm_chsh_signed_le ρ EA EB
  rw [abs_le]
  have p1 : (1 : ℝ) * 1 = 1 := by norm_num
  have m1 : (-1 : ℝ) * -1 = 1 := by norm_num
  cases x₀ <;> cases y₀ <;>
    simp only [SOA.Bell.chsh, SOA.Bell.chshSign, Fintype.sum_bool, Bool.true_eq_false,
      Bool.false_eq_true, and_false, and_true, ite_false, ite_true] <;> constructor
  · have := k (-1) m1 true true; simp only [Bool.not_true] at this; linarith
  · have := k 1 p1 true true; simp only [Bool.not_true] at this; linarith
  · have := k (-1) m1 true false; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k 1 p1 true false; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k (-1) m1 false true; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k 1 p1 false true; simp only [Bool.not_true, Bool.not_false] at this; linarith
  · have := k (-1) m1 false false; simp only [Bool.not_false] at this; linarith
  · have := k 1 p1 false false; simp only [Bool.not_false] at this; linarith

/-- **Negative test**: the Popescu–Rohrlich box (`chsh = 4`) cannot be realised by any
finite-dimensional complex mixed state and binary POVMs. -/
theorem prBox_not_bipartitePOVM :
    ¬ ∃ (dA dB : ℕ) (ρ : DensityOp (Fin dA × Fin dB))
      (EA : Bool → POVM (Fin dA) Bool) (EB : Bool → POVM (Fin dB) Bool),
      bipartitePOVMProb ρ EA EB = SOA.Bell.prBox := by
  rintro ⟨dA, dB, ρ, EA, EB, hEq⟩
  have h := le_of_abs_le (abs_chsh_bipartitePOVM_le ρ EA EB true true)
  rw [hEq, SOA.Bell.chsh_prBox] at h
  have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end POVMTsirelson

/-! ### Kraus Quantum Instruments and Stream Measures -/

/-- A trace-nonincreasing (*selective*) Kraus quantum instrument on `n` with finite observation
alphabet `α`: `∑ a, ∑ j, K_{a,j}ᴴ K_{a,j} ≤ I` (`(1 - ∑ Kᴴ K).PosSemidef`). Missing trace mass
corresponds to branch termination / post-selection failure (`SOA.Stream.Death`). -/
structure SelectiveInstrument (n α : Type*) [Fintype n] [DecidableEq n] [Fintype α] where
  /-- Number of Kraus operators per classical outcome. -/
  krausRank : ℕ
  /-- Kraus operator `K a j : Matrix n n ℂ`. -/
  kraus : α → Fin krausRank → Matrix n n ℂ
  /-- Trace-nonincreasing condition `I - ∑_{a,j} K_{a,j}ᴴ K_{a,j} ≥ 0`. -/
  posSemidef_defect : (1 - ∑ a, ∑ j, (kraus a j)ᴴ * kraus a j).PosSemidef

/-- A trace-preserving (CPTP sum) Kraus quantum instrument on `n` with outcome alphabet `α`:
`∑ a, ∑ j, K_{a,j}ᴴ K_{a,j} = I`. -/
structure QuantumInstrument (n α : Type*) [Fintype n] [DecidableEq n] [Fintype α]
    extends SelectiveInstrument n α where
  /-- Trace-preservation condition `∑_{a,j} K_{a,j}ᴴ K_{a,j} = I`. -/
  sum_kraus : ∑ a, ∑ j, (kraus a j)ᴴ * kraus a j = 1

namespace QuantumInstrument

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

/-- Construct a normalized instrument directly from its Kraus completeness relation. -/
def ofKraus {r : ℕ} (K : α → Fin r → Matrix n n ℂ) (h : ∑ a, ∑ j, (K a j)ᴴ * K a j = 1) :
    QuantumInstrument n α where
  krausRank := r
  kraus := K
  posSemidef_defect := by rw [h, sub_self]; exact PosSemidef.zero
  sum_kraus := h

instance : CoeOut (QuantumInstrument n α) (SelectiveInstrument n α) :=
  ⟨QuantumInstrument.toSelectiveInstrument⟩

/-- Induced POVM `E_a = ∑_j K_{a,j}ᴴ K_{a,j}` of a quantum instrument. -/
noncomputable def toPOVM (inst : QuantumInstrument n α) : POVM n α where
  effect a := ∑ j, (inst.kraus a j)ᴴ * inst.kraus a j
  posSemidef _ := posSemidef_sum Finset.univ fun _ _ => posSemidef_conjTranspose_mul_self _
  sum_eq_one := inst.sum_kraus

end QuantumInstrument

/-- The Lüders instrument of a projective measurement has one Kraus operator per outcome. -/
noncomputable def POVM.IsProjective.toInstrument {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α] {E : POVM n α} (h : E.IsProjective) : QuantumInstrument n α :=
  QuantumInstrument.ofKraus (fun a (_ : Fin 1) => E a) <| calc
    _ = ∑ a, E a := Finset.sum_congr rfl fun a _ => by
      rw [Fin.sum_univ_one, (E.isHermitian a).eq, h a a, ite_eq_left rfl]
    _ = 1 := E.sum_eq_one

namespace SelectiveInstrument

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

/-- The defect operator `Δ = I - ∑_{a,j} K_{a,j}ᴴ K_{a,j}` measuring one-step termination probability. -/
noncomputable def defect (inst : SelectiveInstrument n α) : Matrix n n ℂ :=
  1 - ∑ a, ∑ j, (inst.kraus a j)ᴴ * inst.kraus a j

/-- Complete the measurement by reporting termination as the outcome `none`. -/
noncomputable def toCompletionPOVM (inst : SelectiveInstrument n α) : POVM n (Option α) where
  effect := Option.elim' inst.defect fun a => ∑ j, (inst.kraus a j)ᴴ * inst.kraus a j
  posSemidef
    | none => inst.posSemidef_defect
    | some _ => posSemidef_sum univ fun _ _ => posSemidef_conjTranspose_mul_self _
  sum_eq_one := by simp [Fintype.sum_option, defect]

/-- Single-step unnormalised Kraus update `ℰ_a(M) = ∑_j K_{a,j} M K_{a,j}ᴴ`. -/
noncomputable def applyMat (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (a : α) :
    Matrix n n ℂ :=
  ∑ j, inst.kraus a j * M * (inst.kraus a j)ᴴ

theorem posSemidef_applyMat (inst : SelectiveInstrument n α) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (a : α) : (inst.applyMat M a).PosSemidef :=
  posSemidef_sum Finset.univ fun j _ => hM.mul_mul_conjTranspose_same (inst.kraus a j)

/-- Multi-step unnormalised Kraus state along an observation history `h : List α`. -/
noncomputable def applyList (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (h : List α) :
    Matrix n n ℂ :=
  h.foldl inst.applyMat M

@[simp]
theorem applyList_nil (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) :
    inst.applyList M [] = M := rfl

@[simp]
theorem applyList_cons (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (a : α) (h : List α) :
    inst.applyList M (a :: h) = inst.applyList (inst.applyMat M a) h := rfl

theorem applyList_append (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (h₁ h₂ : List α) :
    inst.applyList M (h₁ ++ h₂) = inst.applyList (inst.applyList M h₁) h₂ :=
  List.foldl_append

theorem applyList_append_singleton (inst : SelectiveInstrument n α) (M : Matrix n n ℂ)
    (h : List α) (a : α) :
    inst.applyList M (h ++ [a]) = inst.applyMat (inst.applyList M h) a := by
  rw [applyList_append, applyList_cons, applyList_nil]

theorem posSemidef_applyList (inst : SelectiveInstrument n α) {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (h : List α) : (inst.applyList M h).PosSemidef := by
  induction h generalizing M with
  | nil => exact hM
  | cons a t ih => exact ih (inst.posSemidef_applyMat hM a)

/-- Exact trace-balance identity: `∑_a Tr(ℰ_a(M)) + Tr(M · defect) = Tr(M)`. -/
theorem sum_trace_applyMat_add_defect (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) :
    (∑ a, (inst.applyMat M a).trace) + (M * inst.defect).trace = M.trace := by
  have hcyc : ∀ a j, (inst.kraus a j * M * (inst.kraus a j)ᴴ).trace =
      (M * ((inst.kraus a j)ᴴ * inst.kraus a j)).trace := fun a j => by
    rw [Matrix.trace_mul_comm (inst.kraus a j * M) (inst.kraus a j)ᴴ, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ M]
  have hsum : ∑ a, (inst.applyMat M a).trace =
      (M * ∑ a, ∑ j, (inst.kraus a j)ᴴ * inst.kraus a j).trace := by
    simp only [applyMat, Matrix.trace_sum, hcyc, Finset.mul_sum]
  rw [hsum, defect, mul_sub, mul_one, Matrix.trace_sub]
  ring

end SelectiveInstrument

section InstrumentConjugation

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

private noncomputable def conjugation (W : Matrix n n ℂ) (hW : W * Wᴴ = 1) :=
  Unitary.conjStarAlgAut ℂ _ (⟨W, mul_eq_one_comm.mp hW, hW⟩ : unitary (Matrix n n ℂ))

private theorem conjugation_kraus_sum {r : ℕ} (W : Matrix n n ℂ) (hw : W * Wᴴ = 1)
    (K : α → Fin r → Matrix n n ℂ) :
    ∑ a, ∑ j, (conjugation W hw (K a j))ᴴ * conjugation W hw (K a j) =
      conjugation W hw (∑ a, ∑ j, (K a j)ᴴ * K a j) := by
  let C := conjugation W hw
  change ∑ a, ∑ j, star (C (K a j)) * C (K a j) = C (∑ a, ∑ j, star (K a j) * K a j)
  simp only [map_sum, map_star, map_mul]

/-- Transport a selective instrument by a unitary change of basis. -/
noncomputable def SelectiveInstrument.conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) : SelectiveInstrument n α where
  krausRank := inst.krausRank
  kraus a j := conjugation W hW (inst.kraus a j)
  posSemidef_defect := by
    rw [conjugation_kraus_sum]
    rw [← map_one (conjugation W hW), ← map_sub]
    exact inst.posSemidef_defect.mul_mul_conjTranspose_same W

/-- The same change of basis preserves Kraus completeness. -/
@[implicit_reducible] noncomputable def QuantumInstrument.conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : QuantumInstrument n α) : QuantumInstrument n α where
  toSelectiveInstrument := inst.toSelectiveInstrument.conjUnitary W hW
  sum_kraus := by
    change ∑ a, ∑ j, (conjugation W hW (inst.kraus a j))ᴴ * conjugation W hW (inst.kraus a j) = 1
    rw [conjugation_kraus_sum, inst.sum_kraus, map_one]

@[simp] theorem SelectiveInstrument.conjUnitary_kraus (inst : SelectiveInstrument n α)
    (W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (a : α) (j : Fin inst.krausRank) :
    (inst.conjUnitary W hW).kraus a j = W * inst.kraus a j * Wᴴ := rfl

@[simp] theorem QuantumInstrument.conjUnitary_kraus (inst : QuantumInstrument n α)
    (W : Matrix n n ℂ) (hW : W * Wᴴ = 1) (a : α) (j : Fin inst.krausRank) :
    (inst.conjUnitary W hW).kraus a j = W * inst.kraus a j * Wᴴ := rfl

theorem SelectiveInstrument.applyMat_conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (a : α) :
    (inst.conjUnitary W hW).applyMat (W * M * Wᴴ) a = W * inst.applyMat M a * Wᴴ := by
  let C := conjugation W hW
  change ∑ j, C (inst.kraus a j) * C M * star (C (inst.kraus a j)) =
    C (∑ j, inst.kraus a j * M * star (inst.kraus a j))
  simp only [map_sum, map_star, map_mul]

theorem SelectiveInstrument.applyList_conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (h : List α) :
    (inst.conjUnitary W hW).applyList (W * M * Wᴴ) h = W * inst.applyList M h * Wᴴ := by
  induction h generalizing M with
  | nil => rfl
  | cons a t ih =>
    simp only [applyList_cons, applyMat_conjUnitary, ih]

end InstrumentConjugation

/-- Sequential trace probability (as `ℝ`) of observing history `h : List α` from state `ρ` under
instrument `inst`. -/
noncomputable def streamProbReal {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (ρ : DensityOp n) (inst : SelectiveInstrument n α) (h : List α) : ℝ :=
  ((inst.applyList ρ.mat h).trace).re

/-- **Sequential quantum stream probability** `P(h | ρ, inst) ∈ ℝ≥0∞` on finite observation
streams `List α`. -/
noncomputable def streamProb {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (ρ : DensityOp n) (inst : SelectiveInstrument n α) (h : List α) : ℝ≥0∞ :=
  ENNReal.ofReal (streamProbReal ρ inst h)

section StreamMeasures

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

theorem streamProbReal_nonneg (ρ : DensityOp n) (inst : SelectiveInstrument n α) (h : List α) :
    0 ≤ streamProbReal ρ inst h :=
  (posSemidef_trace_re_nonneg_and_im_zero (inst.posSemidef_applyList ρ.posSemidef h)).1

@[simp]
theorem streamProbReal_nil (ρ : DensityOp n) (inst : SelectiveInstrument n α) :
    streamProbReal ρ inst [] = 1 :=
  ρ.trace_re

@[simp]
theorem streamProb_nil (ρ : DensityOp n) (inst : SelectiveInstrument n α) :
    streamProb ρ inst [] = 1 := by
  simp [streamProb]

/-- One-step probabilities of a trace-preserving `QuantumInstrument` match the Born rule of its
induced POVM. -/
theorem streamProbReal_singleton_eq_bornProb (ρ : DensityOp n) (inst : QuantumInstrument n α)
    (a : α) : streamProbReal ρ inst [a] = bornProb ρ inst.toPOVM a := by
  simp only [streamProbReal, SelectiveInstrument.applyList_cons, SelectiveInstrument.applyList_nil,
    SelectiveInstrument.applyMat, bornProb, QuantumInstrument.toPOVM,
    Finset.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_comm (inst.kraus a j * ρ.mat) (inst.kraus a j)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ ρ.mat]

theorem sum_streamProbReal_append_singleton_le (ρ : DensityOp n)
    (inst : SelectiveInstrument n α) (h : List α) :
    ∑ a, streamProbReal ρ inst (h ++ [a]) ≤ streamProbReal ρ inst h := by
  have hbal := congrArg Complex.re (inst.sum_trace_applyMat_add_defect (inst.applyList ρ.mat h))
  simp only [Complex.add_re, Complex.re_sum] at hbal
  have hdef : 0 ≤ ((inst.applyList ρ.mat h) * inst.defect).trace.re :=
    trace_mul_posSemidef_re_nonneg (inst.posSemidef_applyList ρ.posSemidef h) inst.posSemidef_defect
  simp only [streamProbReal, SelectiveInstrument.applyList_append_singleton]
  linarith

/-- **Every selective Kraus instrument generates a stream semimeasure (`SOA.Stream.IsSemimeasure`).** -/
theorem isSemimeasure_streamProb (ρ : DensityOp n) (inst : SelectiveInstrument n α) :
    SOA.Stream.IsSemimeasure (streamProb ρ inst) where
  nil_le := by simp
  superadditive h s := by
    have h1 : ∑ a ∈ s, streamProb ρ inst (h ++ [a]) ≤ ∑ a, streamProb ρ inst (h ++ [a]) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    refine h1.trans ?_
    simp only [streamProb]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => streamProbReal_nonneg ρ inst (h ++ [a])]
    exact ENNReal.ofReal_le_ofReal (sum_streamProbReal_append_singleton_le ρ inst h)

theorem sum_streamProbReal_append_singleton_eq (ρ : DensityOp n)
    (inst : QuantumInstrument n α) (h : List α) :
    ∑ a, streamProbReal ρ inst (h ++ [a]) =
      streamProbReal ρ inst h := by
  have hbal := congrArg Complex.re
    (inst.sum_trace_applyMat_add_defect (inst.applyList ρ.mat h))
  have hdef : inst.defect = 0 := by
    rw [SelectiveInstrument.defect, inst.sum_kraus, sub_self]
  simp only [hdef, mul_zero, Matrix.trace_zero, add_zero, Complex.re_sum] at hbal
  simpa only [streamProbReal, SelectiveInstrument.applyList_append_singleton] using hbal

/-- **Every trace-preserving Kraus instrument generates a genuine stream probability measure
(`SOA.Stream.IsMeasure`).** -/
theorem isMeasure_streamProb (ρ : DensityOp n) (inst : QuantumInstrument n α) :
    SOA.Stream.IsMeasure (streamProb (α := α) ρ inst) where
  nil := streamProb_nil (α := α) ρ inst
  additive h :=
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun (a : α) _ => streamProbReal_nonneg ρ inst (h ++ [a]))).symm.trans
        (congrArg ENNReal.ofReal (sum_streamProbReal_append_singleton_eq ρ inst h))

/-- **Connection to `SOA.Stream.Death`**: Solomonoff normalisation (`SOA.Stream.normPred`) of a
selective quantum instrument's stream semimeasure coincides with the Bayes–Kraus post-selected
transition probability `P(h ++ [a]) / ∑ b, P(h ++ [b])`. -/
theorem normPred_streamProb_eq (ρ : DensityOp n) (inst : SelectiveInstrument n α)
    (h : List α) (a : α) :
    SOA.Stream.normPred (streamProb ρ inst) h a =
      streamProb ρ inst (h ++ [a]) / ∑ b, streamProb ρ inst (h ++ [b]) :=
  SOA.Stream.normPred_eq_div (isSemimeasure_streamProb ρ inst) h a

end StreamMeasures

/-! ### Müller (2020), Example A.1: Lüders Decoherence on an Output Register -/

section MullerExampleA1

variable {nQ α : Type*} [Fintype nQ] [DecidableEq nQ] [Fintype α] [DecidableEq α]

/-- Lüders projector `I_{nQ} ⊗ |a⟩⟨a|` onto computational basis state `a` of the output register. -/
def ludersProj (nQ : Type*) [DecidableEq nQ] {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Matrix (nQ × α) (nQ × α) ℂ :=
  (1 : Matrix nQ nQ ℂ) ⊗ₖ POVM.computationalBasis a

omit [Fintype nQ] in
lemma ludersProj_hermitian (a : α) : (ludersProj nQ a).IsHermitian :=
  by rw [ludersProj, IsHermitian, conjTranspose_kronecker, conjTranspose_one,
    (POVM.computationalBasis.isHermitian a).eq]

lemma ludersProj_idem (a : α) : ludersProj nQ a * ludersProj nQ a = ludersProj nQ a := by
  rw [ludersProj, ← mul_kronecker_mul, one_mul, POVM.computationalBasis_isProjective a a, ite_eq_left rfl]

omit [Fintype nQ] in
lemma sum_ludersProj : ∑ a : α, ludersProj nQ a = 1 := by
  change ∑ a : α, ((1 : Matrix nQ nQ ℂ) ⊗ₖ POVM.computationalBasis a) = 1
  rw [← kronecker_sum, POVM.computationalBasis.sum_eq_one, one_kronecker_one]

private lemma luders_sum_kraus (U : Matrix (nQ × α) (nQ × α) ℂ) (hU : U * Uᴴ = 1) :
    (∑ a, ∑ _ : Fin 1, (ludersProj nQ a * U)ᴴ * (ludersProj nQ a * U)) = 1 := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hstep : ∀ a : α, ∑ _ : Fin 1, (ludersProj nQ a * U)ᴴ * (ludersProj nQ a * U) =
      Uᴴ * ludersProj nQ a * U := fun a => by
    simp only [Finset.univ_unique, Finset.sum_singleton, conjTranspose_mul,
      (ludersProj_hermitian (nQ := nQ) a).eq]
    calc Uᴴ * ludersProj nQ a * (ludersProj nQ a * U)
        = Uᴴ * (ludersProj nQ a * ludersProj nQ a) * U := by noncomm_ring
      _ = Uᴴ * ludersProj nQ a * U := by rw [ludersProj_idem]
  simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, sum_ludersProj, mul_one, hU']

/-- **Müller (2020), Example A.1**: unitary computation step `U` on `H_Q ⊗ H_O` (`nQ × α`) followed
by projective measurement of the output cell `α` in its computational basis with Lüders update
`K_a = (I_Q ⊗ |a⟩⟨a|) U`. -/
noncomputable def ludersInstrument (U : Matrix (nQ × α) (nQ × α) ℂ) (hU : U * Uᴴ = 1) :
    QuantumInstrument (nQ × α) α :=
  QuantumInstrument.ofKraus (fun a (_ : Fin 1) => ludersProj nQ a * U) (luders_sum_kraus U hU)

/-- **Müller (2020), Example A.1 (Stream Measure Theorem)**: repeated unitary evolution and Lüders
output-register decoherence generates a classical probability measure `SOA.Stream.IsMeasure` over
output streams `List α`. -/
theorem isMeasure_ludersStreamProb (ρ : DensityOp (nQ × α))
    (U : Matrix (nQ × α) (nQ × α) ℂ) (hU : U * Uᴴ = 1) :
    SOA.Stream.IsMeasure (streamProb (α := α) ρ (ludersInstrument U hU)) :=
  isMeasure_streamProb ρ (ludersInstrument U hU)

/-- **Lüders output decoherence**: after observing `a : α`, every matrix entry of the updated
state with `b₁ ≠ a` or `b₂ ≠ a` vanishes (in particular all off-diagonal output coherences `b₁ ≠ b₂`
are zero). -/
theorem luders_applyMat_decohered (U : Matrix (nQ × α) (nQ × α) ℂ) (hU : U * Uᴴ = 1)
    (M : Matrix (nQ × α) (nQ × α) ℂ) (a b₁ b₂ : α) (q₁ q₂ : nQ) (hb : b₁ ≠ a ∨ b₂ ≠ a) :
    (ludersInstrument U hU).applyMat M a (q₁, b₁) (q₂, b₂) = 0 := by
  change (∑ _ : Fin 1, ludersProj nQ a * U * M * (ludersProj nQ a * U)ᴴ) _ _ = 0
  rw [Fin.sum_univ_one, conjTranspose_mul, (ludersProj_hermitian a).eq,
    ← mul_assoc _ Uᴴ _, mul_assoc (ludersProj nQ a) U M, mul_assoc (ludersProj nQ a) _ Uᴴ]
  have hd : ludersProj nQ a = diagonal (fun p => if p.2 = a then 1 else 0) := by
    change diagonal (fun _ : nQ => (1 : ℂ)) ⊗ₖ diagonal _ = _
    simp only [diagonal_kronecker_diagonal, one_mul, id_eq]
  rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases hb with h | h <;> simp [h]

end MullerExampleA1

/-! ### Non-vacuity and Sharpness Witnesses -/

section Witnesses

/-- A genuinely non-projective (unsharp) qubit binary POVM:
`E(true) = diag(3/4, 1/4)`, `E(false) = diag(1/4, 3/4)`. -/
noncomputable def noisyZPOVM : POVM (Fin 2) Bool where
  effect b := diagonal fun i => ((if (i = 0) = (b = true) then 3 / 4 else 1 / 4 : ℝ) : ℂ)
  posSemidef b := PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨by split_ifs <;> norm_num, by simp⟩
  sum_eq_one := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_bool, diagonal_apply, Matrix.one_apply]

/-- **Non-vacuity of POVM generality**: `noisyZPOVM` is *not* projective (`E_+² ≠ E_+`), yet is
covered by `abs_chsh_bipartitePOVM_le` and dilates via `naimarkPVM` to a projective measurement. -/
theorem noisyZPOVM_not_isProjective_and_dilates :
    ¬ noisyZPOVM.IsProjective ∧ (naimarkPVM (Fin 2) Bool).IsProjective ∧
      ∀ (ρ : DensityOp (Fin 2)) (b : Bool),
        bornProb (ρ.conjIsometry (naimarkIsometry noisyZPOVM)
          (naimarkIsometry_conjTranspose_mul noisyZPOVM)) (naimarkPVM (Fin 2) Bool) b =
          bornProb ρ noisyZPOVM b := by
  refine ⟨fun hproj => ?_, naimarkPVM_isProjective, fun ρ b => naimark_bornProb_eq ρ noisyZPOVM b⟩
  have h := congrArg (fun M => M 0 0) (hproj true true)
  norm_num [noisyZPOVM, diagonal_mul_diagonal] at h

/-- Selective post-selection instrument on `Fin 2` that transmits `|0⟩` and halts/absorbs `|1⟩`:
its `streamProb` is a `SOA.Stream.IsSemimeasure` that strictly loses probability mass (`< 1`),
witnessing the distinction between `SelectiveInstrument` and `QuantumInstrument`. -/
noncomputable def absorbingQubitInstrument : SelectiveInstrument (Fin 2) Unit where
  krausRank := 1
  kraus _ _ := Matrix.diagonal ![1, 0]
  posSemidef_defect := by
    have h : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ∑ _a : Unit, ∑ _j : Fin 1, (Matrix.diagonal ![1, (0 : ℂ)])ᴴ * Matrix.diagonal ![1, 0] =
        Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h]
    exact PosSemidef.diagonal fun i => by
      fin_cases i
      · exact le_rfl
      · exact zero_le_one

theorem absorbingQubitInstrument_strict_semimeasure :
    let ρ := DensityOp.mix (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (DensityOp.basisState (0 : Fin 2)) (DensityOp.basisState (1 : Fin 2))
    SOA.Stream.IsSemimeasure (streamProb ρ absorbingQubitInstrument) ∧
      ¬ SOA.Stream.IsMeasure (streamProb ρ absorbingQubitInstrument) := by
  intro ρ
  refine ⟨isSemimeasure_streamProb ρ absorbingQubitInstrument, fun hmeas => ?_⟩
  have hadd := hmeas.additive []
  simp only [Fintype.univ_punit, Finset.sum_singleton, List.nil_append, streamProb_nil] at hadd
  have hval : streamProbReal ρ absorbingQubitInstrument [()] = 1 / 2 := by
    simp only [streamProbReal, SelectiveInstrument.applyList_cons, SelectiveInstrument.applyList_nil,
      SelectiveInstrument.applyMat, absorbingQubitInstrument, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, ρ, DensityOp.mix_mat, Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      DensityOp.basisState_mat_apply, Matrix.diagonal_apply, conjTranspose_apply, Complex.real_smul]
    norm_num
  rw [streamProb, hval] at hadd
  have hne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num) |>.ne
  exact hne hadd

end Witnesses

end SOA.Quantum

#print axioms SOA.Quantum.trace_mul_posSemidef_nonneg
#print axioms SOA.Quantum.sum_bornProb
#print axioms SOA.Quantum.naimarkPVM_isProjective
#print axioms SOA.Quantum.naimark_effect_eq
#print axioms SOA.Quantum.naimark_bornProb_eq
#print axioms SOA.Quantum.abs_chsh_bipartitePOVM_le
#print axioms SOA.Quantum.prBox_not_bipartitePOVM
#print axioms SOA.Quantum.isSemimeasure_streamProb
#print axioms SOA.Quantum.isMeasure_streamProb
#print axioms SOA.Quantum.normPred_streamProb_eq
#print axioms SOA.Quantum.isMeasure_ludersStreamProb
#print axioms SOA.Quantum.luders_applyMat_decohered
#print axioms SOA.Quantum.noisyZPOVM_not_isProjective_and_dilates
#print axioms SOA.Quantum.absorbingQubitInstrument_strict_semimeasure
