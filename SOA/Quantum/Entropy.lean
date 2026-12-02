import SOA.Quantum.SelfEvidence
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Data.EReal.BigOperators

set_option autoImplicit false

/-! # Entropy and relative entropy of finite quantum states

All entropies are in bits. The finite trace expression for relative entropy is
extended by infinity when the second state vanishes on part of the first state's support.
-/

open Finset in
/-- A finite probability law puts positive mass on at least one outcome. -/
theorem SOA.Bounded.Dist.exists_pmf_pos {α : Type*} [Fintype α] (p : SOA.Bounded.Dist α) :
    ∃ i, 0 < p.pmf i := by
  by_contra! h
  have hz := sum_eq_zero fun i (_ : i ∈ univ) => (h i).antisymm (p.nonneg i)
  exact one_ne_zero (p.sum_eq_one.symm.trans hz)

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

noncomputable section

/-- The entropy contributed by a single eigenvalue, in bits. -/
def eta2 (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2

@[fun_prop] theorem continuous_eta2 : Continuous eta2 := by unfold eta2; fun_prop
@[simp] theorem eta2_zero : eta2 0 = 0 := by simp [eta2]
@[simp] theorem eta2_one : eta2 1 = 0 := by simp [eta2]

theorem eta2_eq (x : ℝ) : eta2 x = x * (-Real.logb 2 x) := by
  unfold eta2 Real.negMulLog Real.logb
  ring

theorem shannonEntropy_eq_sum_eta2 {α : Type*} [Fintype α] (p : Bounded.Dist α) :
    Bounded.shannonEntropy p = ∑ a, eta2 (p.pmf a) := by
  unfold Bounded.shannonEntropy
  exact sum_congr rfl fun a _ => by by_cases h : p.pmf a = 0 <;> simp [h, eta2_eq]

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- The trace of the real functional calculus sums the function over the spectrum
with multiplicities. This holds even for functions discontinuous at zero. -/
theorem trace_cfc_eq_sum_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Function.comp_def]

/-- Base-two von Neumann entropy. -/
def vonNeumannEntropy (ρ : DensityOp n) : ℝ := (cfc eta2 ρ.mat).trace.re

theorem vonNeumannEntropy_eq_sum_eigenvalues (ρ : DensityOp n) :
    vonNeumannEntropy ρ = ∑ i, eta2 (ρ.isHermitian.eigenvalues i) := by
  simp [vonNeumannEntropy, trace_cfc_eq_sum_eigenvalues ρ.isHermitian, Complex.re_sum]

/-- The spectral distribution of a density operator, counting multiplicity. -/
def DensityOp.spectralDist (ρ : DensityOp n) : Bounded.Dist n where
  pmf := ρ.isHermitian.eigenvalues
  nonneg := ρ.posSemidef.eigenvalues_nonneg
  sum_eq_one := by
    have h := ρ.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
    change (∑ i, (ρ.isHermitian.eigenvalues i : ℂ)) = 1 at h
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h

theorem vonNeumannEntropy_nonneg (ρ : DensityOp n) : 0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues]
  apply sum_nonneg
  intro i _
  have hi : ρ.spectralDist.pmf i ≤ 1 := by
    rw [← ρ.spectralDist.sum_eq_one]
    exact single_le_sum (fun j _ => ρ.spectralDist.nonneg j) (mem_univ i)
  exact div_nonneg (Real.negMulLog_nonneg (ρ.spectralDist.nonneg i) hi) (Real.log_nonneg (by norm_num))

theorem vonNeumannEntropy_le_logb_card (ρ : DensityOp n) :
    vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card n) := by
  let p := ρ.spectralDist
  have : Nonempty n := p.exists_pmf_pos.elim fun i _ => ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := Bounded.shannonEntropy_le_crossEntropy p (Q := fun _ => (Fintype.card n : ℝ)⁻¹)
    (fun _ => (inv_pos.mpr hn).le) (by simp [hn.ne']) (fun _ _ => inv_pos.mpr hn)
  rw [vonNeumannEntropy_eq_sum_eigenvalues]
  change ∑ i, eta2 (p.pmf i) ≤ _
  simpa only [shannonEntropy_eq_sum_eta2, Bounded.crossEntropy, Real.logb_inv, neg_neg,
    ← Finset.sum_mul, p.sum_eq_one, one_mul] using h

/-- Inclusion of operator supports, expressed contravariantly on kernels. -/
def HasDominatedSupport (ρ σ : DensityOp n) : Prop :=
  LinearMap.ker σ.mat.toEuclideanLin ≤ LinearMap.ker ρ.mat.toEuclideanLin

/-- The finite trace expression for Umegaki relative entropy in bits. -/
def quantumRelEntropyReal (ρ σ : DensityOp n) : ℝ :=
  -vonNeumannEntropy ρ - (ρ.mat * cfc (Real.logb 2) σ.mat).trace.re

open Classical in
/-- Umegaki relative entropy with its value on singular pairs. -/
def quantumRelEntropy (ρ σ : DensityOp n) : EReal :=
  if HasDominatedSupport ρ σ then (quantumRelEntropyReal ρ σ : EReal) else ⊤

theorem quantumRelEntropy_eq_top_iff (ρ σ : DensityOp n) :
    quantumRelEntropy ρ σ = ⊤ ↔ ¬ HasDominatedSupport ρ σ := by
  classical
  by_cases h : HasDominatedSupport ρ σ <;> simp [quantumRelEntropy, h]

/-- Mutual information of the two quantum registers, in bits. -/
def quantumMutualInfo (ρ : DensityOp (m × k)) : ℝ :=
  vonNeumannEntropy ρ.partialTraceRight + vonNeumannEntropy ρ.partialTraceLeft - vonNeumannEntropy ρ

/-- A classical register with conditional quantum states. -/
def cqState {α : Type*} [Fintype α] [DecidableEq α] (p : Bounded.Dist α) (ρ : α → DensityOp n) :
    DensityOp (α × n) := DensityOp.convexSum p fun a => (DensityOp.basisState a).kronecker (ρ a)

/-- A classical probability distribution as a density operator in the computational basis. -/
def diagState (p : Bounded.Dist n) : DensityOp n where
  mat := diagonal (fun i => (p.pmf i : ℂ))
  posSemidef := posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast p.nonneg i
  trace_eq_one := by rw [trace_diagonal, ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]

/-- Isometric conjugation as a nonunital star algebra homomorphism. -/
def isometryConjugation (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    Matrix n n ℂ →⋆ₙₐ[ℝ] Matrix m m ℂ where
  toFun A := V * A * Vᴴ
  map_zero' := by simp
  map_add' A B := by change V * (A + B) * Vᴴ = _; rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV]
  map_smul' r A := by simp
  map_star' A := by simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

/-- If `f 0 = 0`, the orthogonal complement of the isometry's image contributes
zero to the functional calculus. -/
theorem cfc_conjIsometry (ρ : DensityOp n) (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (f : ℝ → ℝ) (hf : ContinuousOn f (quasispectrum ℝ ρ.mat)) (hf0 : f 0 = 0) :
    cfc f (ρ.conjIsometry V hV).mat = V * cfc f ρ.mat * Vᴴ := by
  let φ := isometryConjugation V hV
  have hcont : Continuous φ := by
    change Continuous (fun A : Matrix n n ℂ => V * A * Vᴴ)
    fun_prop
  have h := φ.map_cfcₙ f ρ.mat hf hf0 hcont ρ.isHermitian.isSelfAdjoint
    (ρ.conjIsometry V hV).isHermitian.isSelfAdjoint
  have hf' := hf.mono (NonUnitalAlgHom.quasispectrum_apply_subset' (R := ℝ) ℝ φ ρ.mat)
  rw [cfcₙ_eq_cfc hf hf0, cfcₙ_eq_cfc hf' hf0] at h
  exact h.symm

@[simp] theorem vonNeumannEntropy_conjIsometry (ρ : DensityOp n) (V : Matrix m n ℂ)
    (hV : Vᴴ * V = 1) : vonNeumannEntropy (ρ.conjIsometry V hV) = vonNeumannEntropy ρ := by
  unfold vonNeumannEntropy
  rw [cfc_conjIsometry ρ V hV eta2 continuous_eta2.continuousOn eta2_zero,
    Matrix.trace_mul_cycle, hV, one_mul]

@[simp] theorem vonNeumannEntropy_conjUnitary (ρ : DensityOp n) (U : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) : vonNeumannEntropy (ρ.conjUnitary U hU) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjIsometry _ _ _

/-- Diagonal entries determine the trace functional calculus, with multiplicity. -/
theorem trace_cfc_diagonal_re (d : n → ℝ) (f : ℝ → ℝ) :
    (cfc f (diagonal (fun i => (d i : ℂ)))).trace.re = ∑ i, f (d i) := by
  let A := diagonal (fun i => (d i : ℂ))
  have hA : A.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    exact funext fun i => Complex.conj_ofReal _
  have hr := hA.roots_charpoly_eq_eigenvalues
  rw [show A.charpoly = _ from charpoly_diagonal _, Polynomial.roots_prod] at hr
  · have hr' : univ.val.map (fun i => (d i : ℂ)) =
        univ.val.map (fun i => (hA.eigenvalues i : ℂ)) := by simpa using hr
    have hm := congrArg (fun s : Multiset ℂ => (s.map (fun z => f z.re)).sum) hr'
    rw [trace_cfc_eq_sum_eigenvalues hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hm.symm
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

@[simp] theorem vonNeumannEntropy_diagState (p : Bounded.Dist n) :
    vonNeumannEntropy (diagState p) = Bounded.shannonEntropy p := by
  rw [shannonEntropy_eq_sum_eta2]
  exact trace_cfc_diagonal_re _ _


private theorem reindex_eq_conjIsometry (ρ : DensityOp n) (e : n ≃ m) :
    ρ.reindex e = ρ.conjIsometry (DensityOp.basisInclusion e.toEmbedding)
      (DensityOp.basisInclusion_isometry _) := by
  apply DensityOp.ext
  have hv : DensityOp.basisInclusion e.toEmbedding = (DensityOp.basisInclusion e.symm.toEmbedding)ᴴ := by
    ext i j
    simp [DensityOp.basisInclusion, Matrix.one_apply, conjTranspose_apply, e.eq_symm_apply, eq_comm]
  change _ = DensityOp.basisInclusion e.toEmbedding * ρ.mat * (DensityOp.basisInclusion e.toEmbedding)ᴴ
  rw [hv, conjTranspose_conjTranspose, DensityOp.basisInclusion_compress]
  rfl

@[simp] theorem vonNeumannEntropy_reindex (ρ : DensityOp n) (e : n ≃ m) :
    vonNeumannEntropy (ρ.reindex e) = vonNeumannEntropy ρ := by
  rw [reindex_eq_conjIsometry, vonNeumannEntropy_conjIsometry]

@[simp] theorem vonNeumannEntropy_pureState (ψ : n → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    vonNeumannEntropy (DensityOp.pureState ψ hψ) = 0 := by
  let p : Bounded.Dist Unit := ⟨fun _ => 1, by simp, by simp⟩
  let V : Matrix n Unit ℂ := fun i _ => ψ i
  have hv : Vᴴ * V = 1 := by
    ext i j
    cases i; cases j
    rw [Matrix.mul_apply]
    change (∑ l, (starRingEnd ℂ) (ψ l) * ψ l) = 1
    simp_rw [mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have he : DensityOp.pureState ψ hψ = (diagState p).conjIsometry V hv := by
    ext i j
    change ψ i * star (ψ j) = (V * (diagState p).mat * Vᴴ) i j
    rw [show (diagState p).mat = 1 from rfl, Matrix.mul_one, Matrix.mul_apply]
    simp only [Fintype.sum_unique]
    rfl
  rw [he, vonNeumannEntropy_conjIsometry, vonNeumannEntropy_diagState, shannonEntropy_eq_sum_eta2]
  simp [p]

/-- Mixing computational basis states is the diagonal state of the pushed-forward law. -/
theorem convexSum_basisState_eq_diagState_map {α : Type*} [Fintype α]
    (p : Bounded.Dist α) (e : α → n) :
    DensityOp.convexSum p (fun a => DensityOp.basisState (e a)) = diagState (p.map e) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [DensityOp.convexSum, diagState, Matrix.sum_apply, Matrix.smul_apply,
      DensityOp.basisState_mat_apply, Complex.real_smul, Finset.sum_filter, eq_comm,
      Complex.ofReal_sum, apply_ite]
  · simp [DensityOp.convexSum, diagState, Matrix.sum_apply, Matrix.smul_apply,
      DensityOp.basisState_mat_apply, diagonal_apply_ne _ h,
      show ∀ a, ¬ (i = e a ∧ j = e a) from fun a ⟨hi,hj⟩ => h (hi.trans hj.symm)]

theorem vonNeumannEntropy_convexSum_basisState {α : Type*} [Fintype α] (p : Bounded.Dist α)
    {e : α → n} (he : Function.Injective e) :
    vonNeumannEntropy (DensityOp.convexSum p fun a => DensityOp.basisState (e a)) =
      Bounded.shannonEntropy p := by
  classical
  rw [convexSum_basisState_eq_diagState_map, vonNeumannEntropy_diagState,
    shannonEntropy_eq_sum_eta2, shannonEntropy_eq_sum_eta2]
  symm
  apply Fintype.sum_of_injective e he
  · intro i hi
    simp [show ∀ a, e a ≠ i from fun a h => hi ⟨a,h⟩]
  · intro a
    simp [he.eq_iff, Finset.sum_filter]


theorem eta2_mul (x y : ℝ) : eta2 (x * y) = y * eta2 x + x * eta2 y := by
  unfold eta2
  rw [Real.negMulLog_mul]
  ring

/-- Entropy computed from any normalized diagonalization by an isometry. -/
theorem vonNeumannEntropy_of_diagonalization (ρ : DensityOp n) (p : Bounded.Dist m)
    (V : Matrix n m ℂ) (hv : Vᴴ * V = 1)
    (h : ρ.mat = V * (diagState p).mat * Vᴴ) :
    vonNeumannEntropy ρ = ∑ i, eta2 (p.pmf i) := by
  have he : ρ = (diagState p).conjIsometry V hv := DensityOp.ext h
  rw [he, vonNeumannEntropy_conjIsometry, vonNeumannEntropy_diagState, shannonEntropy_eq_sum_eta2]

/-- Product probability distribution. -/
def independentDist {a b : Type*} [Fintype a] [Fintype b] (p : Bounded.Dist a)
    (q : Bounded.Dist b) : Bounded.Dist (a × b) where
  pmf x := p.pmf x.1 * q.pmf x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_eq_one := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, q.sum_eq_one, p.sum_eq_one]

theorem diagState_independentDist (p : Bounded.Dist m) (q : Bounded.Dist k) :
    diagState (independentDist p q) = (diagState p).kronecker (diagState q) := by
  apply DensityOp.ext
  simp [diagState, DensityOp.kronecker, diagonal_kronecker_diagonal, independentDist, Complex.ofReal_mul]

theorem vonNeumannEntropy_kronecker (ρ : DensityOp n) (σ : DensityOp m) :
    vonNeumannEntropy (ρ.kronecker σ) = vonNeumannEntropy ρ + vonNeumannEntropy σ := by
  let d := ρ.spectralDist
  let e := σ.spectralDist
  let p := independentDist d e
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix m m ℂ := σ.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have hv : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  have hd : (diagState p).mat = (diagState d).mat ⊗ₖ (diagState e).mat :=
    congrArg DensityOp.mat (diagState_independentDist d e)
  have hr : ρ.mat = U * (diagState d).mat * Uᴴ := ρ.isHermitian.spectral_theorem
  have hs : σ.mat = V * (diagState e).mat * Vᴴ := σ.isHermitian.spectral_theorem
  rw [vonNeumannEntropy_of_diagonalization (ρ.kronecker σ) p (U ⊗ₖ V) hv (by
    change ρ.mat ⊗ₖ σ.mat = _
    rw [hd, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hr, ← hs])]
  change (∑ z : n × m, eta2 (d.pmf z.1 * e.pmf z.2)) = _
  simp only [Fintype.sum_prod_type, eta2_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    e.sum_eq_one, one_mul, ← Finset.mul_sum, d.sum_eq_one, vonNeumannEntropy_eq_sum_eigenvalues]
  rfl

/-- Change of basis from the second state's eigenvectors to the first state's. -/
def eigenbasisTransition (ρ σ : DensityOp n) : unitary (Matrix n n ℂ) :=
  star ρ.isHermitian.eigenvectorUnitary * σ.isHermitian.eigenvectorUnitary

/-- Probabilities of the eigenbasis transition, with row index in the first basis. -/
def eigenbasisOverlap (ρ σ : DensityOp n) : Matrix n n ℝ :=
  fun i j => Complex.normSq ((eigenbasisTransition ρ σ : Matrix n n ℂ) i j)

theorem eigenbasisOverlap_doublyStochastic (ρ σ : DensityOp n) :
    eigenbasisOverlap ρ σ ∈ doublyStochastic ℝ n := by
  let T : Matrix n n ℂ := eigenbasisTransition ρ σ
  have hr : T * Tᴴ = 1 := Unitary.coe_mul_star_self _
  have hc : Tᴴ * T = 1 := Unitary.coe_star_mul_self _
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => Complex.normSq_nonneg _, fun i => ?_, fun j => ?_⟩
  · change ∑ j, Complex.normSq (T i j) = 1
    have h := congrArg (fun A : Matrix n n ℂ => (A i i).re) hr
    simpa only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h
  · change ∑ i, Complex.normSq (T i j) = 1
    have h := congrArg (fun A : Matrix n n ℂ => (A j j).re) hc
    simpa only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Matrix.one_apply_eq, Complex.one_re] using h

/-- Trace pairing in two different eigenbases. -/
theorem trace_mul_cfc_re (ρ σ : DensityOp n) (f : ℝ → ℝ) :
    (ρ.mat * cfc f σ.mat).trace.re =
      ∑ i, ∑ j, eigenbasisOverlap ρ σ i j * ρ.spectralDist.pmf i * f (σ.spectralDist.pmf j) := by
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  let T := Uᴴ * V
  let D := diagonal (fun i => (ρ.spectralDist.pmf i : ℂ))
  let E := diagonal (fun j => (f (σ.spectralDist.pmf j) : ℂ))
  have hd : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
  have he : cfc f σ.mat = V * E * Vᴴ := σ.isHermitian.cfc_eq f
  have ht : (ρ.mat * cfc f σ.mat).trace = (D * T * E * Tᴴ).trace := by
    rw [hd, he, Matrix.mul_assoc U D Uᴴ, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [ht]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [show (D * T * E) i j = (ρ.spectralDist.pmf i : ℂ) * T i j *
        (f (σ.spectralDist.pmf j) : ℂ) by rw [Matrix.mul_diagonal, Matrix.diagonal_mul],
    conjTranspose_apply]
  change _ = Complex.normSq (T i j) * _ * _
  rw [show (ρ.spectralDist.pmf i : ℂ) * T i j * (f (σ.spectralDist.pmf j) : ℂ) * star (T i j) =
      (T i j * star (T i j)) * (ρ.spectralDist.pmf i : ℂ) * (f (σ.spectralDist.pmf j) : ℂ) by ring]
  simp only [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem hasDominatedSupport_iff_mulVec (ρ σ : DensityOp n) :
    HasDominatedSupport ρ σ ↔ ∀ v : n → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0 := by
  constructor
  · intro h v hv
    have hz : WithLp.toLp 2 v ∈ LinearMap.ker σ.mat.toEuclideanLin := by
      change WithLp.toLp 2 (σ.mat *ᵥ v) = 0
      rw [hv]; rfl
    exact congrArg (WithLp.ofLp : EuclideanSpace ℂ n → n → ℂ) (LinearMap.mem_ker.mp (h hz))
  · intro h v hv
    exact congrArg (WithLp.toLp 2) (h v.ofLp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)))

private theorem eigenbasisTransition_mul_eigenvalue (ρ σ : DensityOp n) (i j : n) :
    (((ρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ.mat) *
        (σ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j =
      (ρ.spectralDist.pmf i : ℂ) * (eigenbasisTransition ρ σ : Matrix n n ℂ) i j := by
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => (ρ.spectralDist.pmf i : ℂ))
  have hs : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  change (Uᴴ * ρ.mat * V) i j = _ * (Uᴴ * V) i j
  rw [hs, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul, Matrix.mul_assoc,
    Matrix.diagonal_mul]

theorem eigenbasisOverlap_eq_zero_of_not_supported (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (i j : n) (hi : ρ.spectralDist.pmf i ≠ 0) (hj : σ.spectralDist.pmf j = 0) :
    eigenbasisOverlap ρ σ i j = 0 := by
  let v := σ.isHermitian.eigenvectorBasis j
  have hz : σ.mat *ᵥ v.ofLp = 0 := by
    rw [σ.isHermitian.mulVec_eigenvectorBasis]
    change σ.spectralDist.pmf j • _ = _
    rw [hj, zero_smul]
  have h := (hasDominatedSupport_iff_mulVec ρ σ).mp hs _ hz
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  have hc : (Uᴴ * ρ.mat * V).col j = 0 := by
    rw [Matrix.mul_assoc, col_mul_eq_mulVec_col, col_mul_eq_mulVec_col]
    change Uᴴ *ᵥ (ρ.mat *ᵥ v.ofLp) = 0
    rw [h, mulVec_zero]
  have he := congrFun hc i
  change (Uᴴ * ρ.mat * V) i j = 0 at he
  rw [eigenbasisTransition_mul_eigenvalue] at he
  simp [eigenbasisOverlap, (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hi)]

/-- Scalar remainder in Klein's inequality in bits, with the linear term removed. -/
def kleinRemainder (x y : ℝ) : ℝ :=
  x * (Real.logb 2 x - Real.logb 2 y) - (x-y) / Real.log 2

private theorem kleinRemainder_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x ≠ 0 → y ≠ 0) (hne : x ≠ y) : 0 < kleinRemainder x y := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [kleinRemainder, neg_div] using div_pos (lt_of_le_of_ne hy hne) h2
  · have hpy := lt_of_le_of_ne hy (Ne.symm (hs h.ne'))
    have ht := Real.self_sub_one_lt_mul_log (div_nonneg hx hy)
      (show x / y ≠ 1 by rwa [ne_eq, div_eq_one_iff_eq hpy.ne'])
    have hh := mul_lt_mul_of_pos_right ht hpy
    rw [Real.log_div h.ne' hpy.ne'] at hh
    field_simp [hpy.ne'] at hh
    unfold kleinRemainder Real.logb
    field_simp [h2.ne']
    nlinarith

private theorem kleinRemainder_self (x : ℝ) : kleinRemainder x x = 0 := by simp [kleinRemainder]

theorem relativeEntropy_eq_sum_remainder (ρ σ : DensityOp n) :
    quantumRelEntropyReal ρ σ = ∑ i, ∑ j, eigenbasisOverlap ρ σ i j *
      kleinRemainder (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j) := by
  let w := eigenbasisOverlap ρ σ
  let x := ρ.spectralDist.pmf
  let y := σ.spectralDist.pmf
  have hw := eigenbasisOverlap_doublyStochastic ρ σ
  have row (f : n → ℝ) : (∑ i, ∑ j, w i j * f i) = ∑ i, f i := by
    simp only [← Finset.sum_mul, w, sum_row_of_mem_doublyStochastic hw, one_mul]
  have col (f : n → ℝ) : (∑ i, ∑ j, w i j * f j) = ∑ j, f j := by
    rw [sum_comm]
    simp only [← Finset.sum_mul, w, sum_col_of_mem_doublyStochastic hw, one_mul]
  rw [quantumRelEntropyReal, trace_mul_cfc_re, vonNeumannEntropy_eq_sum_eigenvalues]
  change -(∑ i, eta2 (x i)) - (∑ i, ∑ j, w i j * x i * Real.logb 2 (y j)) =
    ∑ i, ∑ j, w i j * kleinRemainder (x i) (y j)
  have he i j : w i j * kleinRemainder (x i) (y j) =
      -(w i j * eta2 (x i)) - w i j * x i * Real.logb 2 (y j) -
      (w i j * x i - w i j * y j) / Real.log 2 := by
    rw [kleinRemainder, eta2_eq]; ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, row, col]
  rw [show ∑ i, x i = 1 from ρ.spectralDist.sum_eq_one, show ∑ j, y j = 1 from σ.spectralDist.sum_eq_one]
  ring

private theorem weighted_klein_nonneg (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) (i j : n) :
    0 ≤ eigenbasisOverlap ρ σ i j * kleinRemainder (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j) := by
  by_cases hw : eigenbasisOverlap ρ σ i j = 0
  · simp [hw]
  by_cases he : ρ.spectralDist.pmf i = σ.spectralDist.pmf j
  · simp [he, kleinRemainder_self]
  exact mul_nonneg (Complex.normSq_nonneg _) (kleinRemainder_pos
    (ρ.spectralDist.nonneg i) (σ.spectralDist.nonneg j)
    (fun hi hj => hw (eigenbasisOverlap_eq_zero_of_not_supported ρ σ hs i j hi hj)) he).le

theorem quantumRelEntropyReal_nonneg (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) :
    0 ≤ quantumRelEntropyReal ρ σ := by
  rw [relativeEntropy_eq_sum_remainder]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => weighted_klein_nonneg ρ σ hs i j

theorem quantumRelEntropy_nonneg (ρ σ : DensityOp n) : 0 ≤ quantumRelEntropy ρ σ := by
  classical
  by_cases h : HasDominatedSupport ρ σ
  · simpa [quantumRelEntropy, h] using quantumRelEntropyReal_nonneg ρ σ h
  · simp [quantumRelEntropy, h]

theorem trace_mul_log_self (ρ : DensityOp n) :
    (ρ.mat * cfc (Real.logb 2) ρ.mat).trace.re = -vonNeumannEntropy ρ := by
  have ht : eigenbasisTransition ρ ρ = 1 := Unitary.star_mul_self _
  rw [trace_mul_cfc_re, vonNeumannEntropy_eq_sum_eigenvalues, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp [eigenbasisOverlap, ht, Matrix.one_apply, eta2_eq, DensityOp.spectralDist,
    ite_mul, apply_ite]

@[simp] theorem quantumRelEntropyReal_self (ρ : DensityOp n) : quantumRelEntropyReal ρ ρ = 0 := by
  rw [quantumRelEntropyReal, trace_mul_log_self, sub_self]

@[simp] theorem quantumRelEntropy_self (ρ : DensityOp n) : quantumRelEntropy ρ ρ = 0 := by
  classical
  simp [quantumRelEntropy, show HasDominatedSupport ρ ρ from le_rfl]

theorem quantumRelEntropy_eq_zero_iff (ρ σ : DensityOp n) :
    quantumRelEntropy ρ σ = 0 ↔ ρ = σ := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ quantumRelEntropy_self σ⟩
  by_cases hs : HasDominatedSupport ρ σ
  · have hz : quantumRelEntropyReal ρ σ = 0 := by simpa [quantumRelEntropy, hs] using h
    rw [relativeEntropy_eq_sum_remainder] at hz
    have hz' i j := (sum_eq_zero_iff_of_nonneg (fun j _ => weighted_klein_nonneg ρ σ hs i j)).mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => weighted_klein_nonneg ρ σ hs i j)).mp
        hz i (mem_univ i)) j (mem_univ j)
    let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
    let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
    let D := (diagState ρ.spectralDist).mat
    let E := (diagState σ.spectralDist).mat
    have hD : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
    have hE : σ.mat = V * E * Vᴴ := σ.isHermitian.spectral_theorem
    have he : D * (Uᴴ * V) = (Uᴴ * V) * E := by
      ext i j
      dsimp only [D, E, diagState]
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      change (ρ.spectralDist.pmf i : ℂ) * (Uᴴ * V) i j = (Uᴴ * V) i j * (σ.spectralDist.pmf j : ℂ)
      by_cases ht : (Uᴴ * V) i j = 0
      · simp [ht]
      have hw : eigenbasisOverlap ρ σ i j ≠ 0 := fun hw => ht (Complex.normSq_eq_zero.mp hw)
      have hl : ρ.spectralDist.pmf i = σ.spectralDist.pmf j := by
        by_contra hn
        have hp := kleinRemainder_pos (ρ.spectralDist.nonneg i) (σ.spectralDist.nonneg j)
          (fun hi hj => hw (eigenbasisOverlap_eq_zero_of_not_supported ρ σ hs i j hi hj)) hn
        exact hp.ne' ((mul_eq_zero.mp (hz' i j)).resolve_left hw)
      rw [hl, mul_comm]
    apply DensityOp.ext
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
    calc
      ρ.mat = U * (D * (Uᴴ * V)) * Vᴴ := by rw [hD]; simp [Matrix.mul_assoc, hv]
      _ = U * ((Uᴴ * V) * E) * Vᴴ := by rw [he]
      _ = σ.mat := by rw [hE]; simp [← Matrix.mul_assoc, hu]
  · simp [quantumRelEntropy, hs] at h

theorem hasDominatedSupport_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) {a : α} (ha : 0 < p.pmf a) :
    HasDominatedSupport (ρ a) (DensityOp.convexSum p ρ) := by
  rw [hasDominatedSupport_iff_mulVec]
  intro v hv
  apply (ρ a).posSemidef.dotProduct_mulVec_zero_iff.mp
  have hz := congrArg (fun w => star v ⬝ᵥ w) hv
  simp only [DensityOp.convexSum, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    dotProduct_zero, Complex.real_smul] at hz
  have hn i : 0 ≤ (p.pmf i : ℂ) * (star v ⬝ᵥ (ρ i).mat *ᵥ v) :=
    mul_nonneg (by exact_mod_cast p.nonneg i) ((ρ i).posSemidef.dotProduct_mulVec_nonneg _)
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hz a (mem_univ a))).resolve_left
    (Complex.ofReal_ne_zero.mpr ha.ne')

/-- The mixture is supported on the reference precisely when every occupied component is. -/
theorem hasDominatedSupport_convexSum_left_iff {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) (ω : DensityOp n) :
    HasDominatedSupport (DensityOp.convexSum p ρ) ω ↔ ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) ω := by
  constructor
  · intro hs a ha
    exact le_trans hs (hasDominatedSupport_convexSum p ρ ha)
  · intro hs
    rw [hasDominatedSupport_iff_mulVec]
    intro v hv
    simp only [DensityOp.convexSum, sum_mulVec, smul_mulVec]
    apply sum_eq_zero
    intro a _
    rcases (p.nonneg a).eq_or_lt with h | h
    · simp [← h]
    · rw [(hasDominatedSupport_iff_mulVec ..).mp (hs a h) v hv, smul_zero]

private theorem mean_relEntropyReal {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) (ω : DensityOp n) :
    ∑ a, p.pmf a * quantumRelEntropyReal (ρ a) ω =
      -(∑ a, p.pmf a * vonNeumannEntropy (ρ a)) -
        ((DensityOp.convexSum p ρ).mat * cfc (Real.logb 2) ω.mat).trace.re := by
  simp [quantumRelEntropyReal, DensityOp.convexSum, mul_sub, Finset.sum_mul, Complex.re_sum,
    sum_sub_distrib, sum_neg_distrib]

/-- The ensemble entropy gain equals its mean relative entropy to the mixture. -/
theorem holevoChi_eq_sum_relEntropy {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp n) :
    vonNeumannEntropy (DensityOp.convexSum p ρ) - ∑ a, p.pmf a * vonNeumannEntropy (ρ a) =
      ∑ a with 0 < p.pmf a, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) := by
  classical
  rw [sum_filter_of_ne (fun a _ h => lt_of_le_of_ne (p.nonneg a) (fun he => h (by simp [← he]))),
    mean_relEntropyReal, trace_mul_log_self]
  ring

/-- The weighted extended-real sum reduces to the trace formula on occupied, supported pairs. -/
theorem sum_quantumRelEntropy_of_supported {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) (hs : ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) (σ a)) :
    ∑ a, (p.pmf a : EReal) * quantumRelEntropy (ρ a) (σ a) =
      ((∑ a, p.pmf a * quantumRelEntropyReal (ρ a) (σ a) : ℝ) : EReal) := by
  rw [EReal.coe_finsetSum]
  apply sum_congr rfl
  intro a _
  rcases (p.nonneg a).eq_or_lt with h | h
  · simp [← h]
  · simp [quantumRelEntropy, hs a h]

/-- One occupied, unsupported component makes the extended-real mean infinite. -/
theorem sum_quantumRelEntropy_of_not_supported {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) (hs : ¬ ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) (σ a)) :
    ∑ a, (p.pmf a : EReal) * quantumRelEntropy (ρ a) (σ a) = ⊤ := by
  push Not at hs
  obtain ⟨a,ha,h⟩ := hs
  apply top_unique
  have ht : (p.pmf a : EReal) * quantumRelEntropy (ρ a) (σ a) = ⊤ := by
    simp [quantumRelEntropy, h, EReal.coe_mul_top_of_pos ha]
  rw [← ht]
  exact single_le_sum (fun i _ => mul_nonneg (EReal.coe_nonneg.mpr (p.nonneg i)) (quantumRelEntropy_nonneg _ _))
    (mem_univ a)

/-- Donald's identity for an arbitrary reference state, including infinite relative entropies. -/
theorem donald_identity {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp n) (ω : DensityOp n) :
    ∑ a, (p.pmf a : EReal) * quantumRelEntropy (ρ a) ω =
      (∑ a, (p.pmf a : EReal) * quantumRelEntropy (ρ a) (DensityOp.convexSum p ρ)) +
        quantumRelEntropy (DensityOp.convexSum p ρ) ω := by
  rw [sum_quantumRelEntropy_of_supported p ρ _ (fun _ ha => hasDominatedSupport_convexSum p ρ ha)]
  by_cases hs : HasDominatedSupport (DensityOp.convexSum p ρ) ω
  · rw [sum_quantumRelEntropy_of_supported p ρ _ ((hasDominatedSupport_convexSum_left_iff ..).mp hs)]
    rw [quantumRelEntropy, ite_eq_left hs, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      mean_relEntropyReal, mean_relEntropyReal, trace_mul_log_self, quantumRelEntropyReal]
    ring
  · rw [sum_quantumRelEntropy_of_not_supported p ρ _ (mt (hasDominatedSupport_convexSum_left_iff ..).mpr hs)]
    simp only [quantumRelEntropy, hs, ite_false, EReal.coe_add_top]

/-- Donald's identity in real values when the average state is supported on the reference. -/
theorem donald_identity_real {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp n)
    (ω : DensityOp n) (hs : HasDominatedSupport (DensityOp.convexSum p ρ) ω) :
    ∑ a, p.pmf a * quantumRelEntropyReal (ρ a) ω =
      (∑ a, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ)) +
        quantumRelEntropyReal (DensityOp.convexSum p ρ) ω := by
  have h := donald_identity p ρ ω
  rw [sum_quantumRelEntropy_of_supported p ρ _ ((hasDominatedSupport_convexSum_left_iff ..).mp hs),
    sum_quantumRelEntropy_of_supported p ρ _ (fun _ ha => hasDominatedSupport_convexSum p ρ ha)] at h
  simpa only [quantumRelEntropy, hs, ite_true, ← EReal.coe_add, EReal.coe_eq_coe_iff] using h

theorem vonNeumannEntropy_concave {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp n) :
    (∑ a, p.pmf a * vonNeumannEntropy (ρ a)) ≤ vonNeumannEntropy (DensityOp.convexSum p ρ) := by
  rw [← sub_nonneg, holevoChi_eq_sum_relEntropy]
  exact sum_nonneg fun a ha => mul_nonneg (p.nonneg a)
    (quantumRelEntropyReal_nonneg _ _ (hasDominatedSupport_convexSum p ρ (mem_filter.mp ha).2))

theorem hasDominatedSupport_conjIsometry (ρ σ : DensityOp n) (V : Matrix m n ℂ)
    (hv : Vᴴ * V = 1) : HasDominatedSupport (ρ.conjIsometry V hv) (σ.conjIsometry V hv) ↔
      HasDominatedSupport ρ σ := by
  rw [hasDominatedSupport_iff_mulVec, hasDominatedSupport_iff_mulVec]
  have inj (x : n → ℂ) (h : V *ᵥ x = 0) : x = 0 := by
    have h' := congrArg (fun w => Vᴴ *ᵥ w) h
    simpa only [mulVec_mulVec, hv, one_mulVec, mulVec_zero] using h'
  constructor
  · intro h v hz
    have h' := h (V *ᵥ v)
    have hcancel : Vᴴ *ᵥ (V *ᵥ v) = v := by rw [mulVec_mulVec, hv, one_mulVec]
    simp only [DensityOp.conjIsometry, ← mulVec_mulVec, hcancel, hz, mulVec_zero, forall_const] at h'
    exact inj _ h'
  · intro h v hz
    simp only [DensityOp.conjIsometry, ← mulVec_mulVec] at hz ⊢
    rw [h _ (inj _ hz), mulVec_zero]

theorem quantumRelEntropyReal_conjIsometry (ρ σ : DensityOp n) (V : Matrix m n ℂ)
    (hv : Vᴴ * V = 1) : quantumRelEntropyReal (ρ.conjIsometry V hv) (σ.conjIsometry V hv) =
      quantumRelEntropyReal ρ σ := by
  have hc : ContinuousOn (Real.logb 2) (quasispectrum ℝ σ.mat) := by
    rw [quasispectrum_eq_spectrum_union_zero]
    exact ((Set.toFinite _).union (Set.finite_singleton _)).continuousOn _
  rw [quantumRelEntropyReal, quantumRelEntropyReal, vonNeumannEntropy_conjIsometry,
    cfc_conjIsometry σ V hv _ hc Real.logb_zero, DensityOp.trace_conjIsometry_mul]
  simp [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv]

@[simp] theorem quantumRelEntropy_conjIsometry (ρ σ : DensityOp n) (V : Matrix m n ℂ)
    (hv : Vᴴ * V = 1) :
    quantumRelEntropy (ρ.conjIsometry V hv) (σ.conjIsometry V hv) = quantumRelEntropy ρ σ := by
  classical
  simp only [quantumRelEntropy, hasDominatedSupport_conjIsometry, quantumRelEntropyReal_conjIsometry]

@[simp] theorem quantumRelEntropy_conjUnitary (ρ σ : DensityOp n) (U : Matrix n n ℂ)
    (hu : U * Uᴴ = 1) :
    quantumRelEntropy (ρ.conjUnitary U hu) (σ.conjUnitary U hu) = quantumRelEntropy ρ σ :=
  quantumRelEntropy_conjIsometry _ _ _ _

@[simp] theorem quantumRelEntropy_reindex (ρ σ : DensityOp n) (e : n ≃ m) :
    quantumRelEntropy (ρ.reindex e) (σ.reindex e) = quantumRelEntropy ρ σ := by
  rw [reindex_eq_conjIsometry, reindex_eq_conjIsometry, quantumRelEntropy_conjIsometry]

/-- Functional calculus acts entrywise on a real diagonal, including at zero. -/
theorem cfc_real_diagonal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  let A : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let x := hA.eigenvalues
  have hr : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have he : A * U = U * diagonal (fun i => (x i : ℂ)) := by
    conv_lhs => rw [hA.spectral_theorem]
    change U * diagonal _ * Uᴴ * U = _
    rw [Matrix.mul_assoc _ Uᴴ, hl, Matrix.mul_one]
    rfl
  have he' : diagonal (fun i => (f (d i) : ℂ)) * U = U * diagonal (fun i => (f (x i) : ℂ)) := by
    ext i j
    have hij := congrArg (fun M : Matrix n n ℂ => M i j) he
    change (diagonal (fun i => (d i : ℂ)) * U) i j = (U * diagonal (fun i => (x i : ℂ))) i j at hij
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hz : U i j = 0
    · simp [hz]
    · have h : (d i : ℂ) = (x j : ℂ) := mul_right_cancel₀ hz (hij.trans (mul_comm _ _))
      rw [Complex.ofReal_injective h, mul_comm]
  rw [hA.cfc_eq]
  change U * diagonal (fun i => (f (x i) : ℂ)) * Uᴴ = _
  rw [← he', Matrix.mul_assoc, hr, Matrix.mul_one]

/-- Distribution of the computational basis measurement. -/
def DensityOp.diagonalDist (ρ : DensityOp n) : Bounded.Dist n where
  pmf i := (ρ.mat i i).re
  nonneg i := (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  sum_eq_one := by simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using ρ.trace_re

theorem trace_mul_cfc_diagState (ρ : DensityOp n) (q : Bounded.Dist n) (f : ℝ → ℝ) :
    (ρ.mat * cfc f (diagState q).mat).trace.re = ∑ i, ρ.diagonalDist.pmf i * f (q.pmf i) := by
  simp [diagState, cfc_real_diagonal, Matrix.trace, Matrix.mul_diagonal, Complex.re_sum,
    Complex.mul_re, DensityOp.diagonalDist]

theorem hasDominatedSupport_diagState_iff (ρ : DensityOp n) (q : Bounded.Dist n) :
    HasDominatedSupport ρ (diagState q) ↔ ∀ i, q.pmf i = 0 → ρ.diagonalDist.pmf i = 0 := by
  rw [hasDominatedSupport_iff_mulVec]
  constructor
  · intro h i hi
    have hz : (diagState q).mat *ᵥ Pi.single i 1 = 0 := by
      simp [diagState, hi]
    have := congrFun (h _ hz) i
    rw [mulVec_single_one] at this
    exact congrArg Complex.re this
  · intro h v hv
    funext i
    apply sum_eq_zero
    intro j _
    by_cases hz : q.pmf j = 0
    · have hj : ρ.mat j j = 0 := (Complex.eq_re_of_ofReal_le
          (r := 0) (by simpa using (ρ.posSemidef.diag_nonneg : 0 ≤ ρ.mat j j))).trans
          (by change ((ρ.diagonalDist.pmf j : ℝ) : ℂ) = 0; rw [h j hz, Complex.ofReal_zero])
      have hc : ρ.mat *ᵥ Pi.single j 1 = 0 := ρ.posSemidef.dotProduct_mulVec_zero_iff.mp (by
        rw [← Pi.single_star, star_one, single_dotProduct, one_mul, mulVec_single_one]
        exact hj)
      rw [mulVec_single_one] at hc
      have hc' : ρ.mat i j = 0 := congrFun hc i
      simp [hc']
    · have hz' := congrFun hv j
      change (diagonal _ *ᵥ v) j = 0 at hz'
      rw [mulVec_diagonal] at hz'
      rw [(mul_eq_zero.mp hz').resolve_left (Complex.ofReal_ne_zero.mpr hz), mul_zero]

@[simp] theorem unitary_mul_conjTranspose (U : unitary (Matrix n n ℂ)) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self _

@[simp] theorem unitary_conjTranspose_mul (U : unitary (Matrix n n ℂ)) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self _

/-- In the eigenbasis, a state is the diagonal of its spectral distribution. -/
theorem DensityOp.toEigenbasis_eq_diagState (ρ : DensityOp n) :
    ρ.conjIsometry (ρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ (by simp) = diagState ρ.spectralDist := by
  apply DensityOp.ext
  exact ρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem partialTraceRight_local_conjugation (M : Matrix (m × k) (m × k) ℂ) (U : Matrix m m ℂ)
    (V : Matrix k k ℂ) (hv : Vᴴ * V = 1) :
    partialTraceRight ((U ⊗ₖ V) * M * (U ⊗ₖ V)ᴴ) = U * partialTraceRight M * Uᴴ := by
  have h : U ⊗ₖ V = (U ⊗ₖ (1 : Matrix k k ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ V) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h, conjTranspose_mul, Matrix.mul_assoc _ _ M, ← Matrix.mul_assoc _ _ (U ⊗ₖ _)ᴴ,
    Matrix.mul_assoc (U ⊗ₖ _), partialTraceRight_conj_kronecker_one,
    partialTraceRight_bulk_isometry hv]

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
private theorem submatrix_swap_kronecker (U : Matrix m m ℂ) (V : Matrix k k ℂ) :
    (U ⊗ₖ V).submatrix (Equiv.prodComm k m) (Equiv.prodComm k m) = V ⊗ₖ U := by
  ext i j
  exact mul_comm _ _

private theorem partialTraceLeft_local_conjugation (M : Matrix (m × k) (m × k) ℂ)
    (U : Matrix m m ℂ) (hu : Uᴴ * U = 1) (V : Matrix k k ℂ) :
    let e := Equiv.prodComm k m
    partialTraceRight (((U ⊗ₖ V) * M * (U ⊗ₖ V)ᴴ).submatrix e e) =
      V * partialTraceRight (M.submatrix e e) * Vᴴ := by
  intro e
  simp only [← submatrix_mul_equiv (e₂ := e), ← conjTranspose_submatrix, submatrix_swap_kronecker,
    partialTraceRight_local_conjugation _ _ _ hu, e]

/-- Express a bipartite state in the product of its marginal eigenbases. -/
def DensityOp.inMarginalEigenbasis (ρ : DensityOp (m × k)) : DensityOp (m × k) :=
  ρ.conjIsometry ((ρ.partialTraceRight.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ ⊗ₖ
    (ρ.partialTraceLeft.isHermitian.eigenvectorUnitary : Matrix k k ℂ)ᴴ) (by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]; simp)

theorem marginalEigenbasis_partialTraceRight (ρ : DensityOp (m × k)) :
    ρ.inMarginalEigenbasis.partialTraceRight = diagState ρ.partialTraceRight.spectralDist := by
  rw [← DensityOp.toEigenbasis_eq_diagState]
  apply DensityOp.ext
  exact partialTraceRight_local_conjugation _ _ _ (by simp)

theorem marginalEigenbasis_partialTraceLeft (ρ : DensityOp (m × k)) :
    ρ.inMarginalEigenbasis.partialTraceLeft = diagState ρ.partialTraceLeft.spectralDist := by
  rw [← DensityOp.toEigenbasis_eq_diagState]
  apply DensityOp.ext
  exact partialTraceLeft_local_conjugation _ _ (by simp) _

private theorem diagonal_marginals (ρ : DensityOp (m × k)) :
    (∀ i, ∑ j, ρ.diagonalDist.pmf (i,j) = ρ.partialTraceRight.diagonalDist.pmf i) ∧
    (∀ j, ∑ i, ρ.diagonalDist.pmf (i,j) = ρ.partialTraceLeft.diagonalDist.pmf j) := by
  constructor <;> intro i <;> exact (Complex.re_sum ..).symm

@[simp] theorem diagonalDist_diagState (p : Bounded.Dist n) : (diagState p).diagonalDist = p := by
  ext i
  simp [DensityOp.diagonalDist, diagState]

private theorem marginalEigenbasis_diagonalDist (ρ : DensityOp (m × k)) :
    (∀ i, ∑ j, ρ.inMarginalEigenbasis.diagonalDist.pmf (i,j) = ρ.partialTraceRight.spectralDist.pmf i) ∧
    (∀ j, ∑ i, ρ.inMarginalEigenbasis.diagonalDist.pmf (i,j) = ρ.partialTraceLeft.spectralDist.pmf j) := by
  simpa only [marginalEigenbasis_partialTraceRight, marginalEigenbasis_partialTraceLeft,
    diagonalDist_diagState] using diagonal_marginals ρ.inMarginalEigenbasis

private theorem joint_pmf_zero_of_marginal_zero (ρ : DensityOp (m × k)) (i : m) (j : k)
    (h : ρ.partialTraceRight.spectralDist.pmf i = 0 ∨ ρ.partialTraceLeft.spectralDist.pmf j = 0) :
    ρ.inMarginalEigenbasis.diagonalDist.pmf (i,j) = 0 := by
  obtain ⟨hl,hr⟩ := marginalEigenbasis_diagonalDist ρ
  rcases h with h | h
  · exact (sum_eq_zero_iff_of_nonneg (fun t _ => ρ.inMarginalEigenbasis.diagonalDist.nonneg (i,t))).mp
      ((hl i).trans h) j (mem_univ j)
  · exact (sum_eq_zero_iff_of_nonneg (fun t _ => ρ.inMarginalEigenbasis.diagonalDist.nonneg (t,j))).mp
      ((hr j).trans h) i (mem_univ i)

private theorem conjugate_kronecker (ρ : DensityOp m) (σ : DensityOp k) (U : Matrix m m ℂ)
    (V : Matrix k k ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (ρ.kronecker σ).conjIsometry (U ⊗ₖ V) (by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]) =
      (ρ.conjIsometry U hu).kronecker (σ.conjIsometry V hv) := by
  apply DensityOp.ext
  simp only [DensityOp.conjIsometry, DensityOp.kronecker, conjTranspose_kronecker, ← mul_kronecker_mul]

theorem hasDominatedSupport_kronecker_marginals (ρ : DensityOp (m × k)) :
    HasDominatedSupport ρ (ρ.partialTraceRight.kronecker ρ.partialTraceLeft) := by
  let U := (ρ.partialTraceRight.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ
  let V := (ρ.partialTraceLeft.isHermitian.eigenvectorUnitary : Matrix k k ℂ)ᴴ
  have hu : Uᴴ * U = 1 := by simp [U]
  have hv : Vᴴ * V = 1 := by simp [V]
  rw [← hasDominatedSupport_conjIsometry _ _ (U ⊗ₖ V) (by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]),
    conjugate_kronecker _ _ _ _ hu hv, DensityOp.toEigenbasis_eq_diagState,
    DensityOp.toEigenbasis_eq_diagState, ← diagState_independentDist, hasDominatedSupport_diagState_iff]
  intro ⟨i,j⟩ h
  exact joint_pmf_zero_of_marginal_zero ρ i j (mul_eq_zero.mp h)

theorem quantumMutualInfo_eq_relEntropy (ρ : DensityOp (m × k)) :
    quantumMutualInfo ρ = quantumRelEntropyReal ρ (ρ.partialTraceRight.kronecker ρ.partialTraceLeft) := by
  let U := (ρ.partialTraceRight.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ
  let V := (ρ.partialTraceLeft.isHermitian.eigenvectorUnitary : Matrix k k ℂ)ᴴ
  have hu : Uᴴ * U = 1 := by simp [U]
  have hv : Vᴴ * V = 1 := by simp [V]
  rw [← quantumRelEntropyReal_conjIsometry _ _ (U ⊗ₖ V) (by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]),
    conjugate_kronecker _ _ _ _ hu hv, DensityOp.toEigenbasis_eq_diagState,
    DensityOp.toEigenbasis_eq_diagState, ← diagState_independentDist, quantumRelEntropyReal,
    vonNeumannEntropy_conjIsometry, trace_mul_cfc_diagState, Fintype.sum_prod_type]
  let w := ρ.inMarginalEigenbasis.diagonalDist.pmf
  let x := ρ.partialTraceRight.spectralDist.pmf
  let y := ρ.partialTraceLeft.spectralDist.pmf
  have splitlog i j : w (i,j) * Real.logb 2 (x i * y j) =
      w (i,j) * Real.logb 2 (x i) + w (i,j) * Real.logb 2 (y j) := by
    by_cases h : x i = 0 ∨ y j = 0
    · have hz : w (i,j) = 0 := joint_pmf_zero_of_marginal_zero ρ i j h
      simp [hz]
    · rw [Real.logb_mul (fun hx => h (Or.inl hx)) (fun hy => h (Or.inr hy)), mul_add]
  obtain ⟨hl,hr⟩ := marginalEigenbasis_diagonalDist ρ
  change quantumMutualInfo ρ = -vonNeumannEntropy ρ - ∑ i, ∑ j, w (i,j) * Real.logb 2 (x i * y j)
  have hx (i : m) : ∑ j, w (i,j) = x i := hl i
  have hy (j : k) : ∑ i, w (i,j) = y j := hr j
  simp only [splitlog, sum_add_distrib, ← sum_mul, hx]
  rw [sum_comm (f := fun i j => w (i,j) * Real.logb 2 (y j))]
  simp only [← sum_mul, hy, quantumMutualInfo]
  rw [vonNeumannEntropy_eq_sum_eigenvalues ρ.partialTraceRight, vonNeumannEntropy_eq_sum_eigenvalues ρ.partialTraceLeft]
  change (∑ i, eta2 (x i)) + (∑ j, eta2 (y j)) - _ = _
  simp only [eta2_eq, mul_neg, sum_neg_distrib]
  ring

theorem quantumMutualInfo_nonneg (ρ : DensityOp (m × k)) : 0 ≤ quantumMutualInfo ρ := by
  rw [quantumMutualInfo_eq_relEntropy]
  exact quantumRelEntropyReal_nonneg _ _ (hasDominatedSupport_kronecker_marginals ρ)

theorem quantumMutualInfo_eq_zero_iff (ρ : DensityOp (m × k)) :
    quantumMutualInfo ρ = 0 ↔ ρ = ρ.partialTraceRight.kronecker ρ.partialTraceLeft := by
  rw [← quantumRelEntropy_eq_zero_iff, quantumMutualInfo_eq_relEntropy]
  simp [quantumRelEntropy, hasDominatedSupport_kronecker_marginals]

theorem vonNeumannEntropy_subadditive (ρ : DensityOp (m × k)) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy ρ.partialTraceRight + vonNeumannEntropy ρ.partialTraceLeft :=
  sub_nonneg.mp (quantumMutualInfo_nonneg ρ)

/-- The entropy of a classical register with conditional quantum states. -/
theorem vonNeumannEntropy_cqState {α : Type*} [Fintype α] [DecidableEq α]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) :
    vonNeumannEntropy (cqState p ρ) = Bounded.shannonEntropy p + ∑ a, p.pmf a * vonNeumannEntropy (ρ a) := by
  let d (a : α) := (ρ a).spectralDist
  let U (a : α) : Matrix n n ℂ := (ρ a).isHermitian.eigenvectorUnitary
  let q : Bounded.Dist (n × α) := ⟨fun x => p.pmf x.2 * (d x.2).pmf x.1,
    fun x => mul_nonneg (p.nonneg _) ((d _).nonneg _), by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [← mul_sum, Bounded.Dist.sum_eq_one, mul_one]⟩
  let τ := (cqState p ρ).reindex (Equiv.prodComm α n)
  have hm : τ.mat = blockDiagonal (fun a => p.pmf a • (ρ a).mat) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change (∑ c, p.pmf c • ((DensityOp.basisState c).mat ⊗ₖ (ρ c).mat)) (a,i) (b,j) = _
    by_cases h : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.smul_apply, DensityOp.basisState_mat_apply, blockDiagonal_apply,
        ite_mul, smul_ite]
    · simp [Matrix.sum_apply, Matrix.smul_apply, DensityOp.basisState_mat_apply,
        blockDiagonal_apply, h, show ∀ c, ¬(a = c ∧ b = c) from fun _ ⟨ha,hb⟩ => h (ha.trans hb.symm)]
  have hU : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [U, unitary_conjTranspose_mul]
    exact blockDiagonal_one
  have hd : (diagState q).mat = blockDiagonal (fun a => diagonal fun i => ((p.pmf a * (d a).pmf i : ℝ) : ℂ)) :=
    (blockDiagonal_diagonal (fun a i => ((p.pmf a * (d a).pmf i : ℝ) : ℂ))).symm
  have he : τ.mat = blockDiagonal U * (diagState q).mat * (blockDiagonal U)ᴴ := by
    rw [hm, hd, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    congr 1
    funext a
    have hs : (ρ a).mat = U a * (diagState (d a)).mat * (U a)ᴴ := (ρ a).isHermitian.spectral_theorem
    rw [hs, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [diagState, Matrix.smul_apply, h, Complex.real_smul]
  rw [← vonNeumannEntropy_reindex (cqState p ρ) (Equiv.prodComm α n),
    vonNeumannEntropy_of_diagonalization τ q _ hU he, shannonEntropy_eq_sum_eta2, Fintype.sum_prod_type,
    sum_comm]
  change (∑ a, ∑ i, eta2 (p.pmf a * (d a).pmf i)) = _
  simp only [eta2_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Bounded.Dist.sum_eq_one, one_mul,
    ← Finset.mul_sum, vonNeumannEntropy_eq_sum_eigenvalues]
  rfl

theorem partialTraceRight_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp (m × k)) :
    (DensityOp.convexSum p ρ).partialTraceRight = DensityOp.convexSum p (fun a => (ρ a).partialTraceRight) := by
  ext i j
  simp only [DensityOp.partialTraceRight, partialTraceRight, DensityOp.convexSum, Matrix.sum_apply,
    Matrix.smul_apply, Finset.smul_sum]
  exact sum_comm

theorem partialTraceLeft_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ : α → DensityOp (m × k)) :
    (DensityOp.convexSum p ρ).partialTraceLeft = DensityOp.convexSum p (fun a => (ρ a).partialTraceLeft) := by
  ext i j
  simp only [DensityOp.partialTraceLeft, DensityOp.reindex, DensityOp.partialTraceRight, partialTraceRight,
    DensityOp.convexSum, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
  exact sum_comm

@[simp] theorem partialTraceLeft_kronecker (ρ : DensityOp m) (σ : DensityOp k) :
    (ρ.kronecker σ).partialTraceLeft = σ := by
  ext i j
  change (∑ a, ρ.mat a a * σ.mat i j) = _
  rw [← Finset.sum_mul, show (∑ a, ρ.mat a a) = 1 from ρ.trace_eq_one, one_mul]

@[simp] theorem partialTraceRight_cqState {α : Type*} [Fintype α] [DecidableEq α]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) : (cqState p ρ).partialTraceRight = diagState p := by
  simp only [cqState, partialTraceRight_convexSum, partialTraceRight_kronecker]
  rw [convexSum_basisState_eq_diagState_map]
  congr 1
  ext i
  simp [Bounded.Dist.map, Finset.sum_filter]

@[simp] theorem partialTraceLeft_cqState {α : Type*} [Fintype α] [DecidableEq α]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) : (cqState p ρ).partialTraceLeft = DensityOp.convexSum p ρ := by
  simp [cqState, partialTraceLeft_convexSum]

/-- Mutual information of a classical label and its quantum preparation is the Holevo quantity. -/
theorem quantumMutualInfo_cqState {α : Type*} [Fintype α] [DecidableEq α] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) : quantumMutualInfo (cqState p ρ) =
      vonNeumannEntropy (DensityOp.convexSum p ρ) - ∑ a, p.pmf a * vonNeumannEntropy (ρ a) := by
  rw [quantumMutualInfo, partialTraceRight_cqState, partialTraceLeft_cqState, vonNeumannEntropy_diagState,
    vonNeumannEntropy_cqState]
  ring

private theorem diagonalDist_kronecker (ρ : DensityOp m) (σ : DensityOp k) :
    (ρ.kronecker σ).diagonalDist = independentDist ρ.diagonalDist σ.diagonalDist := by
  ext ⟨i,j⟩
  change (ρ.mat i i * σ.mat j j).re = (ρ.mat i i).re * (σ.mat j j).re
  rw [Complex.mul_re, ← (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := i))).2]
  ring

private theorem support_product_diagonal (ρ : DensityOp m) (σ : DensityOp k)
    (p : Bounded.Dist m) (q : Bounded.Dist k) :
    HasDominatedSupport (ρ.kronecker σ) (diagState (independentDist p q)) ↔
      HasDominatedSupport ρ (diagState p) ∧ HasDominatedSupport σ (diagState q) := by
  simp only [hasDominatedSupport_diagState_iff, diagonalDist_kronecker, independentDist, Prod.forall]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := σ.diagonalDist.exists_pmf_pos
    obtain ⟨i,hi⟩ := ρ.diagonalDist.exists_pmf_pos
    exact ⟨fun a ha => (mul_eq_zero.mp (h a j (by simp [ha]))).resolve_right hj.ne',
      fun b hb => (mul_eq_zero.mp (h i b (by simp [hb]))).resolve_left hi.ne'⟩
  · rintro ⟨hp,hq⟩ i j hij
    exact mul_eq_zero.mpr ((mul_eq_zero.mp hij).imp (hp i) (hq j))

private theorem relativeEntropy_product_diagonal (ρ : DensityOp m) (σ : DensityOp k)
    (p : Bounded.Dist m) (q : Bounded.Dist k) :
    quantumRelEntropy (ρ.kronecker σ) (diagState (independentDist p q)) =
      quantumRelEntropy ρ (diagState p) + quantumRelEntropy σ (diagState q) := by
  classical
  by_cases hp : HasDominatedSupport ρ (diagState p)
  · by_cases hq : HasDominatedSupport σ (diagState q)
    · simp only [quantumRelEntropy, support_product_diagonal, hp, hq, and_self, ite_true,
        ← EReal.coe_add, EReal.coe_eq_coe_iff, quantumRelEntropyReal, vonNeumannEntropy_kronecker,
        trace_mul_cfc_diagState, diagonalDist_kronecker, Fintype.sum_prod_type]
      let x := ρ.diagonalDist.pmf
      let y := σ.diagonalDist.pmf
      have he i j : (x i * y j) * Real.logb 2 (p.pmf i * q.pmf j) =
          y j * (x i * Real.logb 2 (p.pmf i)) + x i * (y j * Real.logb 2 (q.pmf j)) := by
        by_cases ha : p.pmf i = 0
        · have hx : x i = 0 := (hasDominatedSupport_diagState_iff _ _).mp hp i ha
          simp [hx]
        by_cases hb : q.pmf j = 0
        · have hy : y j = 0 := (hasDominatedSupport_diagState_iff _ _).mp hq j hb
          simp [hy]
        rw [Real.logb_mul ha hb]; ring
      change -(_ + _) - (∑ i, ∑ j, x i * y j * Real.logb 2 (p.pmf i * q.pmf j)) = _
      have hx : ∑ i, x i = 1 := ρ.diagonalDist.sum_eq_one
      have hy : ∑ j, y j = 1 := σ.diagonalDist.sum_eq_one
      simp only [he, sum_add_distrib, ← sum_mul, hy, one_mul, ← mul_sum, hx]
      change -(_ + _) - (_ + _) = _
      ring
    · simp [quantumRelEntropy, support_product_diagonal, hp, hq]
  · by_cases hq : HasDominatedSupport σ (diagState q) <;>
      simp [quantumRelEntropy, support_product_diagonal, hp, hq]

theorem quantumRelEntropy_kronecker (ρ₁ σ₁ : DensityOp m) (ρ₂ σ₂ : DensityOp k) :
    quantumRelEntropy (ρ₁.kronecker ρ₂) (σ₁.kronecker σ₂) =
      quantumRelEntropy ρ₁ σ₁ + quantumRelEntropy ρ₂ σ₂ := by
  let U := (σ₁.isHermitian.eigenvectorUnitary : Matrix m m ℂ)ᴴ
  let V := (σ₂.isHermitian.eigenvectorUnitary : Matrix k k ℂ)ᴴ
  have hu : Uᴴ * U = 1 := by simp [U]
  have hv : Vᴴ * V = 1 := by simp [V]
  rw [← quantumRelEntropy_conjIsometry (ρ₁.kronecker ρ₂) _ (U ⊗ₖ V) (by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]),
    conjugate_kronecker _ _ _ _ hu hv, conjugate_kronecker _ _ _ _ hu hv,
    ← quantumRelEntropy_conjIsometry ρ₁ σ₁ U hu, ← quantumRelEntropy_conjIsometry ρ₂ σ₂ V hv,
    DensityOp.toEigenbasis_eq_diagState, DensityOp.toEigenbasis_eq_diagState, ← diagState_independentDist]
  exact relativeEntropy_product_diagonal _ _ _ _

end

end SOA.Quantum

#print axioms SOA.Quantum.trace_cfc_eq_sum_eigenvalues
#print axioms SOA.Quantum.vonNeumannEntropy_eq_sum_eigenvalues
#print axioms SOA.Quantum.vonNeumannEntropy_nonneg
#print axioms SOA.Quantum.vonNeumannEntropy_le_logb_card
#print axioms SOA.Quantum.vonNeumannEntropy_pureState
#print axioms SOA.Quantum.vonNeumannEntropy_conjIsometry
#print axioms SOA.Quantum.vonNeumannEntropy_conjUnitary
#print axioms SOA.Quantum.vonNeumannEntropy_reindex
#print axioms SOA.Quantum.vonNeumannEntropy_kronecker
#print axioms SOA.Quantum.vonNeumannEntropy_diagState
#print axioms SOA.Quantum.quantumRelEntropy_eq_top_iff
#print axioms SOA.Quantum.eigenbasisOverlap_doublyStochastic
#print axioms SOA.Quantum.quantumRelEntropy_nonneg
#print axioms SOA.Quantum.quantumRelEntropy_eq_zero_iff
#print axioms SOA.Quantum.quantumRelEntropy_conjIsometry
#print axioms SOA.Quantum.quantumRelEntropy_conjUnitary
#print axioms SOA.Quantum.quantumRelEntropy_reindex
#print axioms SOA.Quantum.quantumRelEntropy_kronecker
#print axioms SOA.Quantum.hasDominatedSupport_kronecker_marginals
#print axioms SOA.Quantum.quantumMutualInfo_eq_relEntropy
#print axioms SOA.Quantum.quantumMutualInfo_nonneg
#print axioms SOA.Quantum.quantumMutualInfo_eq_zero_iff
#print axioms SOA.Quantum.vonNeumannEntropy_subadditive
#print axioms SOA.Quantum.vonNeumannEntropy_cqState
#print axioms SOA.Quantum.donald_identity
#print axioms SOA.Quantum.vonNeumannEntropy_concave
#print axioms SOA.Quantum.holevoChi_eq_sum_relEntropy
#print axioms SOA.Quantum.donald_identity_real
#print axioms SOA.Quantum.partialTraceRight_cqState
#print axioms SOA.Quantum.partialTraceLeft_cqState
#print axioms SOA.Quantum.quantumMutualInfo_cqState
