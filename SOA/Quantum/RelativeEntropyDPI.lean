import SOA.Quantum.Entropy
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option autoImplicit false

/-! # Data processing for finite quantum states

Kiefer's matrix fractional inequality and a compact-interval integral give joint
convexity on faithful pairs. Depolarization extends it to the support boundary.
A finite Weyl average implements the partial trace, from which strong subadditivity,
instrument and measurement monotonicity, and Holevo's bound follow.
-/

namespace SOA.Quantum

open Matrix Finset MeasureTheory Set
open scoped MatrixOrder ComplexOrder Interval Kronecker

noncomputable section

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Completing the square in the matrix fractional function leaves a positive
quadratic form for every trial matrix. -/
theorem matrixFractional_tangent_le {Y : Matrix n n ℂ} (hY : Y.PosDef)
    (X W : Matrix n k ℂ) :
    Xᴴ * W + Wᴴ * X - Wᴴ * Y * W ≤ Xᴴ * Y⁻¹ * X := by
  have h := hY.inv.posSemidef.conjTranspose_mul_mul_same (X - Y * W)
  have hi := Y.isUnit_iff_isUnit_det.mp hY.isUnit
  rw [Matrix.le_iff]
  convert h using 1
  rw [conjTranspose_sub, conjTranspose_mul, hY.isHermitian.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hi,
    Matrix.nonsing_inv_mul_cancel_left _ _ hi]
  abel

omit [Fintype n] [DecidableEq n] in
private theorem posDef_weightedSum {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (Y : α → Matrix n n ℂ) (hY : ∀ i, (Y i).PosDef) : (∑ i, p.pmf i • Y i).PosDef := by
  classical
  obtain ⟨i, hi⟩ := p.exists_pmf_pos
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact ((hY i).smul hi).add_posSemidef (posSemidef_sum _ fun j _ => (hY j).posSemidef.smul (p.nonneg j))

/-- Finite joint convexity of the matrix fractional function in the positive-semidefinite order. -/
theorem matrixFractional_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (X : α → Matrix n k ℂ) (Y : α → Matrix n n ℂ) (hY : ∀ i, (Y i).PosDef) :
    let x := ∑ i, p.pmf i • X i
    let y := ∑ i, p.pmf i • Y i
    xᴴ * y⁻¹ * x ≤ ∑ i, p.pmf i • ((X i)ᴴ * (Y i)⁻¹ * X i) := by
  intro x y
  have hs := posDef_weightedSum p Y hY
  let W := y⁻¹ * x
  have hw : y * W = x := Matrix.mul_nonsing_inv_cancel_left _ _ (y.isUnit_iff_isUnit_det.mp hs.isUnit)
  calc
    _ = xᴴ * W + Wᴴ * x - Wᴴ * y * W := by rw [Matrix.mul_assoc Wᴴ y, hw, add_sub_cancel_right, Matrix.mul_assoc]
    _ = ∑ i, p.pmf i • ((X i)ᴴ * W + Wᴴ * X i - Wᴴ * Y i * W) := by
      simp only [x, y, conjTranspose_sum, conjTranspose_smul, star_trivial, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, sum_sub_distrib, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (matrixFractional_tangent_le (hY i) _ _) (p.nonneg i)

/-- Kiefer's joint convexity of the matrix fractional function, in the
positive-semidefinite order, for rectangular numerators. -/
theorem matrixFractional_jointConvex {Y₁ Y₂ : Matrix n n ℂ} (h₁ : Y₁.PosDef)
    (h₂ : Y₂.PosDef) (X₁ X₂ : Matrix n k ℂ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htu : t + u = 1) :
    let Y := t • Y₁ + u • Y₂
    let X := t • X₁ + u • X₂
    Xᴴ * Y⁻¹ * X ≤ t • (X₁ᴴ * Y₁⁻¹ * X₁) + u • (X₂ᴴ * Y₂⁻¹ * X₂) := by
  let p : Bounded.Dist Bool := ⟨fun b => if b then t else u, fun b => by cases b <;> assumption,
    by simpa [Fintype.sum_bool] using htu⟩
  simpa [p, Fintype.sum_bool] using matrixFractional_convexSum p
    (fun b => if b then X₁ else X₂) (fun b => if b then Y₁ else Y₂) (fun b => by cases b <;> assumption)

/-- The scalar relative-entropy remainder on a compact integration interval. -/
theorem integral_relativeEntropy_remainder {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ s in (0 : ℝ)..1, s * (u - v)^2 / ((1 - s) * u + s * v)) =
      u * Real.log (u / v) - (u - v) := by
  let d := fun s : ℝ => (1 - s) * u + s * v
  have hd (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : 0 < d s := by
    rw [Set.uIcc_of_le zero_le_one] at hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, d, hu]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hu.le) (mul_pos h hv)
  let F := fun s : ℝ => s * (v - u) - u * Real.log (d s)
  have hder (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (s * (u-v)^2 / d s) s := by
    have hd' : HasDerivAt d (v - u) s := by
      convert (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const u).add
        ((hasDerivAt_id s).mul_const v) using 1
      · rfl
      · ring
    have H := ((hasDerivAt_id s).mul_const (v-u)).sub ((hd'.log (hd s hs).ne').const_mul u)
    convert H using 1
    · rfl
    field_simp [(hd s hs).ne']
    dsimp [d]
    ring
  have hint : ContinuousOn (fun s => s * (u-v)^2 / d s) (uIcc (0:ℝ) 1) :=
    (by fun_prop : Continuous (fun s : ℝ => s * (u-v)^2)).continuousOn.div
      (by dsimp [d]; fun_prop) (fun s hs => (hd s hs).ne')
  change (∫ s in (0 : ℝ)..1, s * (u-v)^2 / d s) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint.intervalIntegrable]
  simp [F, d, Real.log_div hu.ne' hv.ne']
  ring
/-- The positive operator on Hilbert–Schmidt space sending Z to
(1-s)ρZ + sZσ, in column-major coordinates. -/
def relativeEntropyKernel (s : ℝ) (ρ σ : DensityOp n) : Matrix (n × n) (n × n) ℂ :=
  (1-s) • ((1 : Matrix n n ℂ) ⊗ₖ ρ.mat) + s • (σ.matᵀ ⊗ₖ (1 : Matrix n n ℂ))

theorem relativeEntropyKernel_mulVec (s : ℝ) (ρ σ : DensityOp n) (Z : Matrix n n ℂ) :
    relativeEntropyKernel s ρ σ *ᵥ Z.vec = ((1-s) • (ρ.mat * Z) + s • (Z * σ.mat)).vec := by
  simp only [relativeEntropyKernel, add_mulVec, smul_mulVec, kronecker_mulVec_vec,
    transpose_one, Matrix.mul_one, transpose_transpose, Matrix.one_mul, vec_add, vec_smul]

theorem relativeEntropyKernel_posDef {s : ℝ} (hs : s ∈ Set.Icc 0 1) (ρ σ : DensityOp n)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) : (relativeEntropyKernel s ρ σ).PosDef := by
  unfold relativeEntropyKernel
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, Matrix.PosDef.one.kronecker hρ]
  · exact Matrix.PosDef.posSemidef_add ((Matrix.PosDef.one.kronecker hρ).posSemidef.smul (sub_nonneg.mpr hs.2))
      ((hσ.transpose.kronecker Matrix.PosDef.one).smul h)

private theorem eigenbasis_left (ρ : DensityOp n) :
    let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
    Uᴴ * ρ.mat = (diagState ρ.spectralDist).mat * Uᴴ := by
  intro U
  have h : ρ.mat = U * (diagState ρ.spectralDist).mat * Uᴴ := ρ.isHermitian.spectral_theorem
  conv_lhs => rw [h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show Uᴴ * U = 1 from Unitary.coe_star_mul_self _, one_mul]

private theorem eigenbasis_right (ρ : DensityOp n) :
    let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
    ρ.mat * U = U * (diagState ρ.spectralDist).mat := by
  intro U
  have h : ρ.mat = U * (diagState ρ.spectralDist).mat * Uᴴ := ρ.isHermitian.spectral_theorem
  conv_lhs => rw [h]
  rw [Matrix.mul_assoc _ Uᴴ, show Uᴴ * U = 1 from Unitary.coe_star_mul_self _, Matrix.mul_one]

private theorem mixedBasis_trace (U V : unitary (Matrix n n ℂ)) (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace = ∑ j, ∑ i, star (((U : Matrix n n ℂ)ᴴ * A * (V : Matrix n n ℂ)) i j) *
      (((U : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ)) i j) := by
  have h : (((U : Matrix n n ℂ)ᴴ * A * (V : Matrix n n ℂ))ᴴ * ((U : Matrix n n ℂ)ᴴ * B * (V : Matrix n n ℂ))).trace =
      (Aᴴ * B).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix n n ℂ) (U : Matrix n n ℂ)ᴴ, unitary_mul_conjTranspose, one_mul]
    rw [Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc, unitary_mul_conjTranspose]
  rw [← h]
  rfl

/-- Hilbert–Schmidt quadratic form of the inverse kernel on the difference of the two states. -/
def relativeEntropyQuadratic (s : ℝ) (ρ σ : DensityOp n) : ℝ :=
  let z := (ρ.mat - σ.mat).vec
  (star z ⬝ᵥ (relativeEntropyKernel s ρ σ)⁻¹ *ᵥ z).re

private def affineEigenvalue (s x y : ℝ) : ℝ := (1-s)*x + s*y

private theorem affineEigenvalue_pos {s x y : ℝ} (hs : s ∈ Set.Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < affineEigenvalue s x y := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h, affineEigenvalue, hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_pos h hy)

/-- Spectral expansion of the Hilbert–Schmidt quadratic form in the two eigenbases. -/
theorem relativeEntropyQuadratic_spectral {s : ℝ} (hs : s ∈ Set.Icc 0 1) (ρ σ : DensityOp n)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    relativeEntropyQuadratic s ρ σ = ∑ j, ∑ i, eigenbasisOverlap ρ σ i j *
      (ρ.spectralDist.pmf i - σ.spectralDist.pmf j)^2 /
      ((1 - s) * ρ.spectralDist.pmf i + s * σ.spectralDist.pmf j) := by
  change _ = ∑ j, ∑ i, _ / affineEigenvalue s (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j)
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  let x := ρ.spectralDist.pmf
  let y := σ.spectralDist.pmf
  let A := ρ.mat - σ.mat
  let K := relativeEntropyKernel s ρ σ
  obtain ⟨B,hB⟩ := Matrix.vec_bijective.surjective (K⁻¹ *ᵥ A.vec)
  have hK := relativeEntropyKernel_posDef hs ρ σ hρ hσ
  have heq : (1-s) • (ρ.mat * B) + s • (B * σ.mat) = A := by
    apply Matrix.vec_inj.mp
    rw [← relativeEntropyKernel_mulVec, hB, mulVec_mulVec, Matrix.mul_nonsing_inv _ (K.isUnit_iff_isUnit_det.mp hK.isUnit),
      one_mulVec]
  have hl : Uᴴ * ρ.mat = (diagState ρ.spectralDist).mat * Uᴴ := eigenbasis_left ρ
  have hr : σ.mat * V = V * (diagState σ.spectralDist).mat := eigenbasis_right σ
  have hA (i j : n) : (Uᴴ * A * V) i j = ((x i - y j : ℝ) : ℂ) * (Uᴴ * V) i j := by
    rw [show Uᴴ * A * V = (diagState ρ.spectralDist).mat * (Uᴴ * V) -
        (Uᴴ * V) * (diagState σ.spectralDist).mat by
      dsimp only [A]
      rw [Matrix.mul_sub, Matrix.sub_mul, hl, Matrix.mul_assoc _ σ.mat V, hr,
        ← Matrix.mul_assoc Uᴴ V, Matrix.mul_assoc] ]
    simp only [Matrix.sub_apply, diagState, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub, sub_mul]
    change (x i : ℂ) * _ - _ * (y j : ℂ) = _
    ring
  have hB' (i j : n) : (affineEigenvalue s (x i) (y j) : ℂ) * (Uᴴ * B * V) i j = (Uᴴ * A * V) i j := by
    have hleft : Uᴴ * (ρ.mat * B) * V = (diagState ρ.spectralDist).mat * (Uᴴ * B * V) := by
      rw [← Matrix.mul_assoc Uᴴ ρ.mat, hl]
      simp only [Matrix.mul_assoc]
    have hright : Uᴴ * (B * σ.mat) * V = Uᴴ * B * V * (diagState σ.spectralDist).mat := by
      simp only [Matrix.mul_assoc]
      rw [hr]
    conv_rhs => rw [← heq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hleft, hright,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, diagState, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [affineEigenvalue, Complex.ofReal_add, Complex.ofReal_mul]
    change _ = ((1-s : ℝ) : ℂ) * ((x i : ℂ) * (Uᴴ * B * V) i j) +
      (s : ℂ) * ((Uᴴ * B * V) i j * (y j : ℂ))
    ring
  change (star A.vec ⬝ᵥ K⁻¹ *ᵥ A.vec).re = _
  rw [← hB, star_vec_dotProduct_vec, mixedBasis_trace ρ.isHermitian.eigenvectorUnitary
    σ.isHermitian.eigenvectorUnitary, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  let d := affineEigenvalue s (x i) (y j)
  have hd : 0 < d := affineEigenvalue_pos hs (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
  have hb : (Uᴴ * B * V) i j = (Uᴴ * A * V) i j / (d : ℂ) :=
    (eq_div_iff (Complex.ofReal_ne_zero.mpr hd.ne')).mpr ((mul_comm ..).trans (hB' i j))
  change (star ((Uᴴ * A * V) i j) * (Uᴴ * B * V) i j).re = Complex.normSq ((Uᴴ * V) i j) * (x i-y j)^2 / d
  rw [hb, ← mul_div_assoc, mul_comm (star _) _, RCLike.star_def, Complex.mul_conj, hA,
    Complex.normSq_mul, Complex.normSq_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

private theorem continuousOn_integrand {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ContinuousOn (fun s => w * (s * (x-y)^2 / affineEigenvalue s x y)) (Set.Icc 0 1) :=
  continuousOn_const.mul ((by fun_prop : Continuous fun s : ℝ => s * (x-y)^2).continuousOn.div
    (by change ContinuousOn (fun s : ℝ => (1-s)*x + s*y) _; fun_prop) (fun _ hs => (affineEigenvalue_pos hs hx hy).ne'))

private theorem scaled_relativeEntropyQuadratic {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    (ρ σ : DensityOp n) (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    s * relativeEntropyQuadratic s ρ σ = ∑ i, ∑ j, eigenbasisOverlap ρ σ i j *
      (s * (ρ.spectralDist.pmf i - σ.spectralDist.pmf j)^2 /
        affineEigenvalue s (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j)) := by
  rw [relativeEntropyQuadratic_spectral hs ρ σ hρ hσ, sum_comm]
  simp only [mul_sum, affineEigenvalue]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem quadratic_intervalIntegrable (ρ σ : DensityOp n) (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    IntervalIntegrable (fun s => s * relativeEntropyQuadratic s ρ σ) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply ContinuousOn.congr _ (fun s hs => scaled_relativeEntropyQuadratic hs ρ σ hρ hσ)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_integrand (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j)

/-- Compact-interval representation of Umegaki relative entropy on faithful states. -/
theorem quantumRelEntropyReal_integral (ρ σ : DensityOp n) (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    Real.log 2 * quantumRelEntropyReal ρ σ =
      ∫ s in (0:ℝ)..1, s * relativeEntropyQuadratic s ρ σ := by
  let x := ρ.spectralDist.pmf
  let y := σ.spectralDist.pmf
  let w := eigenbasisOverlap ρ σ
  let g (i j : n) (s : ℝ) := w i j * (s * (x i-y j)^2 / affineEigenvalue s (x i) (y j))
  have hg i j : IntervalIntegrable (g i j) volume 0 1 :=
    (continuousOn_integrand (hρ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_congr (g := fun s => ∑ i, ∑ j, g i j s) (fun s hs =>
    scaled_relativeEntropyQuadratic ((show s ∈ Set.Icc (0:ℝ) 1 by simpa using hs)) ρ σ hρ hσ),
    intervalIntegral.integral_finsetSum (fun i _ => (by rw [← Finset.sum_fn]; exact IntervalIntegrable.sum univ (fun j _ => hg i j))),
    relativeEntropy_eq_sum_remainder]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => hg i j)]
  refine sum_congr rfl fun j _ => ?_
  have hx : 0 < x i := hρ.eigenvalues_pos i
  have hy : 0 < y j := hσ.eigenvalues_pos j
  change Real.log 2 * (w i j * kleinRemainder (x i) (y j)) = ∫ s in (0:ℝ)..1, w i j * _
  rw [intervalIntegral.integral_const_mul]
  unfold affineEigenvalue
  rw [integral_relativeEntropy_remainder hx hy,
    Real.log_div hx.ne' hy.ne']
  unfold kleinRemainder Real.logb
  field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
private theorem posDef_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) (h : ∀ a, (ρ a).mat.PosDef) : (DensityOp.convexSum p ρ).mat.PosDef :=
  posDef_weightedSum p _ h

private def differenceColumn (ρ σ : DensityOp n) : Matrix (n × n) Unit ℂ :=
  replicateCol Unit (ρ.mat - σ.mat).vec

private theorem quadratic_eq_fractional (s : ℝ) (ρ σ : DensityOp n) :
    relativeEntropyQuadratic s ρ σ =
      (((differenceColumn ρ σ)ᴴ * (relativeEntropyKernel s ρ σ)⁻¹ * differenceColumn ρ σ) () ()).re := by
  unfold relativeEntropyQuadratic differenceColumn
  rw [Matrix.mul_assoc, conjTranspose_replicateCol, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]

private theorem kernel_convexSum {α : Type*} [Fintype α] (s : ℝ) (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) :
    relativeEntropyKernel s (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) =
      ∑ i, p.pmf i • relativeEntropyKernel s (ρ i) (σ i) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [relativeEntropyKernel, DensityOp.convexSum, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, Matrix.sum_apply, Complex.real_smul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_add]
  congr 1 <;> apply sum_congr rfl <;> intro l _ <;> ring

private theorem column_convexSum {α : Type*} [Fintype α] (p : Bounded.Dist α) (ρ σ : α → DensityOp n) :
    differenceColumn (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) =
      ∑ a, p.pmf a • differenceColumn (ρ a) (σ a) := by
  ext
  simp [differenceColumn, DensityOp.convexSum, Matrix.sum_apply, Finset.sum_sub_distrib, smul_sub]

/-- Finite joint convexity on positive-definite states. -/
theorem quantumRelEntropyReal_jointConvex_posDef {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) (hρ : ∀ a, (ρ a).mat.PosDef) (hσ : ∀ a, (σ a).mat.PosDef) :
    quantumRelEntropyReal (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) ≤
      ∑ a, p.pmf a * quantumRelEntropyReal (ρ a) (σ a) := by
  let r := DensityOp.convexSum p ρ
  let t := DensityOp.convexSum p σ
  have hr := posDef_convexSum p ρ hρ
  have ht := posDef_convexSum p σ hσ
  have hpoint (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      relativeEntropyQuadratic s r t ≤ ∑ a, p.pmf a * relativeEntropyQuadratic s (ρ a) (σ a) := by
    have h := matrixFractional_convexSum p (fun a => differenceColumn (ρ a) (σ a))
      (fun a => relativeEntropyKernel s (ρ a) (σ a))
      (fun a => relativeEntropyKernel_posDef hs _ _ (hρ a) (hσ a))
    have hdiag := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := ()))).1
    simp only [Matrix.sub_apply, Complex.sub_re, Matrix.sum_apply, Matrix.smul_apply,
      Complex.re_sum, Complex.smul_re, smul_eq_mul, sub_nonneg] at hdiag
    simpa only [quadratic_eq_fractional, r, t, column_convexSum, kernel_convexSum] using hdiag
  let f (a : α) (s : ℝ) := p.pmf a * (s * relativeEntropyQuadratic s (ρ a) (σ a))
  have hf (a : α) : IntervalIntegrable (f a) volume 0 1 :=
    (quadratic_intervalIntegrable _ _ (hρ a) (hσ a)).const_mul _
  have hsum : IntervalIntegrable (fun s => ∑ a, f a s) volume 0 1 := by
    convert IntervalIntegrable.sum univ (fun a _ => hf a) using 1
    funext s
    rw [Finset.sum_apply]
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
  calc
    Real.log 2 * quantumRelEntropyReal r t = _ := quantumRelEntropyReal_integral r t hr ht
    _ ≤ ∫ s in (0:ℝ)..1, ∑ a, f a s := by
      apply intervalIntegral.integral_mono_on zero_le_one (quadratic_intervalIntegrable _ _ hr ht) hsum
      intro s hs
      refine (mul_le_mul_of_nonneg_left (hpoint s hs) hs.1).trans_eq ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun a _ => mul_left_comm _ _ _
    _ = Real.log 2 * ∑ a, p.pmf a * quantumRelEntropyReal (ρ a) (σ a) := by
      rw [intervalIntegral.integral_finsetSum (fun a _ => hf a), Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show (∫ s in (0:ℝ)..1, f i s) = _ from intervalIntegral.integral_const_mul _ _,
        ← quantumRelEntropyReal_integral _ _ (hρ i) (hσ i), mul_left_comm]

/-- The normalized identity on a nonempty finite register. -/
def tracialState (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] : DensityOp n where
  mat := (Fintype.card n : ℝ)⁻¹ • 1
  posSemidef := Matrix.PosSemidef.one.smul (by positivity)
  trace_eq_one := by simp [Complex.real_smul, Fintype.card_ne_zero]

theorem tracialState_posDef [Nonempty n] : (tracialState n).mat.PosDef :=
  Matrix.PosDef.one.smul (show 0 < (Fintype.card n : ℝ)⁻¹ by positivity)

/-- Depolarization with weight ε in the normalized identity. -/
def depolarize [Nonempty n] (ρ : DensityOp n) (ε : Set.Icc (0:ℝ) 1) : DensityOp n :=
  DensityOp.mix (sub_nonneg.mpr ε.property.2) ε.property.1 (sub_add_cancel _ _) ρ (tracialState n)

theorem depolarize_posDef [Nonempty n] (ρ : DensityOp n) (ε : Set.Icc (0:ℝ) 1) (hε : 0 < ε.val) :
    (depolarize ρ ε).mat.PosDef := by
  rw [depolarize, DensityOp.mix_mat]
  exact Matrix.PosDef.posSemidef_add (ρ.posSemidef.smul (sub_nonneg.mpr ε.property.2))
    (tracialState_posDef.smul hε)

private theorem depolarize_conjUnitary [Nonempty n] (ρ : DensityOp n) (U : Matrix n n ℂ)
    (hu : Uᴴ * U = 1) (ε : Set.Icc (0:ℝ) 1) :
    (depolarize ρ ε).conjIsometry U hu = depolarize (ρ.conjIsometry U hu) ε := by
  apply DensityOp.ext
  simp [depolarize, DensityOp.conjIsometry, tracialState, Matrix.mul_add, Matrix.add_mul,
    mul_eq_one_comm.mp hu]

private def noiseWeight (n : Type*) [Fintype n] (e x : ℝ) : ℝ :=
  (1-e)*x + e*(Fintype.card n : ℝ)⁻¹

private def noisyDist {α : Type*} [Fintype α] [Nonempty α] (p : Bounded.Dist α)
    (ε : Set.Icc (0:ℝ) 1) : Bounded.Dist α where
  pmf i := noiseWeight α ε (p.pmf i)
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ε.property.2) (p.nonneg i))
    (mul_nonneg ε.property.1 (by positivity))
  sum_eq_one := by
    simp [noiseWeight, sum_add_distrib, ← mul_sum, p.sum_eq_one, Fintype.card_ne_zero,
      mul_left_comm (Fintype.card α : ℝ) (ε : ℝ)]

private theorem depolarize_diagState [Nonempty n] (p : Bounded.Dist n) (ε : Set.Icc (0:ℝ) 1) :
    depolarize (diagState p) ε = diagState (noisyDist p ε) := by
  apply DensityOp.ext
  ext i j
  by_cases h : i = j <;>
    simp [depolarize, noisyDist, noiseWeight, tracialState, diagState, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, h]

private theorem diagonalDist_depolarize [Nonempty n] (ρ : DensityOp n) (ε : Set.Icc (0:ℝ) 1) :
    (depolarize ρ ε).diagonalDist = noisyDist ρ.diagonalDist ε := by
  ext i
  simp [DensityOp.diagonalDist, depolarize, noisyDist, noiseWeight, tracialState,
    Matrix.add_apply, Matrix.smul_apply]

private theorem entropy_depolarize [Nonempty n] (ρ : DensityOp n) (ε : Set.Icc (0:ℝ) 1) :
    vonNeumannEntropy (depolarize ρ ε) = ∑ i, eta2 (noiseWeight n ε (ρ.spectralDist.pmf i)) := by
  rw [← vonNeumannEntropy_conjIsometry (depolarize ρ ε) (ρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ
    (by simp), depolarize_conjUnitary, DensityOp.toEigenbasis_eq_diagState, depolarize_diagState,
    vonNeumannEntropy_diagState, shannonEntropy_eq_sum_eta2]
  rfl

private def inReferenceEigenbasis (ρ σ : DensityOp n) : DensityOp n :=
  ρ.conjIsometry (σ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ (by simp)

private theorem relativeEntropy_depolarize [Nonempty n] (ρ σ : DensityOp n) (ε : Set.Icc (0:ℝ) 1) :
    quantumRelEntropyReal (depolarize ρ ε) (depolarize σ ε) =
      -(∑ i, eta2 (noiseWeight n ε (ρ.spectralDist.pmf i))) -
      ∑ i, noiseWeight n ε ((inReferenceEigenbasis ρ σ).diagonalDist.pmf i) *
        Real.logb 2 (noiseWeight n ε (σ.spectralDist.pmf i)) := by
  let U := (σ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ
  have hu : Uᴴ * U = 1 := by simp [U]
  rw [← quantumRelEntropyReal_conjIsometry _ _ U hu, quantumRelEntropyReal, vonNeumannEntropy_conjIsometry,
    entropy_depolarize, depolarize_conjUnitary, depolarize_conjUnitary, DensityOp.toEigenbasis_eq_diagState,
    depolarize_diagState, trace_mul_cfc_diagState, diagonalDist_depolarize]
  rfl

@[simp] private theorem depolarize_zero [Nonempty n] (ρ : DensityOp n) : depolarize ρ ⟨0,by simp⟩ = ρ := by
  apply DensityOp.ext
  simp [depolarize]

open Filter Topology

/-- Depolarizing both arguments has the finite Umegaki limit on every
support-dominated pair, including singular reference states. -/
theorem tendsto_quantumRelEntropyReal_depolarize [Nonempty n] (ρ σ : DensityOp n)
    (hs : HasDominatedSupport ρ σ) {ι : Type*} {l : Filter ι} (ε : ι → Set.Icc (0:ℝ) 1)
    (he : Tendsto (fun i => (ε i).val) l (𝓝 0)) :
    Tendsto (fun i => quantumRelEntropyReal (depolarize ρ (ε i)) (depolarize σ (ε i))) l
      (𝓝 (quantumRelEntropyReal ρ σ)) := by
  let r := (inReferenceEigenbasis ρ σ).diagonalDist.pmf
  let q := σ.spectralDist.pmf
  have hs' := (hasDominatedSupport_conjIsometry ρ σ (σ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ
    (by simp)).mpr hs
  rw [DensityOp.toEigenbasis_eq_diagState, hasDominatedSupport_diagState_iff] at hs'
  have hn (x : ℝ) : Tendsto (fun i => noiseWeight n (ε i) x) l (𝓝 x) := by
    simpa [noiseWeight] using (((tendsto_const_nhds (x := (1:ℝ))).sub he).mul_const x).add
      (he.mul_const (Fintype.card n : ℝ)⁻¹)
  have hterm j : Tendsto (fun i => noiseWeight n (ε i) (r j) * Real.logb 2 (noiseWeight n (ε i) (q j))) l
      (𝓝 (r j * Real.logb 2 (q j))) := by
    by_cases hz : q j = 0
    · have hr : r j = 0 := hs' j hz
      have hη : ∀ x, x * Real.logb 2 x = -eta2 x := fun x => by rw [eta2_eq]; ring
      simpa [hr, hz, hη] using ((continuous_eta2.tendsto 0).comp (hn 0)).neg
    · exact (hn _).mul ((Real.continuousAt_logb hz).tendsto.comp (hn _))
  have htarget := relativeEntropy_depolarize ρ σ ⟨0, by simp⟩
  simp only [depolarize_zero, noiseWeight, sub_zero, one_mul, zero_mul, add_zero] at htarget
  simp only [relativeEntropy_depolarize, htarget]
  exact (tendsto_finsetSum _ (fun i _ => (continuous_eta2.tendsto _).comp (hn (ρ.spectralDist.pmf i)))).neg.sub
    (tendsto_finsetSum _ fun j _ => hterm j)

private theorem depolarize_convexSum {α : Type*} [Fintype α] [Nonempty n] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) (ε : Set.Icc (0:ℝ) 1) :
    DensityOp.convexSum p (fun a => depolarize (ρ a) ε) = depolarize (DensityOp.convexSum p ρ) ε := by
  apply DensityOp.ext
  simp only [DensityOp.convexSum, depolarize, DensityOp.mix_mat, smul_add, sum_add_distrib,
    ← Finset.sum_smul, p.sum_eq_one, one_smul]
  rw [Finset.smul_sum]
  congr 1
  exact sum_congr rfl fun a _ => smul_comm _ _ _

private theorem support_convexSum_pairs {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) (hs : ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) (σ a)) :
    HasDominatedSupport (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) :=
  (hasDominatedSupport_convexSum_left_iff ..).mpr fun a ha =>
    le_trans (hasDominatedSupport_convexSum p σ ha) (hs a ha)

private theorem exists_state_index (ρ : DensityOp n) : Nonempty n :=
  ρ.spectralDist.exists_pmf_pos.elim fun i _ => ⟨i⟩

theorem quantumRelEntropyReal_jointConvex {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) (hs : ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) (σ a)) :
    quantumRelEntropyReal (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) ≤
      ∑ a, p.pmf a * quantumRelEntropyReal (ρ a) (σ a) := by
  let := exists_state_index (DensityOp.convexSum p ρ)
  let ε (i : ℕ) : Set.Icc (0:ℝ) 1 := ⟨1 / ((i:ℝ)+1), by
    constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  have hε : Tendsto (fun i => (ε i).val) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hterm a : Tendsto (fun i => p.pmf a * quantumRelEntropyReal (depolarize (ρ a) (ε i)) (depolarize (σ a) (ε i)))
      atTop (𝓝 (p.pmf a * quantumRelEntropyReal (ρ a) (σ a))) := by
    rcases (p.nonneg a).eq_or_lt with h | h
    · simp [← h]
    · exact (tendsto_quantumRelEntropyReal_depolarize _ _ (hs a h) ε hε).const_mul _
  apply le_of_tendsto_of_tendsto' (tendsto_quantumRelEntropyReal_depolarize _ _ (support_convexSum_pairs p ρ σ hs) ε hε)
    (tendsto_finsetSum _ (fun a _ => hterm a))
  intro i
  simpa only [depolarize_convexSum] using quantumRelEntropyReal_jointConvex_posDef p
    (fun a => depolarize (ρ a) (ε i)) (fun a => depolarize (σ a) (ε i))
    (fun a => depolarize_posDef _ _ (by dsimp [ε]; positivity))
    (fun a => depolarize_posDef _ _ (by dsimp [ε]; positivity))

/-- Joint convexity of extended-real relative entropy for arbitrary finite ensembles. -/
theorem quantumRelEntropy_jointConvex {α : Type*} [Fintype α] (p : Bounded.Dist α)
    (ρ σ : α → DensityOp n) :
    quantumRelEntropy (DensityOp.convexSum p ρ) (DensityOp.convexSum p σ) ≤
      ∑ a, (p.pmf a : EReal) * quantumRelEntropy (ρ a) (σ a) := by
  classical
  by_cases hs : ∀ a, 0 < p.pmf a → HasDominatedSupport (ρ a) (σ a)
  · rw [sum_quantumRelEntropy_of_supported p ρ σ hs, quantumRelEntropy,
      ite_eq_left (support_convexSum_pairs p ρ σ hs), EReal.coe_le_coe_iff]
    exact quantumRelEntropyReal_jointConvex p ρ σ hs
  · rw [sum_quantumRelEntropy_of_not_supported p ρ σ hs]
    exact le_top

/-- Uniform law on a finite nonempty label space. -/
def uniformLaw (α : Type*) [Fintype α] [Nonempty α] : Bounded.Dist α where
  pmf _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp [Fintype.card_ne_zero]

private def weightedPermutation (e : n ≃ n) (f : n → ℂ) : Matrix n n ℂ :=
  fun i j => if e i = j then f i else 0

private theorem weightedPermutation_conjugate (M : Matrix n n ℂ) (e : n ≃ n) (f : n → ℂ) (i j : n) :
    (weightedPermutation e f * M * (weightedPermutation e f)ᴴ) i j =
      f i * M (e i) (e j) * star (f j) := by
  have hl (r t : n) : (weightedPermutation e f * M) r t = f r * M (e r) t := by
    simp [Matrix.mul_apply, weightedPermutation, ite_mul]
  rw [Matrix.mul_apply]
  simp only [hl, conjTranspose_apply, weightedPermutation, apply_ite star, star_zero, mul_ite, mul_zero,
    sum_ite_eq, Finset.mem_univ, ite_true]

private def weylShift {d : ℕ} [NeZero d] (e : k ≃ ZMod d) (a : ZMod d) : k ≃ k :=
  (e.trans (Equiv.addRight a)).trans e.symm

/-- A generalized Pauli shift and clock in the computational basis labeled by e. -/
def weylOperator {d : ℕ} [NeZero d] (e : k ≃ ZMod d) (a b : ZMod d) : Matrix k k ℂ :=
  weightedPermutation (weylShift e a) (fun i => ZMod.stdAddChar (b * e i))

private theorem phase_mul_star {d : ℕ} [NeZero d] (b x y : ZMod d) :
    ZMod.stdAddChar (b*x) * star (ZMod.stdAddChar (b*y)) = ZMod.stdAddChar (b*(x-y)) := by
  rw [RCLike.star_def, AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos d),
    AddChar.inv_apply, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem weylOperator_unitary {d : ℕ} [NeZero d] (e : k ≃ ZMod d) (a b : ZMod d) :
    weylOperator e a b * (weylOperator e a b)ᴴ = 1 := by
  have h := weightedPermutation_conjugate (1 : Matrix k k ℂ) (weylShift e a) (fun i => ZMod.stdAddChar (b * e i))
  ext i j
  specialize h i j
  simp only [Matrix.mul_one, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
  by_cases hij : i = j
  · subst j
    simp only [ite_true, mul_one, phase_mul_star, sub_self, mul_zero, AddChar.map_zero_eq_one] at h
    simpa only [weylOperator, Matrix.one_apply_eq] using h
  · simpa [weylOperator, hij, Matrix.one_apply] using h

omit [Fintype n] [Fintype k] in
private theorem lift_weyl {d : ℕ} [NeZero d] (e : k ≃ ZMod d) (a b : ZMod d) :
    (1 : Matrix n n ℂ) ⊗ₖ weylOperator e a b =
      weightedPermutation ((Equiv.refl n).prodCongr (weylShift e a)) (fun t => ZMod.stdAddChar (b*e t.2)) := by
  ext ⟨i,r⟩ ⟨j,t⟩
  by_cases hij : i = j <;> by_cases h : weylShift e a r = t <;>
    simp [weylOperator, weightedPermutation, hij, h]

/-- Averaging over the d² Weyl operators traces out the right register and
replaces it with the normalized identity. -/
theorem weyl_twirl {d : ℕ} [NeZero d] [Nonempty k] (e : k ≃ ZMod d)
    (M : Matrix (n × k) (n × k) ℂ) :
    (∑ ab : ZMod d × ZMod d, (uniformLaw (ZMod d × ZMod d)).pmf ab •
      (((1 : Matrix n n ℂ) ⊗ₖ weylOperator e ab.1 ab.2) * M *
        ((1 : Matrix n n ℂ) ⊗ₖ weylOperator e ab.1 ab.2)ᴴ)) =
      partialTraceRight M ⊗ₖ (tracialState k).mat := by
  ext ⟨i,r⟩ ⟨j,t⟩
  have hcard : Fintype.card k = d := (Fintype.card_congr e).trans (ZMod.card d)
  have hsum (a : ZMod d) :
      (∑ b : ZMod d, (((1 : Matrix n n ℂ) ⊗ₖ weylOperator e a b) * M *
          ((1 : Matrix n n ℂ) ⊗ₖ weylOperator e a b)ᴴ) (i,r) (j,t)) =
      M (i,weylShift e a r) (j,weylShift e a t) * (if r = t then (d : ℂ) else 0) := by
    simp only [lift_weyl, weightedPermutation_conjugate, Equiv.prodCongr_apply]
    simp_rw [mul_comm (ZMod.stdAddChar _) (M _ _), mul_assoc, phase_mul_star, ← Finset.mul_sum]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    by_cases h : r = t <;> simp [h, sub_eq_zero, e.injective.eq_iff]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, uniformLaw, Fintype.card_prod, ZMod.card,
    Fintype.sum_prod_type, ← Finset.mul_sum, hsum, Matrix.kronecker_apply, tracialState, Matrix.one_apply,
    partialTraceRight, hcard]
  by_cases he : r = t
  · subst t
    simp only [ite_true, mul_one, ← Finset.sum_mul]
    have heq := ((Equiv.addLeft (e r)).trans e.symm).sum_comp (fun v => M (i,v) (j,v))
    change (∑ a : ZMod d, M (i,weylShift e a r) (j,weylShift e a r)) = _ at heq
    rw [heq]
    push_cast
    field_simp [NeZero.ne d]
  · simp [he]

theorem quantumRelEntropy_partialTraceRight_le (ρ σ : DensityOp (n × k)) :
    quantumRelEntropy ρ.partialTraceRight σ.partialTraceRight ≤ quantumRelEntropy ρ σ := by
  let hn := exists_state_index ρ
  let hk : Nonempty k := hn.map Prod.snd
  let d := Fintype.card k
  let hd : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e : k ≃ ZMod d := (Fintype.equivFin k).trans (ZMod.finEquiv d).toEquiv
  let U (z : ZMod d × ZMod d) := (1 : Matrix n n ℂ) ⊗ₖ weylOperator e z.1 z.2
  have hu z : U z * (U z)ᴴ = 1 := kronecker_one_left_unitary (weylOperator_unitary e z.1 z.2)
  let p := uniformLaw (ZMod d × ZMod d)
  have ht (τ : DensityOp (n × k)) :
      DensityOp.convexSum p (fun z => τ.conjUnitary (U z) (hu z)) = τ.partialTraceRight.kronecker (tracialState k) :=
    DensityOp.ext (weyl_twirl e τ.mat)
  have h := quantumRelEntropy_jointConvex p (fun z => ρ.conjUnitary (U z) (hu z))
    (fun z => σ.conjUnitary (U z) (hu z))
  rw [ht, ht, quantumRelEntropy_kronecker, quantumRelEntropy_self, add_zero] at h
  simp only [quantumRelEntropy_conjUnitary] at h
  by_cases hs : HasDominatedSupport ρ σ
  · simp only [quantumRelEntropy, hs, ite_true,
      ← EReal.coe_mul, ← EReal.coe_finsetSum, ← sum_mul, p.sum_eq_one, one_mul] at h
    simpa only [quantumRelEntropy, hs, ite_true] using h
  · simp [quantumRelEntropy, hs]

theorem quantumRelEntropy_partialTraceLeft_le (ρ σ : DensityOp (n × k)) :
    quantumRelEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ quantumRelEntropy ρ σ :=
  (quantumRelEntropy_partialTraceRight_le (ρ.reindex (Equiv.prodComm n k)) (σ.reindex _)).trans_eq
    (quantumRelEntropy_reindex ρ σ _)

theorem coe_quantumMutualInfo (ρ : DensityOp (n × k)) :
    (quantumMutualInfo ρ : EReal) = quantumRelEntropy ρ (ρ.partialTraceRight.kronecker ρ.partialTraceLeft) := by
  simp [quantumMutualInfo_eq_relEntropy, quantumRelEntropy, hasDominatedSupport_kronecker_marginals]

section Tripartite

variable {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

private theorem assoc_right_marginal (ρ : DensityOp ((a × b) × c)) :
    (ρ.reindex (Equiv.prodAssoc a b c)).partialTraceRight = ρ.partialTraceRight.partialTraceRight := by
  ext i j
  change (∑ v : b × c, ρ.mat ((i,v.1),v.2) ((j,v.1),v.2)) = _
  rw [Fintype.sum_prod_type]
  rfl

private theorem assoc_middle_marginal (ρ : DensityOp ((a × b) × c)) :
    (ρ.reindex (Equiv.prodAssoc a b c)).partialTraceLeft.partialTraceRight =
      ρ.partialTraceRight.partialTraceLeft := by
  ext i j
  exact sum_comm

private theorem assoc_product_marginal (r : DensityOp a) (t : DensityOp (b × c)) :
    ((r.kronecker t).reindex (Equiv.prodAssoc a b c).symm).partialTraceRight = r.kronecker t.partialTraceRight := by
  ext ⟨i,j⟩ ⟨u,v⟩
  change (∑ w, r.mat i u * t.mat (j,w) (v,w)) = r.mat i u * ∑ w, t.mat (j,w) (v,w)
  rw [mul_sum]

/-- Strong subadditivity of von Neumann entropy on three arbitrary finite registers. -/
theorem strong_subadditivity (ρ : DensityOp ((a × b) × c)) :
    vonNeumannEntropy ρ + vonNeumannEntropy ρ.partialTraceRight.partialTraceLeft ≤
      vonNeumannEntropy ρ.partialTraceRight + vonNeumannEntropy (ρ.reindex (Equiv.prodAssoc a b c)).partialTraceLeft := by
  let e := Equiv.prodAssoc a b c
  let τ := ρ.reindex e
  let σ := τ.partialTraceRight.kronecker τ.partialTraceLeft
  have h := quantumRelEntropy_partialTraceRight_le ρ (σ.reindex e.symm)
  have ht : τ.reindex e.symm = ρ := by ext i j; rfl
  have hr : quantumRelEntropy ρ (σ.reindex e.symm) = (quantumMutualInfo τ : EReal) := by
    rw [coe_quantumMutualInfo τ, ← ht, quantumRelEntropy_reindex]
  have hσ : (σ.reindex e.symm).partialTraceRight = ρ.partialTraceRight.partialTraceRight.kronecker
      ρ.partialTraceRight.partialTraceLeft := by
    rw [show (σ.reindex e.symm).partialTraceRight = _ from assoc_product_marginal _ _, assoc_right_marginal,
      assoc_middle_marginal]
  rw [hσ, hr, ← coe_quantumMutualInfo, EReal.coe_le_coe_iff] at h
  simp only [quantumMutualInfo, τ, e, assoc_right_marginal, vonNeumannEntropy_reindex] at h
  linarith

end Tripartite

namespace QuantumInstrument

variable {α : Type*} [Fintype α]

/-- Store the outcome and the Kraus index coherently in the environment. -/
def stinespringMatrix (I : QuantumInstrument n α) : Matrix (n × (α × Fin I.krausRank)) n ℂ :=
  fun x j => I.kraus x.2.1 x.2.2 x.1 j

theorem stinespringMatrix_isometry (I : QuantumInstrument n α) :
    I.stinespringMatrixᴴ * I.stinespringMatrix = 1 := by
  ext i j
  rw [← I.sum_kraus]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, conjTranspose_apply, stinespringMatrix]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

open Classical in
/-- The nonselective state after applying a trace-preserving instrument. -/
def applyState (I : QuantumInstrument n α) (ρ : DensityOp n) : DensityOp n :=
  (ρ.conjIsometry I.stinespringMatrix I.stinespringMatrix_isometry).partialTraceRight

/-- The reduced dilation is the sum of the original instrument's Kraus branches. -/
theorem applyState_mat (I : QuantumInstrument n α) (ρ : DensityOp n) :
    (I.applyState ρ).mat = ∑ a, I.toSelectiveInstrument.applyMat ρ.mat a := by
  classical
  ext i j
  change (∑ z : α × Fin I.krausRank, (I.stinespringMatrix * ρ.mat * I.stinespringMatrixᴴ) (i,z) (j,z)) = _
  rw [Fintype.sum_prod_type]
  simp only [SelectiveInstrument.applyMat, Matrix.sum_apply]
  rfl

/-- Data processing for the nonselective channel of any trace-preserving instrument. -/
theorem quantumRelEntropy_applyState_le (I : QuantumInstrument n α) (ρ σ : DensityOp n) :
    quantumRelEntropy (I.applyState ρ) (I.applyState σ) ≤ quantumRelEntropy ρ σ := by
  classical
  exact (quantumRelEntropy_partialTraceRight_le _ _).trans_eq
    (quantumRelEntropy_conjIsometry ρ σ I.stinespringMatrix I.stinespringMatrix_isometry)

end QuantumInstrument

private def copyBasis (n : Type*) [DecidableEq n] : Matrix (n × n) n ℂ :=
  fun x i => if x = (i,i) then 1 else 0

private theorem copyBasis_isometry : (copyBasis n)ᴴ * copyBasis n = 1 := by
  ext i j
  simp [copyBasis, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm]

private theorem trace_copyBasis (ρ : DensityOp n) :
    (ρ.conjIsometry (copyBasis n) copyBasis_isometry).partialTraceRight = diagState ρ.diagonalDist := by
  have hl i z j : (copyBasis n * ρ.mat) (i,z) j = if z = i then ρ.mat i j else 0 := by
    by_cases h : z = i <;> simp [copyBasis, Matrix.mul_apply, h, ite_and, ite_mul]
  ext i j
  change (∑ z, (copyBasis n * ρ.mat * (copyBasis n)ᴴ) (i,z) (j,z)) = _
  simp only [Matrix.mul_apply (M := copyBasis n * ρ.mat), hl, conjTranspose_apply, copyBasis, Prod.mk.injEq,
    apply_ite star, star_one, star_zero]
  by_cases h : i = j
  · subst j
    simp [diagState, DensityOp.diagonalDist, ite_and, mul_ite]
    exact Complex.eq_re_of_ofReal_le (r := 0) (by rw [Complex.ofReal_zero]; exact ρ.posSemidef.diag_nonneg)
  · simp [diagState, ite_and, mul_ite, h, Ne.symm h]

private theorem quantumRelEntropy_diagonalDist_le (ρ σ : DensityOp n) :
    quantumRelEntropy (diagState ρ.diagonalDist) (diagState σ.diagonalDist) ≤ quantumRelEntropy ρ σ := by
  rw [← trace_copyBasis, ← trace_copyBasis]
  exact (quantumRelEntropy_partialTraceRight_le _ _).trans_eq (quantumRelEntropy_conjIsometry _ _ _ _)

open Classical in
/-- Diagonal states realize classical relative entropy, including infinity on unsupported outcomes. -/
theorem quantumRelEntropy_diagState (p q : Bounded.Dist n) :
    quantumRelEntropy (diagState p) (diagState q) =
      if ∀ i, q.pmf i = 0 → p.pmf i = 0 then (Bounded.klDiv2 p q.pmf : EReal) else ⊤ := by
  rw [quantumRelEntropy]
  simp only [hasDominatedSupport_diagState_iff, diagonalDist_diagState]
  split_ifs with hs
  · apply congrArg ((↑) : ℝ → EReal)
    have hm := Bounded.crossEntropy_eq_shannon_add_kl p (Q := q.pmf) (fun i hi =>
      lt_of_le_of_ne (q.nonneg i) (fun hz => hi.ne' (hs i hz.symm)))
    simp only [Bounded.crossEntropy, mul_neg, sum_neg_distrib] at hm
    rw [quantumRelEntropyReal, vonNeumannEntropy_diagState, trace_mul_cfc_diagState, diagonalDist_diagState]
    linarith
  · rfl

private theorem bornDist_computationalBasis (ρ : DensityOp n) :
    bornDist ρ POVM.computationalBasis = ρ.diagonalDist := by
  ext i
  change (ρ.mat * diagonal (fun j => if j = i then 1 else 0)).trace.re = _
  simp [Matrix.trace, Matrix.mul_diagonal, mul_ite, DensityOp.diagonalDist]

/-- A measurement cannot increase extended-real relative entropy, including when
an outcome has zero probability in the reference state. -/
theorem quantumRelEntropy_bornDist_le {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityOp n) (E : POVM n α) :
    quantumRelEntropy (diagState (bornDist ρ E)) (diagState (bornDist σ E)) ≤ quantumRelEntropy ρ σ := by
  let τ (r : DensityOp n) := r.conjIsometry (naimarkIsometry E) (naimarkIsometry_conjTranspose_mul E)
  have hm (r : DensityOp n) : bornDist r E = (τ r).partialTraceRight.diagonalDist := by
    rw [← bornDist_computationalBasis]
    apply Bounded.Dist.ext
    intro a
    exact (naimark_bornProb_eq r E a).symm.trans (bornProb_liftLeft_eq_partialTraceRight (τ r) POVM.computationalBasis a)
  rw [hm, hm]
  exact (quantumRelEntropy_diagonalDist_le _ _).trans
    ((quantumRelEntropy_partialTraceRight_le _ _).trans_eq (quantumRelEntropy_conjIsometry _ _ _ _))

/-- A measurement preserves support domination and bounds the finite classical outcome divergence. -/
theorem klDiv2_bornDist_le_quantumRelEntropyReal {α : Type*} [Fintype α] (ρ σ : DensityOp n)
    (hs : HasDominatedSupport ρ σ) (E : POVM n α) :
    (∀ a, bornProb σ E a = 0 → bornProb ρ E a = 0) ∧
      Bounded.klDiv2 (bornDist ρ E) (bornDist σ E).pmf ≤ quantumRelEntropyReal ρ σ := by
  classical
  have h := quantumRelEntropy_bornDist_le ρ σ E
  rw [quantumRelEntropy_diagState, quantumRelEntropy, ite_eq_left hs] at h
  split_ifs at h with hout
  · exact ⟨hout, EReal.coe_le_coe_iff.mp h⟩
  · exact ((EReal.coe_lt_top _).not_ge h).elim

/-- Measuring the right register alone gives the probabilities of its reduced state. -/
theorem bornProb_liftRight_eq_partialTraceLeft {α : Type*} [Fintype α] (ρ : DensityOp (n × k))
    (E : POVM k α) (a : α) : bornProb ρ (E.liftRight n) a = bornProb ρ.partialTraceLeft E a := by
  let e := Equiv.prodComm k n
  rw [DensityOp.partialTraceLeft, ← bornProb_liftLeft_eq_partialTraceRight]
  let M := (1 : Matrix n n ℂ) ⊗ₖ E a
  have hm : M.submatrix e e = E a ⊗ₖ (1 : Matrix n n ℂ) := by
    ext i j
    exact mul_comm _ _
  change (ρ.mat * M).trace.re = (ρ.mat.submatrix e e * (E a ⊗ₖ 1)).trace.re
  rw [← hm, submatrix_mul_equiv]
  exact congrArg Complex.re (e.sum_comp (fun i => (ρ.mat * M) i i)).symm

/-- Classical mutual information after arbitrary independent local measurements
is bounded by the mutual information of the input bipartite state. -/
theorem mutualInfo2_bornDist_kronecker_le_quantumMutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (ρ : DensityOp (n × k)) (EA : POVM n α) (EB : POVM k β) :
    Bounded.mutualInfo2 (bornDist ρ (EA.kronecker EB)) ≤ quantumMutualInfo ρ := by
  let P := bornDist ρ (EA.kronecker EB)
  have hl a : Bounded.fstMarginal P a = bornProb ρ.partialTraceRight EA a := by
    rw [← bornProb_liftLeft_eq_partialTraceRight]
    simp only [P, Bounded.fstMarginal, bornDist, bornProb, POVM.kronecker, ← Complex.re_sum,
      ← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum, EB.sum_eq_one, POVM.liftLeft]
  have hr b : Bounded.sndMarginal P b = bornProb ρ.partialTraceLeft EB b := by
    rw [← bornProb_liftRight_eq_partialTraceLeft]
    simp only [P, Bounded.sndMarginal, bornDist, bornProb, POVM.kronecker, ← Complex.re_sum,
      ← Matrix.trace_sum, ← Finset.mul_sum, ← sum_kronecker, EA.sum_eq_one, POVM.liftRight]
  have hprod : P.prodMarginal = bornDist (ρ.partialTraceRight.kronecker ρ.partialTraceLeft) (EA.kronecker EB) := by
    apply Bounded.Dist.ext
    rintro ⟨a,b⟩
    exact (congrArg₂ (· * ·) (hl a) (hr b)).trans (bornProb_productState ..).symm
  change Bounded.klDiv2 P P.prodMarginal.pmf ≤ _
  rw [hprod, quantumMutualInfo_eq_relEntropy]
  exact (klDiv2_bornDist_le_quantumRelEntropyReal _ _ (hasDominatedSupport_kronecker_marginals ρ) _).2

/-- Joint law of the preparation label and the measurement outcome. -/
def ensembleOutcomeDist {α β : Type*} [Fintype α] [Fintype β] (p : Bounded.Dist α)
    (ρ : α → DensityOp n) (E : POVM n β) : Bounded.Dist (α × β) where
  pmf xy := p.pmf xy.1 * bornProb (ρ xy.1) E xy.2
  nonneg xy := mul_nonneg (p.nonneg _) (bornProb_nonneg ..)
  sum_eq_one := by simp [Fintype.sum_prod_type, ← mul_sum, sum_bornProb, p.sum_eq_one]

private theorem mutualInfo_ensembleOutcomeDist {α β : Type*} [Fintype α] [Fintype β]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) (E : POVM n β) :
    Bounded.mutualInfo2 (ensembleOutcomeDist p ρ E) =
      ∑ a, p.pmf a * Bounded.klDiv2 (bornDist (ρ a) E) (bornDist (DensityOp.convexSum p ρ) E).pmf := by
  let D := ensembleOutcomeDist p ρ E
  have hl a : Bounded.fstMarginal D a = p.pmf a := by
    simp [D, Bounded.fstMarginal, ensembleOutcomeDist, ← mul_sum, sum_bornProb]
  have hr b : Bounded.sndMarginal D b = bornProb (DensityOp.convexSum p ρ) E b :=
    (bornProb_convexSum p ρ E b).symm
  change Bounded.mutualInfo2 D = _
  simp only [Bounded.mutualInfo2, Bounded.klDiv2, Bounded.Dist.prodMarginal_pmf, hl, hr,
    Fintype.sum_prod_type, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change p.pmf a * bornProb (ρ a) E b * Real.logb 2 (_ / _) = _
  by_cases h : p.pmf a = 0
  · simp [D, ensembleOutcomeDist, h]
  · simp [D, ensembleOutcomeDist, bornDist, mul_div_mul_left _ _ h, mul_assoc]

/-- Holevo's bound in bits, for any finite ensemble and any finite POVM. -/
theorem holevo_bound {α β : Type*} [Fintype α] [Fintype β]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) (E : POVM n β) :
    Bounded.mutualInfo2 (ensembleOutcomeDist p ρ E) ≤
      vonNeumannEntropy (DensityOp.convexSum p ρ) - ∑ a, p.pmf a * vonNeumannEntropy (ρ a) := by
  classical
  rw [mutualInfo_ensembleOutcomeDist, holevoChi_eq_sum_relEntropy, sum_filter]
  apply sum_le_sum
  intro a _
  rcases (p.nonneg a).eq_or_lt with h | h
  · simp [← h]
  · rw [ite_eq_left h]
    apply mul_le_mul_of_nonneg_left _ h.le
    exact (klDiv2_bornDist_le_quantumRelEntropyReal _ _ (hasDominatedSupport_convexSum p ρ h) E).2

/-- Measuring the quantum register of a classical–quantum state obeys Holevo's bound. -/
theorem holevo_bound_cqState {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (p : Bounded.Dist α) (ρ : α → DensityOp n) (E : POVM n β) :
    Bounded.mutualInfo2 (ensembleOutcomeDist p ρ E) ≤ quantumMutualInfo (cqState p ρ) := by
  rw [quantumMutualInfo_cqState]
  exact holevo_bound p ρ E


end

end SOA.Quantum

#print axioms SOA.Quantum.matrixFractional_tangent_le
#print axioms SOA.Quantum.matrixFractional_jointConvex
#print axioms SOA.Quantum.integral_relativeEntropy_remainder
#print axioms SOA.Quantum.relativeEntropyKernel_mulVec
#print axioms SOA.Quantum.relativeEntropyQuadratic_spectral
#print axioms SOA.Quantum.quantumRelEntropyReal_integral
#print axioms SOA.Quantum.quantumRelEntropyReal_jointConvex_posDef
#print axioms SOA.Quantum.tendsto_quantumRelEntropyReal_depolarize
#print axioms SOA.Quantum.quantumRelEntropyReal_jointConvex
#print axioms SOA.Quantum.quantumRelEntropy_jointConvex
#print axioms SOA.Quantum.weylOperator_unitary
#print axioms SOA.Quantum.weyl_twirl
#print axioms SOA.Quantum.quantumRelEntropy_partialTraceRight_le
#print axioms SOA.Quantum.strong_subadditivity
#print axioms SOA.Quantum.QuantumInstrument.stinespringMatrix_isometry
#print axioms SOA.Quantum.QuantumInstrument.applyState_mat
#print axioms SOA.Quantum.QuantumInstrument.quantumRelEntropy_applyState_le
#print axioms SOA.Quantum.quantumRelEntropy_bornDist_le
#print axioms SOA.Quantum.quantumRelEntropy_diagState
#print axioms SOA.Quantum.klDiv2_bornDist_le_quantumRelEntropyReal
#print axioms SOA.Quantum.mutualInfo2_bornDist_kronecker_le_quantumMutualInfo
#print axioms SOA.Quantum.holevo_bound
#print axioms SOA.Quantum.matrixFractional_convexSum
#print axioms SOA.Quantum.quantumRelEntropy_partialTraceLeft_le
#print axioms SOA.Quantum.holevo_bound_cqState
