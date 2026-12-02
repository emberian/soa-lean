import SOA.Quantum.RelativeEntropyDPI
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

set_option autoImplicit false

/-!
# Trace distance, state discrimination, and root fidelity

The trace norm uses the positive square root of the Gram matrix. Binary effects
measure Hermitian differences through their trace pairing. The nonnegative
spectral projection attains the optimal discrimination probability. Measuring this
projection at equal priors gives Pinsker's inequality for Umegaki entropy in bits.

## Main definitions

* `traceNorm` sums the singular values. `traceDist` is half the trace norm of a difference.
* `helstromPOVM` tests the sign of the prior-weighted difference of two states.
* `fidelity` is the root fidelity.

## Main results

* `helstrom_attained` identifies the optimal test. `quantum_pinsker` bounds trace distance
  using the quantum relative entropy in bits.
* `uhlmann_purification` gives purifications whose overlap equals root fidelity.
* `powers_stormer` controls square-root perturbations. In `fuchs_van_de_graaf` it extends
  the lower bound from the faithful Fuchs–Caves measurement to singular states.

## References

* A. Uhlmann, *The “transition probability” in the state space of a ∗-algebra*,
  Reports Math. Phys. 9 (1976), 273–279. [DOI](https://doi.org/10.1016/0034-4877(76)90060-4).
* F. Hiai, M. Ohya and M. Tsukada, *Sufficiency, KMS condition and relative entropy
  in von Neumann algebras*, Pacific J. Math. 96 (1981), 99–109.
  [DOI](https://doi.org/10.2140/pjm.1981.96.99).
* C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976.
* R. T. Powers and E. Størmer, *Free states of the canonical anticommutation relations*,
  Comm. Math. Phys. 16 (1970), 1–33.
* C. A. Fuchs and C. M. Caves, *Mathematical techniques for quantum communication
  theory*, [arXiv:quant-ph/9604001](https://arxiv.org/abs/quant-ph/9604001).
* C. A. Fuchs and J. van de Graaf, *Cryptographic distinguishability measures
  for quantum-mechanical states*, IEEE Trans. Inform. Theory 45 (1999), 1216–1227.
-/

namespace SOA.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The Schatten one-norm of an arbitrary complex square matrix. -/
def traceNorm (A : Matrix n n ℂ) : ℝ := (CFC.sqrt (Aᴴ * A)).trace.re

/-- Trace distance between normalized states. -/
def traceDist (ρ σ : DensityOp n) : ℝ := traceNorm (ρ.mat - σ.mat) / 2

/-- Root fidelity in the Nielsen–Chuang convention (square root of Uhlmann's transition
probability). -/
def fidelity (ρ σ : DensityOp n) : ℝ := traceNorm (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)

theorem traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A :=
  (posSemidef_trace_re_nonneg_and_im_zero (CFC.sqrt_nonneg _).posSemidef).1

/-- The Schatten one-norm separates matrices from zero. -/
theorem traceNorm_eq_zero_iff (A : Matrix n n ℂ) : traceNorm A = 0 ↔ A = 0 := by
  let B := CFC.abs A
  have hB := (CFC.abs_nonneg A).posSemidef
  change B.trace.re = 0 ↔ A = 0
  constructor
  · intro h
    have hz : B.trace = 0 := Complex.ext h (posSemidef_trace_re_nonneg_and_im_zero hB).2
    have h0 := hB.trace_eq_zero_iff.mp hz
    have he := CFC.abs_mul_abs A
    rw [h0, zero_mul] at he
    exact Matrix.conjTranspose_mul_self_eq_zero.mp he.symm
  · rintro rfl
    simp [B]

/-- For a Hermitian observable the singular values are the absolute eigenvalues. -/
theorem traceNorm_eq_sum_abs_eigenvalues {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    traceNorm H = ∑ i, |hH.eigenvalues i| := by
  change (CFC.abs H).trace.re = _
  rw [CFC.abs_eq_cfc_norm H hH.isSelfAdjoint, trace_cfc_eq_sum_eigenvalues hH]
  simp [Complex.re_sum, Real.norm_eq_abs]

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 :=
  (traceNorm_eq_zero_iff _).2 rfl

/-- Complex homogeneity of the Schatten one-norm. -/
theorem traceNorm_smul (z : ℂ) (A : Matrix n n ℂ) : traceNorm (z • A) = ‖z‖ * traceNorm A := by
  change (CFC.abs (z • A)).trace.re = _
  rw [CFC.abs_smul, Matrix.trace_smul]
  change (‖z‖ • (CFC.abs A).trace).re = ‖z‖ * (CFC.abs A).trace.re
  simp [Complex.real_smul]

theorem traceNorm_neg (A : Matrix n n ℂ) : traceNorm (-A) = traceNorm A := by
  change (CFC.abs (-A)).trace.re = _
  rw [CFC.abs_neg]
  rfl

theorem traceNorm_real_smul (r : ℝ) (A : Matrix n n ℂ) :
    traceNorm (r • A) = |r| * traceNorm A := by
  change (CFC.abs (r • A)).trace.re = _
  rw [CFC.abs_smul, Matrix.trace_smul]
  change (‖r‖ • (CFC.abs A).trace).re = |r| * (CFC.abs A).trace.re
  simp [Real.norm_eq_abs, Complex.real_smul]

/-- Isometric embeddings preserve all singular values up to extra zeros. -/
theorem traceNorm_conjIsometry (A : Matrix n n ℂ) (V : Matrix m n ℂ) (hv : Vᴴ * V = 1) :
    traceNorm (V * A * Vᴴ) = traceNorm A := by
  let B := CFC.abs A
  have cancel (X Y : Matrix n n ℂ) :
      (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]
  have he : CFC.sqrt ((V * A * Vᴴ)ᴴ * (V * A * Vᴴ)) = V * B * Vᴴ := by
    apply CFC.sqrt_unique _ ((CFC.abs_nonneg A).posSemidef.mul_mul_conjTranspose_same V).nonneg
    rw [cancel, CFC.abs_mul_abs, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc V Aᴴ Vᴴ, cancel]
    rfl
  rw [traceNorm, he, Matrix.trace_mul_cycle, hv, one_mul]
  rfl

/-- Independent isometric embeddings of the input and output spaces preserve the trace norm. -/
theorem traceNorm_isometries (A : Matrix n n ℂ) (V W : Matrix m n ℂ)
    (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) :
    traceNorm (V * A * Wᴴ) = traceNorm A := by
  apply Eq.trans _ (traceNorm_conjIsometry A W hw)
  simp only [traceNorm, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ V, ← Matrix.mul_assoc Wᴴ W, hv, hw, Matrix.one_mul]

theorem traceNorm_unitary_mul (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    traceNorm ((U : Matrix n n ℂ) * A) = traceNorm A := by
  simpa using traceNorm_isometries A (U : Matrix n n ℂ) 1 U.2.1 (by simp)

theorem traceNorm_mul_unitary (A : Matrix n n ℂ) (U : unitary (Matrix n n ℂ)) :
    traceNorm (A * (U : Matrix n n ℂ)) = traceNorm A := by
  simpa using traceNorm_isometries A 1 (U : Matrix n n ℂ)ᴴ (by simp) (by simp)

theorem traceDist_nonneg (ρ σ : DensityOp n) : 0 ≤ traceDist ρ σ :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

/-- Trace distance is symmetric. -/
theorem traceDist_symm (ρ σ : DensityOp n) : traceDist ρ σ = traceDist σ ρ := by
  simp only [traceDist, ← traceNorm_neg (ρ.mat - σ.mat), neg_sub]

/-- Two states have zero trace distance exactly when they coincide. -/
theorem traceDist_eq_zero_iff (ρ σ : DensityOp n) : traceDist ρ σ = 0 ↔ ρ = σ := by
  simp [traceDist, traceNorm_eq_zero_iff, sub_eq_zero, DensityOp.ext_iff]

@[simp] theorem traceDist_self (ρ : DensityOp n) : traceDist ρ ρ = 0 :=
  (traceDist_eq_zero_iff ..).2 rfl

/-- An isometric change of the state space preserves trace distance. -/
theorem traceDist_conjIsometry (V : Matrix m n ℂ) (hv : Vᴴ * V = 1) (ρ σ : DensityOp n) :
    traceDist (ρ.conjIsometry V hv) (σ.conjIsometry V hv) = traceDist ρ σ := by
  change traceNorm (V * ρ.mat * Vᴴ - V * σ.mat * Vᴴ) / 2 = _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_conjIsometry _ _ hv]
  rfl

theorem fidelity_nonneg (ρ σ : DensityOp n) : 0 ≤ fidelity ρ σ := traceNorm_nonneg _

/-- Sandwich formula for the root fidelity. -/
theorem fidelity_eq_trace_sqrt (ρ σ : DensityOp n) :
    fidelity ρ σ = (CFC.sqrt (CFC.sqrt σ.mat * ρ.mat * CFC.sqrt σ.mat)).trace.re := by
  unfold fidelity traceNorm
  rw [conjTranspose_mul, ρ.posSemidef.conjTranspose_sqrt, σ.posSemidef.conjTranspose_sqrt,
    ← Matrix.mul_assoc, Matrix.mul_assoc (CFC.sqrt σ.mat), ρ.posSemidef.sqrt_mul_sqrt]

/-- Indicator of the closed nonnegative half-line. -/
def nonnegIndicator (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- The spectral test of a Hermitian observable, assigning its kernel to the positive outcome. -/
def spectralTest (H : Matrix n n ℂ) (hH : H.IsHermitian) : POVM n Bool where
  effect b := if b then cfc nonnegIndicator H else 1 - cfc nonnegIndicator H
  posSemidef b := by
    have hc := H.finite_real_spectrum.continuousOn (f := nonnegIndicator)
    cases b
    · change (1 - cfc nonnegIndicator H).PosSemidef
      rw [← cfc_const_one ℝ H hH.isSelfAdjoint, ← cfc_sub ..]
      exact (cfc_nonneg fun x _ => by unfold nonnegIndicator; split_ifs <;> norm_num).posSemidef
    · exact (cfc_nonneg (a := H) (f := nonnegIndicator) fun x _ => by
        unfold nonnegIndicator; split_ifs <;> norm_num).posSemidef
  sum_eq_one := by simp

private theorem spectralTest_idempotent (H : Matrix n n ℂ) :
    cfc nonnegIndicator H * cfc nonnegIndicator H = cfc nonnegIndicator H := by
  have hc := H.finite_real_spectrum.continuousOn (f := nonnegIndicator)
  rw [← cfc_mul _ _ _ hc hc]
  exact cfc_congr fun x _ => by unfold nonnegIndicator; split_ifs <;> norm_num

theorem spectralTest_isProjective (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (spectralTest H hH).IsProjective := by
  intro a b
  have he := spectralTest_idempotent H
  cases a <;> cases b <;> simp [spectralTest, sub_mul, mul_sub, he]

/-- Prior-weighted difference of the two state matrices. -/
def priorDiff (ρ σ : DensityOp n) (p : ℝ) : Matrix n n ℂ :=
  p • ρ.mat - (1 - p) • σ.mat

theorem priorDiff_hermitian (ρ σ : DensityOp n) (p : ℝ) :
    (priorDiff ρ σ p).IsHermitian :=
  (ρ.isHermitian.smul (IsSelfAdjoint.all p)).sub (σ.isHermitian.smul (IsSelfAdjoint.all _))

/-- Helstrom's binary projective measurement for the prior probability `p` of `ρ`. -/
def helstromPOVM (ρ σ : DensityOp n) (p : ℝ) : POVM n Bool :=
  spectralTest _ (priorDiff_hermitian ρ σ p)

theorem helstromPOVM_isProjective (ρ σ : DensityOp n) (p : ℝ) :
    (helstromPOVM ρ σ p).IsProjective := spectralTest_isProjective _ (priorDiff_hermitian ρ σ p)

/-- The signed bias of a binary test on an unnormalized Hermitian input. -/
def testBias (H : Matrix n n ℂ) (E : POVM n Bool) : ℝ :=
  (H * E true).trace.re - (H * E false).trace.re

theorem testBias_le_traceNorm {H : Matrix n n ℂ} (hH : H.IsHermitian) (E : POVM n Bool) :
    testBias H E ≤ traceNorm H := by
  let A := CFC.abs H
  have hm : (A - H).PosSemidef := by
    rw [show A = CFC.abs H from rfl, CFC.abs_sub_self H hH.isSelfAdjoint]
    exact (nsmul_nonneg (CFC.negPart_nonneg H) 2).posSemidef
  have hp : (A + H).PosSemidef := by
    rw [show A = CFC.abs H from rfl, CFC.abs_add_self H hH.isSelfAdjoint]
    exact (nsmul_nonneg (CFC.posPart_nonneg H) 2).posSemidef
  have h₁ := trace_mul_posSemidef_re_nonneg hm (E.posSemidef true)
  have h₂ := trace_mul_posSemidef_re_nonneg hp (E.posSemidef false)
  have hs : E true + E false = 1 := by simpa using E.sum_eq_one
  have he := congrArg (fun Z : Matrix n n ℂ => (A * Z).trace.re) hs
  simp only [mul_add, mul_one, trace_add, Complex.add_re] at he
  simp only [sub_mul, add_mul, trace_sub, trace_add, Complex.sub_re, Complex.add_re] at h₁ h₂
  change (H * E true).trace.re - (H * E false).trace.re ≤ A.trace.re
  linarith

theorem testBias_spectralTest {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    testBias H (spectralTest H hH) = traceNorm H := by
  let P := cfc nonnegIndicator H
  have hc := H.finite_real_spectrum.continuousOn (f := nonnegIndicator)
  have hP : H * P = cfc (fun x => x * nonnegIndicator x) H := by
    rw [cfc_mul (fun x : ℝ => x) nonnegIndicator H (by fun_prop) hc, cfc_id' ℝ H hH.isSelfAdjoint]
  change (H * P).trace.re - (H * (1 - P)).trace.re = _
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re, hP, trace_cfc_eq_sum_eigenvalues hH,
    hH.trace_eq_sum_eigenvalues, traceNorm_eq_sum_abs_eigenvalues hH]
  simp only [Complex.re_sum, Complex.ofReal_re, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ hH.eigenvalues i
  · simp [nonnegIndicator, h, abs_of_nonneg h]
  · simp [nonnegIndicator, h, abs_of_neg (lt_of_not_ge h)]

private theorem priorBias (ρ σ : DensityOp n) (p : ℝ) (E : POVM n Bool) :
    testBias (priorDiff ρ σ p) E =
      2 * (p * bornProb ρ E true + (1-p) * bornProb σ E false) - 1 := by
  have hρ := sum_bornProb ρ E
  have hσ := sum_bornProb σ E
  simp only [Fintype.sum_bool] at hρ hσ
  simp only [testBias, priorDiff, sub_mul, smul_mul_assoc, trace_sub, trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, bornProb] at *
  linear_combination -p * hρ + (p - 1) * hσ

/-- Helstrom's optimal success bound, for all real weights, including priors in `[0, 1]`. -/
theorem helstrom_upper_bound (ρ σ : DensityOp n) (p : ℝ)
    (E : POVM n Bool) : p * bornProb ρ E true + (1-p) * bornProb σ E false ≤
      (1 + traceNorm (p • ρ.mat - (1-p) • σ.mat)) / 2 := by
  have h := testBias_le_traceNorm (priorDiff_hermitian ρ σ p) E
  rw [priorBias] at h
  change _ ≤ (1 + traceNorm (priorDiff ρ σ p)) / 2
  linarith

/-- The spectral test attains the bound for every real weight. -/
theorem helstrom_attained (ρ σ : DensityOp n) (p : ℝ) :
    p * bornProb ρ (helstromPOVM ρ σ p) true + (1-p) * bornProb σ (helstromPOVM ρ σ p) false =
      (1 + traceNorm (p • ρ.mat - (1-p) • σ.mat)) / 2 := by
  have h := testBias_spectralTest (priorDiff_hermitian ρ σ p)
  change testBias _ (helstromPOVM ρ σ p) = _ at h
  rw [priorBias] at h
  change _ = (1 + traceNorm (priorDiff ρ σ p)) / 2
  linarith

private theorem halfPriorNorm (ρ σ : DensityOp n) :
    traceNorm ((1/2 : ℝ) • ρ.mat - (1-1/2 : ℝ) • σ.mat) = traceDist ρ σ := by
  rw [show (1-1/2 : ℝ) = 1/2 by norm_num, ← smul_sub, traceNorm_real_smul, traceDist]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem bornProb_sub_le_traceDist (ρ σ : DensityOp n) (E : POVM n Bool) :
    bornProb ρ E true - bornProb σ E true ≤ traceDist ρ σ := by
  have h := helstrom_upper_bound ρ σ (1/2) E
  rw [halfPriorNorm] at h
  have hs := sum_bornProb σ E
  rw [Fintype.sum_bool] at hs
  linarith

theorem abs_bornProb_sub_le_traceDist (ρ σ : DensityOp n) (E : POVM n Bool) :
    |bornProb ρ E true - bornProb σ E true| ≤ traceDist ρ σ := by
  have hr := bornProb_sub_le_traceDist σ ρ E
  rw [traceDist_symm σ ρ] at hr
  exact abs_le.mpr ⟨by linarith, bornProb_sub_le_traceDist ρ σ E⟩

/-- The equal-prior Helstrom measurement attains the trace distance. -/
theorem traceDist_attained (ρ σ : DensityOp n) :
    bornProb ρ (helstromPOVM ρ σ (1/2)) true - bornProb σ (helstromPOVM ρ σ (1/2)) true =
      traceDist ρ σ := by
  have h := helstrom_attained ρ σ (1/2)
  rw [halfPriorNorm] at h
  have hs := sum_bornProb σ (helstromPOVM ρ σ (1/2))
  rw [Fintype.sum_bool] at hs
  linarith

/-- Trace distance is the largest probability discrepancy in a binary measurement. -/
theorem traceDist_eq_iSup (ρ σ : DensityOp n) :
    traceDist ρ σ = ⨆ E : POVM n Bool, |bornProb ρ E true - bornProb σ E true| := by
  let E := helstromPOVM ρ σ (1/2)
  let _ : Nonempty (POVM n Bool) := ⟨E⟩
  apply le_antisymm
  · have h := le_ciSup (f := fun F : POVM n Bool => |bornProb ρ F true - bornProb σ F true|)
        ⟨traceDist ρ σ, Set.forall_mem_range.mpr (abs_bornProb_sub_le_traceDist ρ σ)⟩ E
    rwa [show bornProb ρ E true - bornProb σ E true = _ from traceDist_attained ρ σ,
      abs_of_nonneg (traceDist_nonneg ρ σ)] at h
  · exact ciSup_le (abs_bornProb_sub_le_traceDist ρ σ)

theorem traceDist_le_one (ρ σ : DensityOp n) : traceDist ρ σ ≤ 1 := by
  rw [← traceDist_attained]
  exact (sub_le_self _ (bornProb_nonneg ..)).trans (bornProb_le_one ..)

/-- Discarding a subsystem contracts trace distance. -/
theorem traceDist_partialTraceRight_le (ρ σ : DensityOp (n × m)) :
    traceDist ρ.partialTraceRight σ.partialTraceRight ≤ traceDist ρ σ := by
  rw [← traceDist_attained, ← bornProb_liftLeft_eq_partialTraceRight,
    ← bornProb_liftLeft_eq_partialTraceRight]
  exact bornProb_sub_le_traceDist ..

/-- The nonselective channel of an instrument contracts trace distance. -/
theorem traceDist_applyState_le {α : Type*} [Fintype α] (I : QuantumInstrument n α)
    (ρ σ : DensityOp n) :
    traceDist (I.applyState ρ) (I.applyState σ) ≤ traceDist ρ σ := by
  classical
  apply (traceDist_partialTraceRight_le _ _).trans_eq
  dsimp only [traceDist, DensityOp.conjIsometry]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_conjIsometry _ _ I.stinespringMatrix_isometry]

/-- Quantum Pinsker inequality for relative entropy measured in bits. -/
theorem quantum_pinsker_real (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) :
    traceNorm (ρ.mat - σ.mat) ^ 2 ≤ (2 * Real.log 2) * quantumRelEntropyReal ρ σ := by
  let E := helstromPOVM ρ σ (1/2)
  let P := bornDist ρ E
  let Q := bornDist σ E
  obtain ⟨hz, hD⟩ := klDiv2_bornDist_le_quantumRelEntropyReal ρ σ hs E
  have h := Bounded.pinsker_klDiv2 P Q.nonneg Q.sum_eq_one.le (fun i hi =>
    lt_of_le_of_ne (Q.nonneg i) (fun e => hi.ne' (hz i e.symm)))
  have hρ := P.sum_eq_one
  have hσ := Q.sum_eq_one
  rw [Fintype.sum_bool] at hρ hσ h
  have he : P.pmf true - Q.pmf true = traceDist ρ σ := traceDist_attained ρ σ
  rw [he, show P.pmf false - Q.pmf false = -traceDist ρ σ by linarith, abs_neg,
    abs_of_nonneg (traceDist_nonneg ρ σ)] at h
  have hd : Bounded.klDiv2 P Q.pmf ≤ quantumRelEntropyReal ρ σ := hD
  have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * Real.log 2)
  unfold traceDist at h
  linarith

/-- Pinsker's inequality in the half-trace-distance convention, with entropy in bits. -/
theorem traceDist_sq_le_quantumRelEntropyReal (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) :
    traceDist ρ σ ^ 2 ≤ (Real.log 2 / 2) * quantumRelEntropyReal ρ σ := by
  unfold traceDist
  linarith [quantum_pinsker_real ρ σ hs]

theorem quantum_pinsker (ρ σ : DensityOp n) :
    ((traceNorm (ρ.mat - σ.mat) ^ 2 : ℝ) : EReal) ≤
      ((2 * Real.log 2 : ℝ) : EReal) * quantumRelEntropy ρ σ := by
  classical
  by_cases hs : HasDominatedSupport ρ σ
  · simpa only [quantumRelEntropy, ite_eq_left hs, ← EReal.coe_mul, EReal.coe_le_coe_iff] using
      quantum_pinsker_real ρ σ hs
  · rw [quantumRelEntropy, ite_eq_right hs, EReal.mul_top_of_pos (by exact_mod_cast
        (by positivity : 0 < 2 * Real.log 2))]
    exact le_top

/-- The Hilbert–Schmidt norm, expressed as the Euclidean norm of all entries. -/
def frobeniusNorm (A : Matrix n n ℂ) : ℝ := ‖WithLp.toLp 2 A.vec‖

open scoped Matrix.Norms.Frobenius in
theorem frobeniusNorm_eq_norm (A : Matrix n n ℂ) : frobeniusNorm A = ‖A‖ := by
  rw [frobeniusNorm, PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Matrix.vec, Fintype.sum_prod_type, Real.rpow_two]
  rw [sum_comm]

omit [DecidableEq n] in
private theorem inner_vec (A B : Matrix n n ℂ) :
    inner ℂ (WithLp.toLp 2 A.vec) (WithLp.toLp 2 B.vec) = (Aᴴ * B).trace := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_vec_dotProduct_vec]

omit [DecidableEq n] in
theorem frobeniusNorm_sq (A : Matrix n n ℂ) :
    frobeniusNorm A ^ 2 = (Aᴴ * A).trace.re := by
  rw [frobeniusNorm, @norm_sq_eq_re_inner ℂ, inner_vec]
  rfl

omit [DecidableEq n] in
theorem re_trace_le_frobenius (A B : Matrix n n ℂ) :
    (Aᴴ * B).trace.re ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [← inner_vec]
  exact re_inner_le_norm (𝕜 := ℂ) _ _

omit [DecidableEq n] in
theorem frobeniusNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ frobeniusNorm A := norm_nonneg _

private theorem frobenius_unitary_left (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    frobeniusNorm ((U : Matrix n n ℂ) * A) = frobeniusNorm A := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sq, frobeniusNorm_sq, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Aᴴ, show (U : Matrix n n ℂ)ᴴ * U = 1 from U.2.1, mul_one]

omit [DecidableEq n] in
private theorem frobenius_adjoint (A : Matrix n n ℂ) :
    frobeniusNorm Aᴴ = frobeniusNorm A := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sq, frobeniusNorm_sq, conjTranspose_conjTranspose, trace_mul_comm]

private theorem polar_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (a b : E →ₗ[ℂ] E) (hg : star a * a = star b * b) :
    ∃ T : E →ₗᵢ[ℂ] E, a = T.toLinearMap * b := by
  have hn (x : E) : ‖a x‖ = ‖b x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [@norm_sq_eq_re_inner ℂ]
    rw [← a.adjoint_inner_right x (a x), ← b.adjoint_inner_right x (b x)]
    exact congrArg (fun f : E →ₗ[ℂ] E => (inner ℂ x (f x)).re) hg
  obtain ⟨g, hg'⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  have hbg (y : LinearMap.range b) : b (g y) = y := congrArg Subtype.val (LinearMap.congr_fun hg' y)
  let L : LinearMap.range b →ₗᵢ[ℂ] E :=
    { toLinearMap := a.comp g
      norm_map' y := (hn (g y)).trans (congrArg norm (hbg y)) }
  refine ⟨L.extend, LinearMap.ext fun x => ?_⟩
  change a x = L.extend (b.rangeRestrict x : LinearMap.range b)
  rw [LinearIsometry.extend_apply]
  change a x = a (g (b.rangeRestrict x))
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, hn, map_sub, hbg]
  simp

/-- Equal Gram matrices determine a unitary change of the output basis, also
when the common Gram matrix has a kernel. -/
private theorem exists_unitary_of_gram {A B : Matrix n n ℂ} (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : unitary (Matrix n n ℂ), A = (U : Matrix n n ℂ) * B := by
  let φ := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun n ℂ)
  have hg := congrArg (fun M : Matrix n n ℂ => φ.symm M) h
  change φ.symm (star A * A) = φ.symm (star B * B) at hg
  simp only [map_mul, map_star] at hg
  obtain ⟨T, he⟩ := polar_isometry _ _ hg
  have hT : star T.toLinearMap * T.toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    exact (T.toLinearMap.adjoint_inner_right y (T x)).trans (T.inner_map_map y x)
  have hU : star (φ T.toLinearMap) * φ T.toLinearMap = 1 := by
    rw [← map_star φ, ← map_mul, hT, map_one]
  refine ⟨⟨_, hU, mul_eq_one_comm.mp hU⟩, ?_⟩
  change A = φ T.toLinearMap * B
  have hm := congrArg (fun f => φ f) he
  simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using hm

/-- Every square matrix admits a unitary polar factor, including at singular amplitudes. -/
theorem exists_unitary_polar (A : Matrix n n ℂ) :
    ∃ U : unitary (Matrix n n ℂ), A = (U : Matrix n n ℂ) * CFC.abs A := by
  apply exists_unitary_of_gram
  rw [(CFC.abs_nonneg A).posSemidef.isHermitian.eq, CFC.abs_mul_abs]
  rfl

private theorem re_trace_unitary_pos_le (U : unitary (Matrix n n ℂ)) {B : Matrix n n ℂ}
    (hB : B.PosSemidef) : ((U : Matrix n n ℂ) * B).trace.re ≤ B.trace.re := by
  let S := CFC.sqrt B
  have he : (Sᴴ * ((U : Matrix n n ℂ) * S)).trace = ((U : Matrix n n ℂ) * B).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, hB.conjTranspose_sqrt, hB.sqrt_mul_sqrt]
  rw [← he]
  apply (re_trace_le_frobenius S _).trans_eq
  rw [frobenius_unitary_left, ← sq, frobeniusNorm_sq, hB.conjTranspose_sqrt, hB.sqrt_mul_sqrt]

theorem re_trace_unitary_mul_le (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A).trace.re ≤ traceNorm A := by
  obtain ⟨V, hV⟩ := exists_unitary_polar A
  nth_rw 1 [hV]
  rw [← Matrix.mul_assoc]
  exact re_trace_unitary_pos_le (U * V) (CFC.abs_nonneg A).posSemidef

/-- A unitary left factor attains the trace norm through the real trace pairing. -/
theorem traceNorm_attained (A : Matrix n n ℂ) :
    ∃ U : unitary (Matrix n n ℂ), ((U : Matrix n n ℂ) * A).trace.re = traceNorm A := by
  obtain ⟨V, hV⟩ := exists_unitary_polar A
  refine ⟨star V, ?_⟩
  nth_rw 1 [hV]
  rw [← Matrix.mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]
  rfl

/-- Triangle inequality for the Schatten one-norm. -/
theorem traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A+B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU⟩ := traceNorm_attained (A+B)
  rw [← hU, mul_add, trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le U A) (re_trace_unitary_mul_le U B)

/-- Triangle inequality for trace distance. -/
theorem traceDist_triangle (ρ σ τ : DensityOp n) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  have h := traceNorm_add_le (ρ.mat - σ.mat) (σ.mat - τ.mat)
  rw [sub_add_sub_cancel] at h
  unfold traceDist
  linarith

/-- Taking the adjoint preserves the trace norm. -/
theorem traceNorm_conjTranspose (A : Matrix n n ℂ) : traceNorm Aᴴ = traceNorm A := by
  have aux (X : Matrix n n ℂ) : traceNorm Xᴴ ≤ traceNorm X := by
    obtain ⟨U, hU⟩ := traceNorm_attained Xᴴ
    have h := re_trace_unitary_mul_le (star U) X
    rw [← hU, ← Complex.conj_re (((U : Matrix n n ℂ) * Xᴴ).trace), ← RCLike.star_def,
      ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
    exact h
  exact le_antisymm (aux A) (by simpa using aux Aᴴ)

/-- Exchanging the two states preserves root fidelity. -/
theorem fidelity_symm (ρ σ : DensityOp n) : fidelity ρ σ = fidelity σ ρ := by
  unfold fidelity
  rw [← traceNorm_conjTranspose, conjTranspose_mul, ρ.posSemidef.conjTranspose_sqrt,
    σ.posSemidef.conjTranspose_sqrt]

theorem traceNorm_mul_le_frobenius (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  obtain ⟨U, hu⟩ := traceNorm_attained (A * B)
  rw [← hu, ← Matrix.mul_assoc]
  have h := re_trace_le_frobenius (((U : Matrix n n ℂ) * A)ᴴ) B
  rwa [conjTranspose_conjTranspose, frobenius_adjoint, frobenius_unitary_left] at h

/-- The trace norm is bounded by the Frobenius norm times the square root of the dimension. -/
theorem traceNorm_le_sqrt_card_mul_frobenius (A : Matrix n n ℂ) :
    traceNorm A ≤ Real.sqrt (Fintype.card n) * frobeniusNorm A := by
  have h := traceNorm_mul_le_frobenius (1 : Matrix n n ℂ) A
  have hf : frobeniusNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n) := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg (1 : Matrix n n ℂ)), frobeniusNorm_sq]
    simp
  simpa only [one_mul, hf] using h

private theorem frobenius_sqrt_density (ρ : DensityOp n) : frobeniusNorm (CFC.sqrt ρ.mat) = 1 := by
  have h := frobeniusNorm_sq (CFC.sqrt ρ.mat)
  rw [ρ.posSemidef.conjTranspose_sqrt, ρ.posSemidef.sqrt_mul_sqrt, ρ.trace_re] at h
  nlinarith [frobeniusNorm_nonneg (CFC.sqrt ρ.mat)]

/-- Root fidelity between normalized states is at most one. -/
theorem fidelity_le_one (ρ σ : DensityOp n) : fidelity ρ σ ≤ 1 := by
  simpa only [fidelity, frobenius_sqrt_density, one_mul] using
    traceNorm_mul_le_frobenius (CFC.sqrt ρ.mat) (CFC.sqrt σ.mat)

private theorem spectralTest_parts {D : Matrix n n ℂ} (hd : D.IsHermitian) :
    (D * spectralTest D hd true).PosSemidef ∧ (-(D * spectralTest D hd false)).PosSemidef := by
  let f := nonnegIndicator
  have hc := D.finite_real_spectrum.continuousOn (f := f)
  have h₁ : D * spectralTest D hd true = cfc (fun x => x * f x) D := by
    rw [cfc_mul (fun x : ℝ => x) f D (by fun_prop) hc, cfc_id' ℝ D hd.isSelfAdjoint]
    rfl
  have h₂ : D * spectralTest D hd false = cfc (fun x => x - x * f x) D := by
    change D * (1 - cfc f D) = _
    rw [mul_sub, mul_one, ← show D * spectralTest D hd true = D * cfc f D from rfl, h₁,
      cfc_sub .., cfc_id' ℝ D hd.isSelfAdjoint]
  rw [h₁, h₂]
  constructor
  · exact (cfc_nonneg fun x _ => by by_cases h : 0 ≤ x <;> simp [f, nonnegIndicator, h]).posSemidef
  · apply LE.le.posSemidef
    rw [neg_nonneg]
    exact cfc_nonpos _ _ fun x _ => by
      by_cases h : 0 ≤ x <;> simp [f, nonnegIndicator, h, le_of_not_ge]

omit [DecidableEq n] in
private theorem trace_anticomm (D X P : Matrix n n ℂ) (hc : P * D = D * P) :
    ((D*X + X*D)*P).trace.re = 2 * (X*(D*P)).trace.re := by
  rw [add_mul, trace_add, Complex.add_re, Matrix.trace_mul_cycle, hc, trace_mul_comm (D*P),
    Matrix.mul_assoc]
  ring

/-- Powers–Størmer's square-root inequality in Hilbert–Schmidt norm. -/
theorem powers_stormer {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    frobeniusNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 ≤ traceNorm (A-B) := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  let D := X-Y
  have hx : X.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hy : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hd : D.IsHermitian := hx.isHermitian.sub hy.isHermitian
  let E := spectralTest D hd
  obtain ⟨hp, hq⟩ := spectralTest_parts hd
  change (D * E true).PosSemidef at hp
  change (-(D * E false)).PosSemidef at hq
  have cp : E true * D = D * E true := by
    simpa only [conjTranspose_mul, (E.isHermitian true).eq, hd.eq] using hp.isHermitian.eq
  have cq : E false * D = D * E false := by
    have hh : (D * E false).IsHermitian := by simpa using hq.isHermitian.neg
    simpa only [conjTranspose_mul, (E.isHermitian false).eq, hd.eq] using hh.eq
  have h₁ := trace_mul_posSemidef_re_nonneg hy hp
  have h₂ := trace_mul_posSemidef_re_nonneg hx hq
  change 0 ≤ (Y * (D * E true)).trace.re at h₁
  change 0 ≤ (X * -(D * E false)).trace.re at h₂
  rw [mul_neg, trace_neg, Complex.neg_re] at h₂
  have hsub : A-B - D*D = D*Y + Y*D := by
    dsimp [D]
    rw [← ha.sqrt_mul_sqrt, ← hb.sqrt_mul_sqrt]
    change X*X - Y*Y - (X-Y)*(X-Y) = _
    noncomm_ring
  have hadd : A-B + D*D = D*X + X*D := by
    rw [← ha.sqrt_mul_sqrt, ← hb.sqrt_mul_sqrt]
    change X*X - Y*Y + (X-Y)*(X-Y) = (X-Y)*X + X*(X-Y)
    noncomm_ring
  have hP := trace_anticomm D Y (E true) cp
  have hQ := trace_anticomm D X (E false) cq
  rw [← hsub, sub_mul, trace_sub, Complex.sub_re] at hP
  rw [← hadd, add_mul, trace_add, Complex.add_re] at hQ
  have he : E true + E false = 1 := by simpa using E.sum_eq_one
  have hs := congrArg (fun Z : Matrix n n ℂ => (D*D*Z).trace.re) he
  simp only [mul_add, trace_add, Complex.add_re, mul_one] at hs
  change frobeniusNorm D ^ 2 ≤ _
  rw [frobeniusNorm_sq, hd.eq]
  apply le_trans _ (testBias_le_traceNorm (ha.isHermitian.sub hb.isHermitian) E)
  unfold testBias
  linarith

/-- Dimension-dependent continuity estimate for the positive square root in trace norm. -/
theorem traceNorm_sub_sqrt_le {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    traceNorm (CFC.sqrt A - CFC.sqrt B) ≤
      Real.sqrt (Fintype.card n) * Real.sqrt (traceNorm (A-B)) :=
  (traceNorm_le_sqrt_card_mul_frobenius _).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (powers_stormer ha hb)) (Real.sqrt_nonneg _))

private theorem norm_sub_norm_le (A B : Matrix n n ℂ) :
    traceNorm A - traceNorm B ≤ traceNorm (A-B) := by
  have h := traceNorm_add_le (A-B) B
  rw [sub_add_cancel] at h
  linarith

/-- A dimension-independent modulus for perturbing both arguments of root fidelity. -/
theorem abs_fidelity_sub_le (ρ σ τ υ : DensityOp n) :
    |fidelity ρ σ - fidelity τ υ| ≤
      Real.sqrt (traceNorm (ρ.mat-τ.mat)) + Real.sqrt (traceNorm (σ.mat-υ.mat)) := by
  have aux (a b c d : DensityOp n) : fidelity a b - fidelity c d ≤
      Real.sqrt (traceNorm (a.mat-c.mat)) + Real.sqrt (traceNorm (b.mat-d.mat)) := by
    apply (norm_sub_norm_le _ _).trans
    rw [show CFC.sqrt a.mat * CFC.sqrt b.mat - CFC.sqrt c.mat * CFC.sqrt d.mat =
        (CFC.sqrt a.mat - CFC.sqrt c.mat) * CFC.sqrt b.mat +
        CFC.sqrt c.mat * (CFC.sqrt b.mat - CFC.sqrt d.mat) by noncomm_ring]
    refine (traceNorm_add_le ..).trans (add_le_add ((traceNorm_mul_le_frobenius ..).trans ?_)
      ((traceNorm_mul_le_frobenius ..).trans ?_))
    · rw [frobenius_sqrt_density, mul_one]
      exact Real.le_sqrt_of_sq_le (powers_stormer a.posSemidef c.posSemidef)
    · rw [frobenius_sqrt_density, one_mul]
      exact Real.le_sqrt_of_sq_le (powers_stormer b.posSemidef d.posSemidef)
  have h := aux τ υ ρ σ
  rw [← neg_sub ρ.mat τ.mat, ← neg_sub σ.mat υ.mat, traceNorm_neg, traceNorm_neg] at h
  exact abs_le.mpr ⟨by linarith, aux ρ σ τ υ⟩

private def ketBra (x y : n → ℂ) : Matrix n n ℂ := vecMulVec x (star y)

omit [DecidableEq n] in
private theorem ketBra_mul (x y z t : n → ℂ) :
    ketBra x y * ketBra z t = (star y ⬝ᵥ z) • ketBra x t := by
  rw [ketBra, ketBra, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

omit [DecidableEq n] in
private theorem ketBra_trace (x y : n → ℂ) : (ketBra x y).trace = star y ⬝ᵥ x := by
  rw [ketBra, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq n] in
private theorem star_dot_self (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) := by
  simp [dotProduct, RCLike.star_def, mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj]

omit [DecidableEq n] in
private theorem pureState_diff_cube (P Q : Matrix n n ℂ) (s : ℝ)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hpq : P * Q * P = s • P) (hqp : Q * P * Q = s • Q) :
    (P - Q) * (P - Q) * (P - Q) = (1 - s) • (P - Q) := by
  have hPPQ : P*Q*Q = P*Q := by rw [Matrix.mul_assoc, hQ]
  have hQQP : Q*P*P = Q*P := by rw [Matrix.mul_assoc, hP]
  simp only [sub_mul, mul_sub, hP, hQ, hPPQ, hQQP, hpq, hqp, sub_smul, smul_sub, one_smul]
  abel

/-- The pure-state trace distance is determined by the squared overlap of the unit vectors. -/
theorem traceDist_pureState (u v : n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    traceDist (DensityOp.pureState u hu) (DensityOp.pureState v hv) =
      Real.sqrt (1 - Complex.normSq (star u ⬝ᵥ v)) := by
  let P := ketBra u u
  let Q := ketBra v v
  let D := P-Q
  let z := star u ⬝ᵥ v
  let s := Complex.normSq z
  have hP : P * P = P := by simp [P, ketBra_mul, star_dot_self, hu]
  have hQ : Q * Q = Q := by simp [Q, ketBra_mul, star_dot_self, hv]
  have hPQP : P * Q * P = s • P := by
    simp only [P, Q, ketBra_mul, smul_mul_assoc, smul_smul]
    rw [Matrix.star_dotProduct v u, RCLike.star_def, Complex.mul_conj, Complex.coe_smul]
  have hQPQ : Q * P * Q = s • Q := by
    simp only [P, Q, ketBra_mul, smul_mul_assoc, smul_smul]
    rw [Matrix.star_dotProduct v u, RCLike.star_def, mul_comm ((starRingEnd ℂ) _) _,
      Complex.mul_conj, Complex.coe_smul]
  have hpq : (P * Q).trace.re = s := by
    rw [show P*Q = z • ketBra u v from ketBra_mul .., trace_smul, ketBra_trace,
      Matrix.star_dotProduct v u, RCLike.star_def, smul_eq_mul, Complex.mul_conj, Complex.ofReal_re]
  have htr : (D*D).trace.re = 2*(1-s) := by
    have hp : P.trace.re = 1 := (DensityOp.pureState u hu).trace_re
    have hq : Q.trace.re = 1 := (DensityOp.pureState v hv).trace_re
    simp only [D, sub_mul, mul_sub, hP, hQ, trace_sub, Complex.sub_re,
      trace_mul_comm Q P, hpq, hp, hq]
    ring
  have hD : D.IsHermitian :=
    (DensityOp.pureState u hu).isHermitian.sub (DensityOp.pureState v hv).isHermitian
  have hpos : (D*D).PosSemidef := by
    simpa only [hD.eq] using posSemidef_conjTranspose_mul_self D
  have hcubic := pureState_diff_cube P Q s hP hQ hPQP hQPQ
  change D*D*D = (1-s) • D at hcubic
  let r := Real.sqrt (1-s)
  have hr : r^2 = 1-s :=
    Real.sq_sqrt (by linarith [(posSemidef_trace_re_nonneg_and_im_zero hpos).1])
  change traceNorm D / 2 = r
  by_cases hz : r = 0
  · have he : (D*D).trace = 0 :=
      Complex.ext (by rw [htr, Complex.zero_re]; nlinarith [hr])
        (posSemidef_trace_re_nonneg_and_im_zero hpos).2
    have hd := hpos.trace_eq_zero_iff.mp he
    rw [traceNorm, hD.eq, hd, CFC.sqrt_zero, trace_zero, Complex.zero_re, zero_div, hz]
  · have he : CFC.sqrt (Dᴴ * D) = r⁻¹ • (D*D) := by
      apply CFC.sqrt_unique _ (hpos.smul (inv_nonneg.mpr (Real.sqrt_nonneg _))).nonneg
      rw [hD.eq, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_assoc (D*D) D D, hcubic,
        smul_mul_assoc, smul_smul, smul_smul]
      have hscale : r⁻¹ * (r⁻¹ * (1-s)) = 1 := by
        calc _ = r⁻¹ * (r⁻¹ * r^2) := congrArg (fun t => r⁻¹ * (r⁻¹ * t)) hr.symm
             _ = 1 := by field_simp
      change (r⁻¹ * r⁻¹ * (1-s)) • (D*D) = D*D
      rw [mul_assoc, hscale, one_smul]
    rw [traceNorm, he, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, htr, ← hr]
    field_simp

private theorem sqrt_pureState (v : n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    CFC.sqrt (DensityOp.pureState v hv).mat = ketBra v v := by
  apply CFC.sqrt_unique _ (DensityOp.pureState v hv).posSemidef.nonneg
  change ketBra v v * ketBra v v = ketBra v v
  simp [ketBra_mul, star_dot_self, hv]

/-- The root fidelity of pure states is the absolute value of their vector overlap. -/
@[simp] theorem fidelity_pureState (u v : n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    fidelity (DensityOp.pureState u hu) (DensityOp.pureState v hv) = ‖star u ⬝ᵥ v‖ := by
  rw [fidelity, sqrt_pureState, sqrt_pureState, ketBra_mul, traceNorm_smul]
  suffices h : traceNorm (ketBra u v) = 1 by rw [h, mul_one]
  have ha : (ketBra u v)ᴴ = ketBra v u := by simp [ketBra, conjTranspose_vecMulVec]
  rw [traceNorm, ha, ketBra_mul, star_dot_self, hu, Complex.ofReal_one, one_smul]
  change (CFC.sqrt (DensityOp.pureState v hv).mat).trace.re = 1
  rw [sqrt_pureState]
  exact (DensityOp.pureState v hv).trace_re

/-- The amplitude matrix of a purification, with the column index in the environment. -/
private def amplitudeVector (A : Matrix n n ℂ) (p : n × n) : ℂ := A p.1 p.2

omit [DecidableEq n] in
private theorem amplitude_overlap (A B : Matrix n n ℂ) :
    star (amplitudeVector A) ⬝ᵥ amplitudeVector B = (Aᴴ*B).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, amplitudeVector, Pi.star_apply, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply]
  exact sum_comm

private theorem amplitude_normalized (A : Matrix n n ℂ) (ρ : DensityOp n) (h : A*Aᴴ = ρ.mat) :
    ∑ i, Complex.normSq (amplitudeVector A i) = 1 := by
  have he := amplitude_overlap A A
  rw [star_dot_self, trace_mul_comm, h, ρ.trace_eq_one] at he
  exact_mod_cast he

private theorem amplitude_marginal (A : Matrix n n ℂ) (ρ : DensityOp n) (h : A*Aᴴ = ρ.mat) :
    (DensityOp.pureState (amplitudeVector A)
      (amplitude_normalized A ρ h)).partialTraceRight = ρ := by
  apply DensityOp.ext
  rw [← h]
  rfl

/-- For an invertible amplitude the polar unitary is explicitly `A |A|⁻¹`. -/
theorem invertible_polar (A : Matrix n n ℂ) (ha : IsUnit A) :
    A * (CFC.abs A)⁻¹ ∈ unitary (Matrix n n ℂ) ∧
      (A * (CFC.abs A)⁻¹)ᴴ * A = CFC.abs A := by
  obtain ⟨U, hU⟩ := exists_unitary_polar A
  have hb : IsUnit (CFC.abs A) :=
    (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg A)).mpr (ha.star.mul ha)
  have hw : A * (CFC.abs A)⁻¹ = U := by
    nth_rw 1 [hU]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hb),
      mul_one]
  rw [hw]
  refine ⟨U.2, ?_⟩
  nth_rw 1 [hU]
  rw [← Matrix.mul_assoc, show (U : Matrix n n ℂ)ᴴ * U = 1 from U.2.1, one_mul]

/-- Unit vectors purifying both states with real overlap equal to their root fidelity. -/
theorem uhlmann_purification (ρ σ : DensityOp n) :
    ∃ (u v : n × n → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1)
      (hv : ∑ i, Complex.normSq (v i) = 1),
      (DensityOp.pureState u hu).partialTraceRight = ρ ∧
      (DensityOp.pureState v hv).partialTraceRight = σ ∧ star u ⬝ᵥ v = (fidelity ρ σ : ℂ) := by
  let A := CFC.sqrt ρ.mat * CFC.sqrt σ.mat
  obtain ⟨U, hU⟩ := exists_unitary_polar A
  let W : Matrix n n ℂ := U
  have hw := U.property
  have hwa : Wᴴ * A = CFC.abs A := by
    nth_rw 1 [hU]
    rw [← Matrix.mul_assoc, show Wᴴ * (U : Matrix n n ℂ) = 1 from U.2.1, one_mul]
  let X := CFC.sqrt ρ.mat * W
  let Y := CFC.sqrt σ.mat
  have hx : X*Xᴴ = ρ.mat := by
    simp only [X, conjTranspose_mul, ρ.posSemidef.conjTranspose_sqrt, ← Matrix.mul_assoc,
      Matrix.mul_assoc (CFC.sqrt ρ.mat) W Wᴴ, show W*Wᴴ = 1 from hw.2, mul_one,
      ρ.posSemidef.sqrt_mul_sqrt]
  have hy : Y*Yᴴ = σ.mat := by
    rw [show Y = CFC.sqrt σ.mat from rfl, σ.posSemidef.conjTranspose_sqrt,
      σ.posSemidef.sqrt_mul_sqrt]
  have ho : (Xᴴ * Y).trace = (fidelity ρ σ : ℂ) := by
    change ((CFC.sqrt ρ.mat * W)ᴴ * Y).trace = _
    rw [conjTranspose_mul, ρ.posSemidef.conjTranspose_sqrt, Matrix.mul_assoc, hwa]
    exact Complex.eq_re_of_ofReal_le (r := 0)
      (by simpa using (CFC.abs_nonneg A).posSemidef.trace_nonneg)
  exact ⟨_, _, _, _, amplitude_marginal X ρ hx, amplitude_marginal Y σ hy,
    (amplitude_overlap X Y).trans ho⟩

/-- Monotonicity under partial trace gives the upper bound even for singular states. -/
theorem traceDist_le_sqrt_one_sub_fidelity_sq (ρ σ : DensityOp n) :
    traceDist ρ σ ≤ Real.sqrt (1 - fidelity ρ σ ^ 2) := by
  obtain ⟨u, v, hu, hv, hρ, hσ, ho⟩ := uhlmann_purification ρ σ
  have hd := traceDist_partialTraceRight_le (DensityOp.pureState u hu) (DensityOp.pureState v hv)
  rwa [hρ, hσ, traceDist_pureState, ho, Complex.normSq_ofReal, ← sq] at hd

private def groupTest {α : Type*} [Fintype α] (E : POVM n α) (g : α → Bool) : POVM n Bool where
  effect b := ∑ i, if g i = b then E i else 0
  posSemidef b :=
    posSemidef_sum univ fun i _ => by
      split_ifs <;> first | exact E.posSemidef i | exact PosSemidef.zero
  sum_eq_one := by rw [sum_comm]; simpa using E.sum_eq_one

private theorem bornProb_groupTest {α : Type*} [Fintype α] (ρ : DensityOp n)
    (E : POVM n α) (g : α → Bool) :
    bornProb ρ (groupTest E g) true = ∑ i, if g i = true then bornProb ρ E i else 0 := by
  simp only [bornProb, groupTest, Finset.mul_sum, trace_sum, Complex.re_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- A finite measurement contracts trace distance to classical total variation. -/
theorem l1_bornProb_sub_le_two_mul_traceDist {α : Type*} [Fintype α]
    (ρ σ : DensityOp n) (E : POVM n α) :
    ∑ a, |bornProb ρ E a - bornProb σ E a| ≤ 2 * traceDist ρ σ := by
  let g (a : α) := decide (bornProb σ E a ≤ bornProb ρ E a)
  have h := bornProb_sub_le_traceDist ρ σ (groupTest E g)
  rw [bornProb_groupTest, bornProb_groupTest] at h
  have he (a : α) : |bornProb ρ E a - bornProb σ E a| =
      2 * ((if g a then bornProb ρ E a else 0) - (if g a then bornProb σ E a else 0)) -
      (bornProb ρ E a - bornProb σ E a) := by
    by_cases ha : bornProb σ E a ≤ bornProb ρ E a
    · simp [g, ha, abs_of_nonneg (sub_nonneg.mpr ha)]
      ring
    · simp [g, ha, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ha))]
  simp only [he, sum_sub_distrib, ← Finset.mul_sum, sum_bornProb]
  linarith

/-- The classical Bhattacharyya coefficient of any measurement is bounded below
by one minus the quantum trace distance. -/
theorem one_sub_bhattacharyya_le_traceDist {α : Type*} [Fintype α] (ρ σ : DensityOp n)
    (E : POVM n α) :
    1 - ∑ i, Real.sqrt (bornProb ρ E i * bornProb σ E i) ≤ traceDist ρ σ := by
  let g (i : α) := decide (bornProb σ E i ≤ bornProb ρ E i)
  have hb := bornProb_sub_le_traceDist ρ σ (groupTest E g)
  rw [bornProb_groupTest, bornProb_groupTest, ← sum_sub_distrib] at hb
  rw [← sum_bornProb ρ E, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ => ?_) hb
  have hp := bornProb_nonneg ρ E i
  have hq := bornProb_nonneg σ E i
  by_cases h : bornProb σ E i ≤ bornProb ρ E i
  · simp only [g, h, decide_true, ↓reduceIte, sub_le_sub_iff_left]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right h hq])
  · simp only [g, h, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_nonpos]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hp])

/-- Fuchs–Caves likelihood-ratio observable, used with positive definite reference after
depolarization. -/
private def fuchsCavesOperator (ρ σ : DensityOp n) : Matrix n n ℂ :=
  (CFC.sqrt σ.mat)⁻¹ * CFC.sqrt (CFC.sqrt σ.mat * ρ.mat * CFC.sqrt σ.mat) * (CFC.sqrt σ.mat)⁻¹

private theorem fuchsCaves_pos (ρ σ : DensityOp n) : (fuchsCavesOperator ρ σ).PosSemidef := by
  let S := CFC.sqrt σ.mat
  have hS := (CFC.sqrt_nonneg σ.mat).posSemidef.inv.isHermitian.eq
  simpa only [fuchsCavesOperator, S, hS] using
    (CFC.sqrt_nonneg (S * ρ.mat * S)).posSemidef.mul_mul_conjTranspose_same S⁻¹

private theorem fuchsCaves_identities (ρ σ : DensityOp n) (hσ : σ.mat.PosDef) :
    let M := fuchsCavesOperator ρ σ
    M * σ.mat * M = ρ.mat ∧ (σ.mat * M).trace.re = fidelity ρ σ := by
  let S := CFC.sqrt σ.mat
  let B := CFC.sqrt (S * ρ.mat * S)
  have hs := (CFC.isUnit_sqrt_iff _ σ.posSemidef.nonneg).mpr hσ.isUnit
  have hd : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hs
  have hss : S*S = σ.mat := σ.posSemidef.sqrt_mul_sqrt
  have hb : B*B = S*ρ.mat*S := CFC.sqrt_mul_sqrt_self _ (by
    simpa only [σ.posSemidef.conjTranspose_sqrt] using
      (ρ.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt σ.mat)).nonneg)
  change (S⁻¹*B*S⁻¹)*σ.mat*(S⁻¹*B*S⁻¹) = ρ.mat ∧ (σ.mat*(S⁻¹*B*S⁻¹)).trace.re = _
  rw [← hss]
  constructor
  · simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hd,
      Matrix.mul_nonsing_inv_cancel_left _ _ hd]
    rw [← Matrix.mul_assoc B, hb]
    simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul_cancel_left _ _ hd]
  · rw [fidelity_eq_trace_sqrt]
    change ((S*S)*(S⁻¹*B*S⁻¹)).trace.re = B.trace.re
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hd, one_mul]

private theorem bornProb_conjBasis (U : unitary (Matrix n n ℂ)) (r : DensityOp n) (i : n) :
    bornProb r (POVM.computationalBasis.conjUnitary (U : Matrix n n ℂ)
        (Unitary.coe_mul_star_self _)) i =
      (Unitary.conjStarAlgAut ℂ _ (star U) r.mat i i).re := by
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]
  let D : Matrix n n ℂ := diagonal fun j => if j = i then 1 else 0
  change (r.mat * ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ)).trace.re = _
  rw [← Matrix.mul_assoc r.mat, trace_mul_cycle, ← Matrix.mul_assoc]
  simp [D, Matrix.trace, Matrix.mul_diagonal, mul_ite]

/-- The eigenbasis PVM of the likelihood-ratio observable attains root fidelity
as its classical Bhattacharyya coefficient. -/
theorem exists_projective_bhattacharyya_eq_fidelity (ρ σ : DensityOp n) (hσ : σ.mat.PosDef) :
    ∃ E : POVM n n, E.IsProjective ∧
      ∑ i, Real.sqrt (bornProb ρ E i * bornProb σ E i) = fidelity ρ σ := by
  set M := fuchsCavesOperator ρ σ
  have hM : M.PosSemidef := fuchsCaves_pos ..
  set U := hM.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ _ (star U)
  let eigen := hM.isHermitian.eigenvalues
  let E := POVM.computationalBasis.conjUnitary (U : Matrix n n ℂ) (Unitary.coe_mul_star_self _)
  refine ⟨E, ?_, ?_⟩
  · let C := Unitary.conjStarAlgAut ℂ _ U
    intro i j
    change C (POVM.computationalBasis i) * C (POVM.computationalBasis j) = if i = j then C _ else 0
    rw [← map_mul, POVM.computationalBasis_isProjective i j]
    split <;> simp
  · have hd : φ M = diagonal (fun i => (eigen i : ℂ)) :=
      hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have htrace (Z : Matrix n n ℂ) : (φ Z).trace = Z.trace := by
      simp only [φ, Unitary.conjStarAlgAut_star_apply, trace_mul_cycle (star (U : Matrix n n ℂ)) Z]
      rw [show (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 from U.2.2, one_mul]
    have hprob (r : DensityOp n) (i : n) : bornProb r E i = (φ r.mat i i).re :=
      bornProb_conjBasis U r i
    obtain ⟨he, ht⟩ := fuchsCaves_identities ρ σ hσ
    have hr : φ ρ.mat = φ M * φ σ.mat * φ M := by rw [← map_mul, ← map_mul, he]
    have hratio (i : n) : bornProb ρ E i = eigen i ^ 2 * bornProb σ E i := by
      rw [hprob, hprob, hr, hd]
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.mul_re, Complex.mul_im]
      ring
    have hcoef (i : n) : Real.sqrt (bornProb ρ E i * bornProb σ E i) =
        eigen i * bornProb σ E i := by
      rw [hratio, show eigen i ^ 2 * bornProb σ E i * bornProb σ E i =
          (eigen i * bornProb σ E i)^2 by ring,
        Real.sqrt_sq (mul_nonneg (hM.eigenvalues_nonneg i) (bornProb_nonneg ..))]
    rw [← ht, ← htrace (σ.mat * M), map_mul, hd]
    simp_rw [hcoef]
    simp only [hprob, trace, diag_apply, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact sum_congr rfl fun i _ => mul_comm _ _

private theorem fidelity_lower_posDef (ρ σ : DensityOp n) (hσ : σ.mat.PosDef) :
    1 - fidelity ρ σ ≤ traceDist ρ σ := by
  obtain ⟨E, _, he⟩ := exists_projective_bhattacharyya_eq_fidelity ρ σ hσ
  rw [← he]
  exact one_sub_bhattacharyya_le_traceDist ..

open Filter
open scoped _root_.Topology

private theorem depolarize_error [Nonempty n] (ρ : DensityOp n) (e : Set.Icc (0:ℝ) 1) :
    traceNorm ((depolarize ρ e).mat - ρ.mat) =
      e.val * traceNorm ((tracialState n).mat - ρ.mat) := by
  rw [depolarize, DensityOp.mix_mat]
  have h : (1-e.val) • ρ.mat + e.val • (tracialState n).mat - ρ.mat =
      e.val • ((tracialState n).mat - ρ.mat) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [h, traceNorm_real_smul, abs_of_nonneg e.property.1]

/-- Depolarizing both arguments by a vanishing amount preserves root fidelity in the limit. -/
theorem tendsto_fidelity_depolarize [Nonempty n] (ρ σ : DensityOp n) {ι : Type*} {l : Filter ι}
    (ε : ι → Set.Icc (0:ℝ) 1) (hε : Tendsto (fun i => (ε i).val) l (𝓝 0)) :
    Tendsto (fun i => fidelity (depolarize ρ (ε i)) (depolarize σ (ε i))) l (𝓝 (fidelity ρ σ)) := by
  have hn (r : DensityOp n) :
      Tendsto (fun i => Real.sqrt (traceNorm ((depolarize r (ε i)).mat - r.mat))) l (𝓝 0) := by
    simp_rw [depolarize_error]
    have h := (hε.mul_const (traceNorm ((tracialState n).mat-r.mat))).sqrt
    simpa using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun i => abs_fidelity_sub_le ..)
  simpa using (hn ρ).add (hn σ)

private theorem tendsto_traceDist_depolarize [Nonempty n] (ρ σ : DensityOp n)
    {ι : Type*} {l : Filter ι}
    (ε : ι → Set.Icc (0:ℝ) 1) (hε : Tendsto (fun i => (ε i).val) l (𝓝 0)) :
    Tendsto (fun i => traceDist (depolarize ρ (ε i)) (depolarize σ (ε i)))
      l (𝓝 (traceDist ρ σ)) := by
  have h (e : Set.Icc (0:ℝ) 1) : traceDist (depolarize ρ e) (depolarize σ e) =
      (1-e.val) * traceDist ρ σ := by
    simp only [traceDist, depolarize, DensityOp.mix_mat, add_sub_add_right_eq_sub,
      ← smul_sub, traceNorm_real_smul, abs_of_nonneg (sub_nonneg.mpr e.property.2)]
    ring
  simp_rw [h]
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hε).mul_const (traceDist ρ σ)

/-- Both Fuchs–van de Graaf inequalities, with root fidelity and half trace norm. -/
theorem fuchs_van_de_graaf (ρ σ : DensityOp n) :
    1 - fidelity ρ σ ≤ traceDist ρ σ ∧ traceDist ρ σ ≤ Real.sqrt (1 - fidelity ρ σ ^ 2) := by
  let _ : Nonempty n := ρ.spectralDist.exists_pmf_pos.elim fun i _ => ⟨i⟩
  let ε (j : ℕ) : Set.Icc (0:ℝ) 1 := ⟨1/(j+1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) j]⟩
  have hp (j : ℕ) : 0 < (ε j).val := by dsimp [ε]; positivity
  have he : Tendsto (fun j => (ε j).val) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf := tendsto_fidelity_depolarize ρ σ ε he
  have ht := tendsto_traceDist_depolarize ρ σ ε he
  exact ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hf) ht
    (fun j => fidelity_lower_posDef _ _ (depolarize_posDef σ _ (hp j))),
    traceDist_le_sqrt_one_sub_fidelity_sq ρ σ⟩

/-- Root fidelity equals one exactly for identical states. -/
theorem fidelity_eq_one_iff (ρ σ : DensityOp n) : fidelity ρ σ = 1 ↔ ρ = σ := by
  constructor
  · intro h
    apply (traceDist_eq_zero_iff ρ σ).mp
    exact le_antisymm (by simpa [h] using (fuchs_van_de_graaf ρ σ).2) (traceDist_nonneg ..)
  · rintro rfl
    have ht := (traceDist_eq_zero_iff ρ ρ).mpr rfl
    linarith [(fuchs_van_de_graaf ρ ρ).1, fidelity_le_one ρ ρ]

@[simp] theorem fidelity_self (ρ : DensityOp n) : fidelity ρ ρ = 1 :=
  (fidelity_eq_one_iff ..).2 rfl

end
end SOA.Quantum

#print axioms SOA.Quantum.traceNorm_eq_sum_abs_eigenvalues
#print axioms SOA.Quantum.traceNorm_isometries
#print axioms SOA.Quantum.traceNorm_add_le
#print axioms SOA.Quantum.helstromPOVM_isProjective
#print axioms SOA.Quantum.helstrom_upper_bound
#print axioms SOA.Quantum.helstrom_attained
#print axioms SOA.Quantum.traceDist_eq_iSup
#print axioms SOA.Quantum.traceDist_partialTraceRight_le
#print axioms SOA.Quantum.traceDist_applyState_le
#print axioms SOA.Quantum.quantum_pinsker_real
#print axioms SOA.Quantum.quantum_pinsker
#print axioms SOA.Quantum.powers_stormer
#print axioms SOA.Quantum.abs_fidelity_sub_le
#print axioms SOA.Quantum.traceDist_pureState
#print axioms SOA.Quantum.exists_projective_bhattacharyya_eq_fidelity
#print axioms SOA.Quantum.fuchs_van_de_graaf
#print axioms SOA.Quantum.fidelity_eq_one_iff
#print axioms SOA.Quantum.traceNorm_zero
#print axioms SOA.Quantum.traceNorm_smul
#print axioms SOA.Quantum.traceDist_self
#print axioms SOA.Quantum.traceDist_triangle
#print axioms SOA.Quantum.traceDist_conjIsometry
#print axioms SOA.Quantum.l1_bornProb_sub_le_two_mul_traceDist
#print axioms SOA.Quantum.uhlmann_purification
#print axioms SOA.Quantum.traceDist_le_sqrt_one_sub_fidelity_sq
#print axioms SOA.Quantum.fidelity_pureState
#print axioms SOA.Quantum.fidelity_self
#print axioms SOA.Quantum.traceDist_sq_le_quantumRelEntropyReal
#print axioms SOA.Quantum.exists_unitary_polar
#print axioms SOA.Quantum.traceNorm_le_sqrt_card_mul_frobenius
