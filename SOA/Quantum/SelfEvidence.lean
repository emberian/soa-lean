import SOA.Quantum.Instrument
import SOA.Quantum.QubitGates

/-!
# Quantum Reference Frames, Stinespring Bulk Isometries, and *There Is No Self-Evidence*

Operational quantum boundary indistinguishability for finite-dimensional quantum agents and
environments, following Sandved-Smith, Fields, Doctor, Laukkonen & Hohwy (2026, PsyArXiv `m78z2`):

* `TensorPartition m k`: a global unitary `W : Matrix (m × k) (m × k) ℂ` (`W * Wᴴ = 1`)
  re-identifying the global Hilbert space with an `Agent (m) ⊗ Environment (k)` factorization.
* `partialTraceRight`, `DensityOp.partialTraceRight`, `POVM.liftLeft`, `purity`, and
  `bornProb_liftLeft_eq_partialTraceRight`: reduced agent states and local Born probabilities.
* **`no_self_evidence_quantum`** and **`entangling_boundary_witness`**: co-rotating `(ρ, U, instA)`
  by any global unitary `W` preserves `streamProb` at every horizon `h : List α` even when `W`
  turns a pure product state (`purity = 1`) into a maximally entangled Bell state (`purity = 1/2`),
  paired with the sharpness test `boundary_mismatch_distinguishable`.
* **`fixed_agent_bulk_isometry_indistinguishability`**: with the agent's local Hilbert space `m`
  and local Kraus instrument `instA` held **strictly fixed and un-rotated**, any two external
  environments `(k₁, ρ₁, U₁)` and `(k₂, ρ₂, U₂)` of **potentially different dimensions**
  intertwined by a bulk Stinespring isometry `V : Matrix k₂ k₁ ℂ` (`Vᴴ * V = 1`) induce the
  **exact same multi-step stream semimeasure `streamProb`** at every finite horizon `h : List α`.
* **`horizon_partialTrace_indistinguishability`** and **`mixed_vs_pure_cosmos_indistinguishable`**:
  partial trace over an inaccessible bulk horizon `k_far` intertwines `applyList` at every step,
  so a `2`-dimensional mixed classical environment `|0⟩⟨0|_A ⊗ (I₂/2)_E` (`purity = 1/2`) and a
  `4`-dimensional globally **pure** entangled cosmos `|0⟩⟨0|_A ⊗ |Φ⁺⟩⟨Φ⁺|_{E_near × E_far}`
  (`purity = 1`, `card (Fin 2) ≠ card (Fin 2 × Fin 2)`) yield identical multi-step observation
  streams under the exact same un-rotated local agent instrument `instA`.

(Classical Markov blankets and variational free energy live in `SOA.Agency.MarkovBlanket`;
classical hidden-variable post-selection and Müller's loophole live in `SOA.Bell.PostSelection`.)

## References

* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
-/

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker ENNReal

/-! ### Quantum Reference Frames and *There Is No Self-Evidence* (`m78z2`) -/

/-- A quantum tensor partition (agent/environment boundary choice) on `m × k`: a global unitary
matrix `W : Matrix (m × k) (m × k) ℂ` (`W * Wᴴ = 1`). -/
structure TensorPartition (m k : Type*) [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] where
  /-- Global unitary relating two `Agent (m) ⊗ Environment (k)` decompositions. -/
  W : Matrix (m × k) (m × k) ℂ
  /-- Unitarity `W * Wᴴ = 1`. -/
  isUnitary : W * Wᴴ = 1

namespace TensorPartition

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

theorem conjTranspose_mul (part : TensorPartition m k) : part.Wᴴ * part.W = 1 :=
  mul_eq_one_comm.mp part.isUnitary

end TensorPartition

section PartialTraceAndPurity

variable {m k α : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype α]

/-- Partial trace `Tr_E(M)` over the right (environment) factor `k`. -/
def partialTraceRight (M : Matrix (m × k) (m × k) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ e : k, M (i, e) (j, e)

theorem posSemidef_partialTraceRight {M : Matrix (m × k) (m × k) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  let V : k → Matrix m (m × k) ℂ := fun e i p => if p = (i, e) then 1 else 0
  have hVM : ∀ (e : k) (i : m) (q : m × k), (V e * M) i q = M (i, e) q := fun e i q => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i, e)]
    · simp [V]
    · intro p _ hp; simp [V, hp]
    · intro h; exact absurd (Finset.mem_univ (i, e)) h
  have hVMV : ∀ (e : k) (i j : m), (V e * M * (V e)ᴴ) i j = M (i, e) (j, e) := fun e i j => by
    rw [Matrix.mul_apply]
    simp_rw [hVM]
    rw [Finset.sum_eq_single (j, e)]
    · rw [conjTranspose_apply]; simp [V]
    · intro p _ hp; rw [conjTranspose_apply]; simp [V, hp]
    · intro h; exact absurd (Finset.mem_univ (j, e)) h
  have heq : partialTraceRight M = ∑ e : k, V e * M * (V e)ᴴ := by
    ext i j
    simp [partialTraceRight, Matrix.sum_apply, hVMV]
  rw [heq]
  exact posSemidef_sum Finset.univ fun e _ => hM.mul_mul_conjTranspose_same (V e)

omit [DecidableEq m] [DecidableEq k] in
theorem trace_partialTraceRight (M : Matrix (m × k) (m × k) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp [partialTraceRight, Matrix.trace, Fintype.sum_prod_type]

/-- Reduced agent density operator `Tr_E(ρ)` obtained by tracing out the environment `k`. -/
noncomputable def DensityOp.partialTraceRight (ρ : DensityOp (m × k)) : DensityOp m where
  mat := SOA.Quantum.partialTraceRight ρ.mat
  posSemidef := posSemidef_partialTraceRight ρ.posSemidef
  trace_eq_one := by rw [trace_partialTraceRight, ρ.trace_eq_one]

/-- Lifting an internal agent POVM `E : POVM m α` to `E_a ⊗ I_k` on `m × k`. -/
noncomputable def POVM.liftLeft (k : Type*) [Fintype k] [DecidableEq k] (E : POVM m α) :
    POVM (m × k) α where
  effect a := E a ⊗ₖ (1 : Matrix k k ℂ)
  posSemidef a := (E.posSemidef a).kronecker PosSemidef.one
  sum_eq_one := by rw [← sum_kronecker, E.sum_eq_one, one_kronecker_one]

/-- Local Born probabilities on `E_a ⊗ I_k` coincide with Born probabilities on `Tr_E(ρ)`. -/
theorem bornProb_liftLeft_eq_partialTraceRight (ρ : DensityOp (m × k)) (E : POVM m α) (a : α) :
    bornProb ρ (E.liftLeft k) a = bornProb ρ.partialTraceRight E a := by
  unfold bornProb
  refine congrArg Complex.re ?_
  have hdiag : ∀ (i : m) (e : k),
      (ρ.mat * (E.liftLeft k) a) (i, e) (i, e) = ∑ j : m, ρ.mat (i, e) (j, e) * E a j i := by
    intro i e
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [POVM.liftLeft]
    · intro e' _ he'; simp [POVM.liftLeft, he']
    · intro he; exact absurd (Finset.mem_univ e) he
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hdiag,
    DensityOp.partialTraceRight, partialTraceRight, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]

/-- Partial trace of a product state `ρ_A ⊗ₖ ρ_E` recovers `ρ_A`. -/
theorem partialTraceRight_kronecker (ρA : DensityOp m) (ρE : DensityOp k) :
    (ρA.kronecker ρE).partialTraceRight = ρA := by
  ext i j
  simp only [DensityOp.partialTraceRight, DensityOp.kronecker, partialTraceRight,
    Matrix.kronecker_apply, ← Finset.mul_sum]
  have htr : ∑ e : k, ρE.mat e e = 1 := ρE.trace_eq_one
  rw [htr, mul_one]

/-- Purity `Re Tr(σ²)` of a density operator (`= 1` for pure states, `< 1` for mixed states). -/
noncomputable def purity (σ : DensityOp m) : ℝ :=
  ((σ.mat * σ.mat).trace).re

theorem purity_pureState (ψ : m → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    purity (DensityOp.pureState ψ hψ) = 1 := by
  have hsq : (DensityOp.pureState ψ hψ).mat * (DensityOp.pureState ψ hψ).mat =
      (DensityOp.pureState ψ hψ).mat := by
    ext i j
    simp only [DensityOp.pureState, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
      RCLike.star_def]
    have hmid : ∑ l : m, ψ i * (starRingEnd ℂ) (ψ l) * (ψ l * (starRingEnd ℂ) (ψ j)) =
        ψ i * (starRingEnd ℂ) (ψ j) * ∑ l : m, (Complex.normSq (ψ l) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Complex.mul_conj (ψ l)]
      ring
    rw [hmid]
    have h1 : (∑ l : m, (Complex.normSq (ψ l) : ℂ)) = 1 := by exact_mod_cast hψ
    rw [h1, mul_one]
  rw [purity, hsq, (DensityOp.pureState ψ hψ).trace_re]

end PartialTraceAndPurity

section UnitaryBoundaryIndistinguishability

variable {n m k α : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] [Fintype α]

/-- Unitary conjugation `K_{a,j} ↦ W K_{a,j} Wᴴ` of any selective Kraus instrument. -/
noncomputable def SelectiveInstrument.conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) : SelectiveInstrument n α where
  krausRank := inst.krausRank
  kraus a j := W * inst.kraus a j * Wᴴ
  posSemidef_defect := by
    have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
    have hterm : ∀ a j, (W * inst.kraus a j * Wᴴ)ᴴ * (W * inst.kraus a j * Wᴴ) =
        W * ((inst.kraus a j)ᴴ * inst.kraus a j) * Wᴴ := fun a j => by
      have hk : (W * inst.kraus a j * Wᴴ)ᴴ = W * (inst.kraus a j)ᴴ * Wᴴ := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      rw [hk]
      calc W * (inst.kraus a j)ᴴ * Wᴴ * (W * inst.kraus a j * Wᴴ)
          = W * ((inst.kraus a j)ᴴ * (Wᴴ * W) * inst.kraus a j) * Wᴴ := by noncomm_ring
        _ = W * ((inst.kraus a j)ᴴ * inst.kraus a j) * Wᴴ := by rw [hW', mul_one]
    have hdef : (1 : Matrix n n ℂ) -
        ∑ a, ∑ j, (W * inst.kraus a j * Wᴴ)ᴴ * (W * inst.kraus a j * Wᴴ) =
        W * (1 - ∑ a, ∑ j, (inst.kraus a j)ᴴ * inst.kraus a j) * Wᴴ := by
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [mul_sub, mul_one, sub_mul, hW]
    rw [hdef]
    exact inst.posSemidef_defect.mul_mul_conjTranspose_same W

theorem SelectiveInstrument.applyMat_conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (a : α) :
    (inst.conjUnitary W hW).applyMat (W * M * Wᴴ) a = W * inst.applyMat M a * Wᴴ := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  simp only [applyMat, conjUnitary, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk : (W * inst.kraus a j * Wᴴ)ᴴ = W * (inst.kraus a j)ᴴ * Wᴴ := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [hk]
  calc W * inst.kraus a j * Wᴴ * (W * M * Wᴴ) * (W * (inst.kraus a j)ᴴ * Wᴴ)
      = W * (inst.kraus a j * (Wᴴ * W) * M * (Wᴴ * W) * (inst.kraus a j)ᴴ) * Wᴴ := by noncomm_ring
    _ = W * (inst.kraus a j * M * (inst.kraus a j)ᴴ) * Wᴴ := by
        rw [hW', mul_one, mul_one, Matrix.mul_assoc, Matrix.mul_assoc]

theorem SelectiveInstrument.applyList_conjUnitary (W : Matrix n n ℂ) (hW : W * Wᴴ = 1)
    (inst : SelectiveInstrument n α) (M : Matrix n n ℂ) (h : List α) :
    (inst.conjUnitary W hW).applyList (W * M * Wᴴ) h = W * inst.applyList M h * Wᴴ := by
  induction h generalizing M with
  | nil => rfl
  | cons a t ih =>
    simp only [applyList_cons, applyMat_conjUnitary, ih]

/-- One dynamical observation step on `m × k`: global unitary evolution `U` followed by local agent
instrument `K_{a,j} ⊗ₖ I_k`. -/
noncomputable def globalAgentInstrument (U : Matrix (m × k) (m × k) ℂ) (hU : U * Uᴴ = 1)
    (instA : SelectiveInstrument m α) : SelectiveInstrument (m × k) α where
  krausRank := instA.krausRank
  kraus a j := (instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) * U
  posSemidef_defect := by
    have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    have hterm : ∀ a j,
        ((instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) * U)ᴴ *
          ((instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) * U) =
        Uᴴ * (((instA.kraus a j)ᴴ * instA.kraus a j) ⊗ₖ (1 : Matrix k k ℂ)) * U := fun a j => by
      rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      have hk : ((instA.kraus a j)ᴴ ⊗ₖ (1 : Matrix k k ℂ)) *
          (instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) =
          ((instA.kraus a j)ᴴ * instA.kraus a j) ⊗ₖ (1 : Matrix k k ℂ) := by
        rw [← mul_kronecker_mul, one_mul]
      calc Uᴴ * ((instA.kraus a j)ᴴ ⊗ₖ 1) * ((instA.kraus a j ⊗ₖ 1) * U)
          = Uᴴ * (((instA.kraus a j)ᴴ ⊗ₖ 1) * (instA.kraus a j ⊗ₖ 1)) * U := by noncomm_ring
        _ = Uᴴ * (((instA.kraus a j)ᴴ * instA.kraus a j) ⊗ₖ 1) * U := by rw [hk]
    have hdef : (1 : Matrix (m × k) (m × k) ℂ) -
        ∑ a, ∑ j, ((instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) * U)ᴴ *
          ((instA.kraus a j ⊗ₖ (1 : Matrix k k ℂ)) * U) =
        Uᴴ * ((1 - ∑ a, ∑ j, (instA.kraus a j)ᴴ * instA.kraus a j) ⊗ₖ (1 : Matrix k k ℂ)) * U := by
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_kronecker]
      rw [sub_kronecker, one_kronecker_one, mul_sub, mul_one, sub_mul, hU']
    rw [hdef]
    exact (instA.posSemidef_defect.kronecker PosSemidef.one).conjTranspose_mul_mul_same U

/-- Transforming `(U, K_{a,j} ⊗ₖ I_k)` into the `part.W` quantum reference frame:
`U' = W U Wᴴ` and boundary operators `W (K_{a,j} ⊗ₖ I_k) Wᴴ`. -/
noncomputable def transformGlobalAgentInstrument (part : TensorPartition m k)
    (U : Matrix (m × k) (m × k) ℂ) (hU : U * Uᴴ = 1) (instA : SelectiveInstrument m α) :
    SelectiveInstrument (m × k) α :=
  (globalAgentInstrument U hU instA).conjUnitary part.W part.isUnitary

/-- **Unitary Boundary Indistinguishability / *There Is No Self-Evidence*
(Sandved-Smith, Fields, Doctor, Laukkonen & Hohwy 2026, `m78z2`)**:
for *any* global state `ρ`, *any* global unitary dynamics `U`, *any* internal agent Kraus
instrument `instA` acting locally on `m`, and *any* unitary boundary re-partition
`part : TensorPartition m k`, the multi-step observation stream measure `streamProb` is
**identically equal at every finite horizon `h : List α`**. -/
theorem no_self_evidence_quantum (part : TensorPartition m k) (ρ : DensityOp (m × k))
    (U : Matrix (m × k) (m × k) ℂ) (hU : U * Uᴴ = 1) (instA : SelectiveInstrument m α)
    (h : List α) :
    streamProb (ρ.conjUnitary part.W part.isUnitary)
      (transformGlobalAgentInstrument part U hU instA) h =
      streamProb ρ (globalAgentInstrument U hU instA) h := by
  simp only [streamProb, streamProbReal, transformGlobalAgentInstrument, DensityOp.conjUnitary_mat,
    SelectiveInstrument.applyList_conjUnitary]
  have htr : (part.W * (globalAgentInstrument U hU instA).applyList ρ.mat h * part.Wᴴ).trace =
      ((globalAgentInstrument U hU instA).applyList ρ.mat h).trace := by
    rw [Matrix.trace_mul_comm (part.W * _) part.Wᴴ, ← Matrix.mul_assoc, part.conjTranspose_mul,
      one_mul]
  rw [htr]

/-- Single-step Born-rule covariance under any `TensorPartition m k`. -/
theorem no_self_evidence_bornProb (part : TensorPartition m k) (ρ : DensityOp (m × k))
    (E : POVM m α) (a : α) :
    let EW : POVM (m × k) α :=
      ⟨fun b => part.W * (E.liftLeft k b) * part.Wᴴ,
       fun b => ((E.liftLeft k).posSemidef b).mul_mul_conjTranspose_same part.W,
       by simp only [← Finset.sum_mul, ← Finset.mul_sum, (E.liftLeft k).sum_eq_one, mul_one,
            part.isUnitary]⟩
    bornProb (ρ.conjUnitary part.W part.isUnitary) EW a = bornProb ρ (E.liftLeft k) a := by
  intro EW
  have hW' := part.conjTranspose_mul
  simp only [bornProb, EW, DensityOp.conjUnitary_mat]
  have htr : (part.W * ρ.mat * part.Wᴴ * (part.W * (E.liftLeft k) a * part.Wᴴ)).trace =
      (ρ.mat * (E.liftLeft k) a).trace := by
    have hmul : part.W * ρ.mat * part.Wᴴ * (part.W * (E.liftLeft k) a * part.Wᴴ) =
        part.W * (ρ.mat * (part.Wᴴ * part.W) * (E.liftLeft k) a) * part.Wᴴ := by noncomm_ring
    rw [hmul, hW', mul_one, Matrix.trace_mul_comm (part.W * _) part.Wᴴ, ← Matrix.mul_assoc,
      hW', one_mul]
  rw [htr]

end UnitaryBoundaryIndistinguishability

/-! #### Explicit `2 × 2` entangling boundary witness and sharpness test -/

section EntanglingWitness

/-- Real Bell boundary orthogonal matrix `CNOT ∘ (H ⊗ I)`. -/
noncomputable def bellPartitionReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  cnotReal * (SOA.Bell.obsB0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Entangling Bell boundary unitary `W = CNOT ∘ (H ⊗ I)` on `Fin 2 × Fin 2`, mapping the product
state `|00⟩` to the maximally entangled Bell pair `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bellPartition : TensorPartition (Fin 2) (Fin 2) where
  W := cnot * (hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  isUnitary := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    have h1 : (hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (hadamardQubitᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [← mul_kronecker_mul, hadamardQubit_unitary, one_mul, one_kronecker_one]
    calc cnot * (hadamardQubit ⊗ₖ 1) * ((hadamardQubitᴴ ⊗ₖ 1) * cnotᴴ)
        = cnot * ((hadamardQubit ⊗ₖ 1) * (hadamardQubitᴴ ⊗ₖ 1)) * cnotᴴ := by
          noncomm_ring
      _ = 1 := by rw [h1, mul_one, cnot_unitary]

private lemma bellPartition_W_eq_map :
    bellPartition.W = bellPartitionReal.map Complex.ofRealHom := by
  have hk : hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (SOA.Bell.obsB0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom := by
    rw [hadamardQubit, ← map_ofReal_one (Fin 2), map_ofReal_kronecker]
  change cnot * (hadamardQubit ⊗ₖ 1) = _
  rw [hk, cnot, ← Matrix.map_mul, bellPartitionReal]

private lemma rhoW_bell_entry (a₁ b₁ a₂ b₂ : Fin 2) :
    (((DensityOp.basisState (0 : Fin 2)).kronecker (DensityOp.basisState (0 : Fin 2))).conjUnitary
      bellPartition.W bellPartition.isUnitary).mat (a₁, b₁) (a₂, b₂) =
      if a₁ = b₁ ∧ a₂ = b₂ then (1 / 2 : ℂ) else 0 := by
  let P0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    fun p q => if p = (0, 0) ∧ q = (0, 0) then 1 else 0
  have hρ0_map :
      ((DensityOp.basisState (0 : Fin 2)).kronecker (DensityOp.basisState (0 : Fin 2))).mat =
        P0.map Complex.ofRealHom := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.map_apply]
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [P0, DensityOp.kronecker, DensityOp.basisState_mat_apply]
  have hWT_map : bellPartition.Wᴴ = (bellPartitionRealᵀ).map Complex.ofRealHom := by
    rw [bellPartition_W_eq_map, map_ofReal_conjTranspose]
  have hρW_map :
      (((DensityOp.basisState (0 : Fin 2)).kronecker (DensityOp.basisState (0 : Fin 2))).conjUnitary
        bellPartition.W bellPartition.isUnitary).mat =
        (bellPartitionReal * P0 * bellPartitionRealᵀ).map Complex.ofRealHom := by
    rw [DensityOp.conjUnitary_mat, hWT_map, bellPartition_W_eq_map, hρ0_map,
      ← Matrix.map_mul, ← Matrix.map_mul]
  have hcol : ∀ p : Fin 2 × Fin 2,
      bellPartitionReal p (0, 0) = if p.1 = p.2 then (Real.sqrt 2)⁻¹ else 0 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [bellPartitionReal, cnotReal, SOA.Bell.obsB0, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have hLP0 : ∀ p q : Fin 2 × Fin 2,
      (bellPartitionReal * P0) p q = if q = (0, 0) then bellPartitionReal p (0, 0) else 0 := by
    intro p q
    rw [Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
    · by_cases hq : q = (0, 0) <;> simp [P0, hq]
    · intro x _ hx; simp [P0, hx]
    · intro h0; exact absurd (Finset.mem_univ (0, 0)) h0
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hR : (bellPartitionReal * P0 * bellPartitionRealᵀ) (a₁, b₁) (a₂, b₂) =
      if a₁ = b₁ ∧ a₂ = b₂ then (1 / 2 : ℝ) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
    · simp only [hLP0, ↓reduceIte, transpose_apply, hcol]
      by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2, hsq]
    · intro x _ hx; simp [hLP0, hx]
    · intro h0; exact absurd (Finset.mem_univ (0, 0)) h0
  rw [hρW_map, Matrix.map_apply, hR]
  split_ifs <;> simp

/-- **Explicit `2 × 2` Entangling Boundary Witness**:
starting from the pure product state `ρ₀ = |0⟩⟨0| ⊗ₖ |0⟩⟨0|`, conjugating by `bellPartition`
1. drops the agent's reduced purity across the `Fin 2 × Fin 2` cut from `1` (pure) to `1/2`
   (maximally mixed),
2. yields an entangled state that is **not** a product `ρ_A.kronecker ρ_E` for *any* (even mixed)
   `ρ_A, ρ_E : DensityOp (Fin 2)`, and yet
3. preserves **every** multi-step internal observation stream probability `streamProb` at every
   horizon `h : List α` for every global unitary `U` and agent instrument `instA`. -/
theorem entangling_boundary_witness :
    let ρ₀ : DensityOp (Fin 2 × Fin 2) :=
      (DensityOp.basisState 0).kronecker (DensityOp.basisState 0)
    let ρW : DensityOp (Fin 2 × Fin 2) :=
      ρ₀.conjUnitary bellPartition.W bellPartition.isUnitary
    purity ρ₀.partialTraceRight = 1 ∧
      purity ρW.partialTraceRight = 1 / 2 ∧
      (¬ ∃ ρA ρE : DensityOp (Fin 2), ρW = ρA.kronecker ρE) ∧
      ∀ (α : Type) [Fintype α] (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hU : U * Uᴴ = 1)
        (instA : SelectiveInstrument (Fin 2) α) (h : List α),
        streamProb ρW (transformGlobalAgentInstrument bellPartition U hU instA) h =
          streamProb ρ₀ (globalAgentInstrument U hU instA) h := by
  intro ρ₀ ρW
  refine ⟨?_, ?_, ?_, fun α _ U hU instA h =>
    no_self_evidence_quantum bellPartition ρ₀ U hU instA h⟩
  · rw [partialTraceRight_kronecker]
    exact purity_pureState _ _
  · have hpt : ∀ i j : Fin 2, ρW.partialTraceRight.mat i j = if i = j then (1 / 2 : ℂ) else 0 := by
      intro i j
      dsimp only [ρW, ρ₀, DensityOp.partialTraceRight, partialTraceRight]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, rhoW_bell_entry]
    simp [purity, Matrix.trace, Matrix.mul_apply, hpt]
  · rintro ⟨ρA, ρE, hprod⟩
    have hentry : ∀ a₁ b₁ a₂ b₂ : Fin 2,
        ρW.mat (a₁, b₁) (a₂, b₂) = if a₁ = b₁ ∧ a₂ = b₂ then (1 / 2 : ℂ) else 0 :=
      rhoW_bell_entry
    have h00_11 := congrArg (fun D : DensityOp (Fin 2 × Fin 2) => D.mat (0, 0) (1, 1)) hprod
    have h11_00 := congrArg (fun D : DensityOp (Fin 2 × Fin 2) => D.mat (1, 1) (0, 0)) hprod
    have h01_10 := congrArg (fun D : DensityOp (Fin 2 × Fin 2) => D.mat (0, 1) (1, 0)) hprod
    simp only [hentry, Fin.isValue, one_ne_zero, and_self, and_false, ↓reduceIte,
      DensityOp.kronecker, Matrix.kronecker_apply] at h00_11 h11_00 h01_10
    have hdet : (ρA.mat 0 1 * ρE.mat 0 1) * (ρA.mat 1 0 * ρE.mat 1 0) =
        (ρA.mat 0 1 * ρE.mat 1 0) * (ρA.mat 1 0 * ρE.mat 0 1) := by ring
    rw [← h00_11, ← h11_00, ← h01_10, zero_mul] at hdet
    norm_num at hdet

/-- **Negative / Sharpness Test (`boundary_mismatch_distinguishable`)**: if the global state is
rotated by `bellPartition.W` *without* rotating the agent's boundary POVM (`|0⟩⟨0| ⊗ I`), the
single-step Born probability drops from `1` to `1 / 2`. -/
theorem boundary_mismatch_distinguishable :
    let ρ₀ : DensityOp (Fin 2 × Fin 2) :=
      (DensityOp.basisState 0).kronecker (DensityOp.basisState 0)
    let ρW : DensityOp (Fin 2 × Fin 2) :=
      ρ₀.conjUnitary bellPartition.W bellPartition.isUnitary
    let E : POVM (Fin 2) (Fin 2) := POVM.computationalBasis
    bornProb ρ₀ (E.liftLeft (Fin 2)) 0 = 1 ∧
      bornProb ρW (E.liftLeft (Fin 2)) 0 = 1 / 2 ∧
      bornProb ρW (E.liftLeft (Fin 2)) 0 ≠ bornProb ρ₀ (E.liftLeft (Fin 2)) 0 := by
  intro ρ₀ ρW E
  have h1 : bornProb ρ₀ (E.liftLeft (Fin 2)) 0 = 1 := by
    rw [bornProb_liftLeft_eq_partialTraceRight, partialTraceRight_kronecker]
    simp [bornProb, E, POVM.computationalBasis, Matrix.trace, Matrix.mul_apply,
      DensityOp.basisState_mat_apply, Matrix.diagonal_apply]
  have h2 : bornProb ρW (E.liftLeft (Fin 2)) 0 = 1 / 2 := by
    rw [bornProb_liftLeft_eq_partialTraceRight]
    have hpt : ∀ i j : Fin 2, ρW.partialTraceRight.mat i j = if i = j then (1 / 2 : ℂ) else 0 := by
      intro i j
      dsimp only [ρW, ρ₀, DensityOp.partialTraceRight, partialTraceRight]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, rhoW_bell_entry]
    simp [bornProb, E, POVM.computationalBasis, Matrix.trace, Matrix.mul_apply,
      Matrix.diagonal_apply, hpt]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end EntanglingWitness

/-! ### Stinespring Bulk Isometries & Pure-vs-Mixed Cosmos with Fixed Agent -/

section BulkIsometryAndHorizon

variable {m k₁ k₂ k_far α : Type*} [Fintype m] [DecidableEq m]
  [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
  [Fintype k_far] [DecidableEq k_far] [Fintype α]

omit [Fintype k₁] [DecidableEq k₂] in
/-- Lifting a bulk isometry `V : Matrix k₂ k₁ ℂ` (`Vᴴ * V = 1`) trivially on the agent space `m`
yields a global isometry `1_m ⊗ₖ V` (`(1_m ⊗ₖ V)ᴴ * (1_m ⊗ₖ V) = 1`). -/
lemma kronecker_one_left_isometry {V : Matrix k₂ k₁ ℂ} (hV : Vᴴ * V = 1) :
    ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, hV,
    one_kronecker_one]

/-- Any un-rotated local agent operator `K ⊗ₖ 1` commutes past a bulk map `1_m ⊗ₖ V` across
different bulk dimensions `k₁, k₂`. -/
lemma kronecker_local_comm_bulk (K : Matrix m m ℂ) (V : Matrix k₂ k₁ ℂ) :
    (K ⊗ₖ (1 : Matrix k₂ k₂ ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ V) =
      ((1 : Matrix m m ℂ) ⊗ₖ V) * (K ⊗ₖ (1 : Matrix k₁ k₁ ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

omit [DecidableEq k₂] in
/-- Partial trace over the bulk is invariant under any bulk isometry `V : Matrix k₂ k₁ ℂ`
(`Vᴴ * V = 1`). -/
theorem partialTraceRight_bulk_isometry {V : Matrix k₂ k₁ ℂ} (hV : Vᴴ * V = 1)
    (M : Matrix (m × k₁) (m × k₁) ℂ) :
    partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ V) * M * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ) =
      partialTraceRight M := by
  have hmulL : ∀ (i : m) (e₂ : k₂) (q : m × k₁),
      (((1 : Matrix m m ℂ) ⊗ₖ V) * M) (i, e₂) q = ∑ b : k₁, V e₂ b * M (i, b) q := by
    intro i e₂ q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hentry : ∀ (i j : m) (e₂ : k₂),
      (((1 : Matrix m m ℂ) ⊗ₖ V) * M * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ) (i, e₂) (j, e₂) =
        ∑ b : k₁, ∑ b' : k₁, M (i, b) (j, b') * (Vᴴ b' e₂ * V e₂ b) := by
    intro i j e₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [hmulL, conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte,
        one_mul, RCLike.star_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      ring
    · intro a' _ haj
      simp [conjTranspose_apply, Ne.symm haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  ext i j
  simp only [partialTraceRight, hentry]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hVV : ∀ b b' : k₁, ∑ e₂ : k₂, Vᴴ b' e₂ * V e₂ b = (1 : Matrix k₁ k₁ ℂ) b' b := by
    intro b b'
    rw [← hV, Matrix.mul_apply]
  simp_rw [hVV]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb

omit [DecidableEq k₂] in
/-- Bulk-isometry intertwining of reduced agent dynamics: if `(1_m ⊗ₖ V) * U₁ = U₂ * (1_m ⊗ₖ V)`
for an isometry `V`, then `U₂` and `U₁` induce the exact same reduced agent state `partialTraceRight`. -/
theorem partialTraceRight_intertwine_bulk_isometry {V : Matrix k₂ k₁ ℂ} (hV : Vᴴ * V = 1)
    {U₁ : Matrix (m × k₁) (m × k₁) ℂ} {U₂ : Matrix (m × k₂) (m × k₂) ℂ}
    (hintertwine : ((1 : Matrix m m ℂ) ⊗ₖ V) * U₁ = U₂ * ((1 : Matrix m m ℂ) ⊗ₖ V))
    (M : Matrix (m × k₁) (m × k₁) ℂ) :
    partialTraceRight
      (U₂ * (((1 : Matrix m m ℂ) ⊗ₖ V) * M * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ) * U₂ᴴ) =
      partialTraceRight (U₁ * M * U₁ᴴ) := by
  set IV : Matrix (m × k₂) (m × k₁) ℂ := (1 : Matrix m m ℂ) ⊗ₖ V
  have hadj : IVᴴ * U₂ᴴ = U₁ᴴ * IVᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose hintertwine.symm
  have hconj : U₂ * (IV * M * IVᴴ) * U₂ᴴ = IV * (U₁ * M * U₁ᴴ) * IVᴴ := by
    calc U₂ * (IV * M * IVᴴ) * U₂ᴴ
        = (U₂ * IV) * M * (IVᴴ * U₂ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (IV * U₁) * M * (U₁ᴴ * IVᴴ) := by rw [← hintertwine, hadj]
      _ = IV * (U₁ * M * U₁ᴴ) * IVᴴ := by simp only [Matrix.mul_assoc]
  rw [hconj, partialTraceRight_bulk_isometry hV]

private lemma rect_mul_sum {ι l p q : Type*} [Fintype p] (s : Finset ι)
    (A : Matrix l p ℂ) (f : ι → Matrix p q ℂ) :
    A * ∑ j ∈ s, f j = ∑ j ∈ s, A * f j := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma rect_sum_mul {ι l p q : Type*} [Fintype p] (s : Finset ι)
    (f : ι → Matrix l p ℂ) (B : Matrix p q ℂ) :
    (∑ j ∈ s, f j) * B = ∑ j ∈ s, f j * B := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- One-step intertwining of `globalAgentInstrument` under a bulk isometry `V : Matrix k₂ k₁ ℂ`
with the **exact same un-rotated** local agent instrument `instA`. -/
theorem applyMat_bulk_isometry {V : Matrix k₂ k₁ ℂ}
    {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1)
    {U₂ : Matrix (m × k₂) (m × k₂) ℂ} (hU₂ : U₂ * U₂ᴴ = 1)
    (hintertwine : ((1 : Matrix m m ℂ) ⊗ₖ V) * U₁ = U₂ * ((1 : Matrix m m ℂ) ⊗ₖ V))
    (instA : SelectiveInstrument m α) (M : Matrix (m × k₁) (m × k₁) ℂ) (a : α) :
    (globalAgentInstrument U₂ hU₂ instA).applyMat
      (((1 : Matrix m m ℂ) ⊗ₖ V) * M * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ) a =
      ((1 : Matrix m m ℂ) ⊗ₖ V) * (globalAgentInstrument U₁ hU₁ instA).applyMat M a *
        ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ := by
  set IV : Matrix (m × k₂) (m × k₁) ℂ := (1 : Matrix m m ℂ) ⊗ₖ V
  simp only [SelectiveInstrument.applyMat, rect_mul_sum, rect_sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  set K₂ := (globalAgentInstrument U₂ hU₂ instA).kraus a j
  set K₁ := (globalAgentInstrument U₁ hU₁ instA).kraus a j
  have hk : K₂ * IV = IV * K₁ := by
    calc K₂ * IV
        = (instA.kraus a j ⊗ₖ (1 : Matrix k₂ k₂ ℂ)) * (U₂ * IV) := by
            simp only [K₂, globalAgentInstrument, Matrix.mul_assoc]
      _ = ((instA.kraus a j ⊗ₖ (1 : Matrix k₂ k₂ ℂ)) * IV) * U₁ := by
            rw [← hintertwine, ← Matrix.mul_assoc]
      _ = (IV * (instA.kraus a j ⊗ₖ (1 : Matrix k₁ k₁ ℂ))) * U₁ := by
            rw [kronecker_local_comm_bulk]
      _ = IV * K₁ := by
            simp only [K₁, globalAgentInstrument, Matrix.mul_assoc]
  have hk_adj : IVᴴ * K₂ᴴ = K₁ᴴ * IVᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose hk
  calc K₂ * (IV * M * IVᴴ) * K₂ᴴ
      = (K₂ * IV) * M * (IVᴴ * K₂ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (IV * K₁) * M * (K₁ᴴ * IVᴴ) := by rw [hk, hk_adj]
    _ = IV * (K₁ * M * K₁ᴴ) * IVᴴ := by simp only [Matrix.mul_assoc]

theorem applyList_bulk_isometry {V : Matrix k₂ k₁ ℂ}
    {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1)
    {U₂ : Matrix (m × k₂) (m × k₂) ℂ} (hU₂ : U₂ * U₂ᴴ = 1)
    (hintertwine : ((1 : Matrix m m ℂ) ⊗ₖ V) * U₁ = U₂ * ((1 : Matrix m m ℂ) ⊗ₖ V))
    (instA : SelectiveInstrument m α) (M : Matrix (m × k₁) (m × k₁) ℂ) (h : List α) :
    (globalAgentInstrument U₂ hU₂ instA).applyList
      (((1 : Matrix m m ℂ) ⊗ₖ V) * M * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ) h =
      ((1 : Matrix m m ℂ) ⊗ₖ V) * (globalAgentInstrument U₁ hU₁ instA).applyList M h *
        ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ := by
  induction h generalizing M with
  | nil => rfl
  | cons a t ih =>
    simp only [SelectiveInstrument.applyList_cons, applyMat_bulk_isometry hU₁ hU₂ hintertwine, ih]

/-- **Stinespring / Bulk-Isometry Indistinguishability with Fixed Un-Rotated Agent Operators**:
if two external environments `(k₁, ρ₁, U₁)` and `(k₂, ρ₂, U₂)` of **potentially different Hilbert
space dimensions `k₁, k₂`** are intertwined by a bulk isometry `V : Matrix k₂ k₁ ℂ` (`Vᴴ * V = 1`),
then at **every** finite horizon `h : List α`, the multi-step stream semimeasures under the
**exact same un-rotated local agent instrument `instA : SelectiveInstrument m α`** coincide. -/
theorem fixed_agent_bulk_isometry_indistinguishability {V : Matrix k₂ k₁ ℂ} (hV : Vᴴ * V = 1)
    (ρ₁ : DensityOp (m × k₁)) (ρ₂ : DensityOp (m × k₂))
    {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1)
    {U₂ : Matrix (m × k₂) (m × k₂) ℂ} (hU₂ : U₂ * U₂ᴴ = 1)
    (hρ : ρ₂.mat = ((1 : Matrix m m ℂ) ⊗ₖ V) * ρ₁.mat * ((1 : Matrix m m ℂ) ⊗ₖ V)ᴴ)
    (hintertwine : ((1 : Matrix m m ℂ) ⊗ₖ V) * U₁ = U₂ * ((1 : Matrix m m ℂ) ⊗ₖ V))
    (instA : SelectiveInstrument m α) (h : List α) :
    streamProb ρ₂ (globalAgentInstrument U₂ hU₂ instA) h =
      streamProb ρ₁ (globalAgentInstrument U₁ hU₁ instA) h := by
  simp only [streamProb, streamProbReal, hρ, applyList_bulk_isometry hU₁ hU₂ hintertwine]
  set X := (globalAgentInstrument U₁ hU₁ instA).applyList ρ₁.mat h
  set IV : Matrix (m × k₂) (m × k₁) ℂ := (1 : Matrix m m ℂ) ⊗ₖ V
  have hIV : IVᴴ * IV = 1 := kronecker_one_left_isometry hV
  have htr : (IV * X * IVᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm (IV * X) IVᴴ, ← Matrix.mul_assoc, hIV, one_mul]
  rw [htr]

/-- Partial trace `Tr_{E_far}` over an inaccessible horizon factor `k_far` in `m × (k₁ × k_far)`. -/
def partialTraceFar (M : Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ) :
    Matrix (m × k₁) (m × k₁) ℂ :=
  fun p q => ∑ f : k_far, M (p.1, (p.2, f)) (q.1, (q.2, f))

omit [DecidableEq m] [DecidableEq k₁] [DecidableEq k_far] in
lemma trace_partialTraceFar (M : Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ) :
    (partialTraceFar M).trace = M.trace := by
  simp only [partialTraceFar, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]

/-- Extending an operator `A : Matrix (m × k₁) (m × k₁) ℂ` trivially (`A ⊗ₖ I_{k_far}`) across an
inaccessible horizon `k_far` on `m × (k₁ × k_far)`. -/
def liftHorizon (k_far : Type*) [DecidableEq k_far] (A : Matrix (m × k₁) (m × k₁) ℂ) :
    Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ :=
  fun p q => if p.2.2 = q.2.2 then A (p.1, p.2.1) (q.1, q.2.1) else 0

omit [Fintype m] [DecidableEq m] [Fintype k₁] [DecidableEq k₁] [Fintype k_far] in
/-- `liftHorizon k_far A` is `A ⊗ₖ 1` reindexed along `(m × k₁) × k_far ≃ m × (k₁ × k_far)`. -/
lemma liftHorizon_eq_submatrix_kronecker (A : Matrix (m × k₁) (m × k₁) ℂ) :
    liftHorizon k_far A =
      (A ⊗ₖ (1 : Matrix k_far k_far ℂ)).submatrix
        (Equiv.prodAssoc m k₁ k_far).symm (Equiv.prodAssoc m k₁ k_far).symm := by
  ext ⟨a₁, e₁, f₁⟩ ⟨a₂, e₂, f₂⟩
  by_cases hf : f₁ = f₂ <;> simp [liftHorizon, hf]

omit [DecidableEq m] [DecidableEq k₁] in
lemma liftHorizon_mul (A B : Matrix (m × k₁) (m × k₁) ℂ) :
    liftHorizon k_far A * liftHorizon k_far B = liftHorizon k_far (A * B) := by
  ext ⟨a₁, e₁, f₁⟩ ⟨a₂, e₂, f₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (a' : m) (e' : k₁),
      ∑ f' : k_far, liftHorizon k_far A (a₁, (e₁, f₁)) (a', (e', f')) *
          liftHorizon k_far B (a', (e', f')) (a₂, (e₂, f₂)) =
        if f₁ = f₂ then A (a₁, e₁) (a', e') * B (a', e') (a₂, e₂) else 0 := by
    intro a' e'
    rw [Finset.sum_eq_single f₁]
    · by_cases hf : f₁ = f₂ <;> simp [liftHorizon, hf]
    · intro f' _ hf'; simp [liftHorizon, Ne.symm hf']
    · intro hf₁; exact absurd (Finset.mem_univ f₁) hf₁
  simp_rw [hinner]
  by_cases hf : f₁ = f₂
  · simp [liftHorizon, hf, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [liftHorizon, hf]

omit [Fintype m] [DecidableEq m] [Fintype k₁] [DecidableEq k₁] [Fintype k_far] in
lemma liftHorizon_conjTranspose (A : Matrix (m × k₁) (m × k₁) ℂ) :
    (liftHorizon k_far A)ᴴ = liftHorizon k_far Aᴴ := by
  ext ⟨a₁, e₁, f₁⟩ ⟨a₂, e₂, f₂⟩
  by_cases hf : f₁ = f₂ <;> simp [liftHorizon, conjTranspose_apply, hf, eq_comm]

omit [Fintype m] [Fintype k₁] [Fintype k_far] in
lemma liftHorizon_one :
    liftHorizon k_far (1 : Matrix (m × k₁) (m × k₁) ℂ) = 1 := by
  ext ⟨a₁, e₁, f₁⟩ ⟨a₂, e₂, f₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases he : e₁ = e₂ <;> by_cases hf : f₁ = f₂ <;>
    simp [liftHorizon, Matrix.one_apply, Prod.ext_iff, ha, he, hf]

lemma liftHorizon_unitary {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1) :
    liftHorizon k_far U₁ * (liftHorizon k_far U₁)ᴴ = 1 := by
  rw [liftHorizon_conjTranspose, liftHorizon_mul, hU₁, liftHorizon_one]

omit [Fintype m] [DecidableEq m] [Fintype k₁] [Fintype k_far] in
lemma liftHorizon_kronecker_local (K : Matrix m m ℂ) :
    K ⊗ₖ (1 : Matrix (k₁ × k_far) (k₁ × k_far) ℂ) =
      liftHorizon k_far (K ⊗ₖ (1 : Matrix k₁ k₁ ℂ)) := by
  ext ⟨a₁, e₁, f₁⟩ ⟨a₂, e₂, f₂⟩
  by_cases he : e₁ = e₂ <;> by_cases hf : f₁ = f₂ <;>
    simp [liftHorizon, Prod.ext_iff, he, hf]

omit [DecidableEq m] [DecidableEq k₁] in
lemma partialTraceFar_conj_liftHorizon (A : Matrix (m × k₁) (m × k₁) ℂ)
    (M : Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ) :
    partialTraceFar (liftHorizon k_far A * M * (liftHorizon k_far A)ᴴ) =
      A * partialTraceFar M * Aᴴ := by
  have hL : ∀ (a₁ : m) (e₁ : k₁) (f : k_far) (q : m × (k₁ × k_far)),
      (liftHorizon k_far A * M) (a₁, (e₁, f)) q =
        ∑ x : m × k₁, A (a₁, e₁) x * M (x.1, (x.2, f)) q := by
    intro a₁ e₁ f q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hf_col : ∀ (a' : m) (e' : k₁),
        ∑ f' : k_far, liftHorizon k_far A (a₁, (e₁, f)) (a', (e', f')) * M (a', (e', f')) q =
          A (a₁, e₁) (a', e') * M (a', (e', f)) q := by
      intro a' e'
      rw [Finset.sum_eq_single f]
      · simp [liftHorizon]
      · intro f' _ hf'; simp [liftHorizon, Ne.symm hf']
      · intro hf; exact absurd (Finset.mem_univ f) hf
    simp_rw [hf_col]
  have hentry : ∀ (p q : m × k₁) (f : k_far),
      (liftHorizon k_far A * M * (liftHorizon k_far A)ᴴ) (p.1, (p.2, f)) (q.1, (q.2, f)) =
        ∑ y : m × k₁, ∑ x : m × k₁, A p x * M (x.1, (x.2, f)) (y.1, (y.2, f)) * Aᴴ y q := by
    rintro ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ f
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hf_col : ∀ (a' : m) (e' : k₁),
        ∑ f' : k_far,
            (liftHorizon k_far A * M) (a₁, (e₁, f)) (a', (e', f')) *
              (liftHorizon k_far A)ᴴ (a', (e', f')) (a₂, (e₂, f)) =
          (liftHorizon k_far A * M) (a₁, (e₁, f)) (a', (e', f)) * Aᴴ (a', e') (a₂, e₂) := by
      intro a' e'
      rw [Finset.sum_eq_single f]
      · simp [liftHorizon, conjTranspose_apply]
      · intro f' _ hf'; simp [liftHorizon, conjTranspose_apply, Ne.symm hf']
      · intro hf; exact absurd (Finset.mem_univ f) hf
    simp_rw [hf_col, hL, Finset.sum_mul, Fintype.sum_prod_type]
  ext p q
  simp only [partialTraceFar, hentry]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [partialTraceFar, Finset.mul_sum, Finset.sum_mul]

theorem partialTraceFar_applyList {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1)
    (instA : SelectiveInstrument m α)
    (M : Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ) (h : List α) :
    partialTraceFar
      ((globalAgentInstrument (liftHorizon k_far U₁) (liftHorizon_unitary hU₁) instA).applyList
        M h) =
      (globalAgentInstrument U₁ hU₁ instA).applyList (partialTraceFar M) h := by
  have hstep : ∀ (N : Matrix (m × (k₁ × k_far)) (m × (k₁ × k_far)) ℂ) (a : α),
      partialTraceFar
        ((globalAgentInstrument (liftHorizon k_far U₁) (liftHorizon_unitary hU₁) instA).applyMat
          N a) =
        (globalAgentInstrument U₁ hU₁ instA).applyMat (partialTraceFar N) a := by
    intro N a
    ext p q
    simp only [partialTraceFar, SelectiveInstrument.applyMat, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : (globalAgentInstrument (liftHorizon k_far U₁) (liftHorizon_unitary hU₁) instA).kraus
        a j = liftHorizon k_far ((globalAgentInstrument U₁ hU₁ instA).kraus a j) := by
      simp only [globalAgentInstrument, liftHorizon_kronecker_local, liftHorizon_mul]
    rw [hk]
    exact congrFun (congrFun (partialTraceFar_conj_liftHorizon _ N) p) q
  induction h generalizing M with
  | nil => rfl
  | cons a t ih =>
    simp only [SelectiveInstrument.applyList_cons, ih, hstep]

/-- **Horizon Partial-Trace Indistinguishability**: if `ρ₂` on `m × (k₁ × k_far)` traces out over
`k_far` to `ρ₁` on `m × k₁` (`partialTraceFar ρ₂.mat = ρ₁.mat`), then for **every** unitary
agent-environment interaction `U₁` on `m × k₁`, **every** un-rotated local agent instrument `instA`,
and **every** finite horizon `h : List α`, `streamProb` is identical. -/
theorem horizon_partialTrace_indistinguishability
    (ρ₁ : DensityOp (m × k₁)) (ρ₂ : DensityOp (m × (k₁ × k_far)))
    (hρ : partialTraceFar ρ₂.mat = ρ₁.mat)
    {U₁ : Matrix (m × k₁) (m × k₁) ℂ} (hU₁ : U₁ * U₁ᴴ = 1)
    (instA : SelectiveInstrument m α) (h : List α) :
    streamProb ρ₂
      (globalAgentInstrument (liftHorizon k_far U₁) (liftHorizon_unitary hU₁) instA) h =
      streamProb ρ₁ (globalAgentInstrument U₁ hU₁ instA) h := by
  simp only [streamProb, streamProbReal]
  rw [← trace_partialTraceFar, partialTraceFar_applyList hU₁ instA ρ₂.mat h, hρ]

/-- Maximally mixed single-qubit state `I₂ / 2 = (1/2)|0⟩⟨0| + (1/2)|1⟩⟨1|`. -/
noncomputable def maximallyMixedQubit : DensityOp (Fin 2) :=
  DensityOp.mix (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (DensityOp.basisState 0) (DensityOp.basisState 1)

/-- **World 1 (`k₁ = Fin 2`, mixed classical bulk)**: `ρ₁ = |0⟩⟨0|_A ⊗ (I₂ / 2)_E`, a zero-entanglement
classical 50-50 coin register in `E` (`purity = 1/2`). -/
noncomputable def mixedCosmosState : DensityOp (Fin 2 × Fin 2) :=
  (DensityOp.basisState 0).kronecker maximallyMixedQubit

/-- Amplitude vector of **World 2 (`k₂ = Fin 2 × Fin 2`, pure entangled bulk)**:
`|0⟩_A ⊗ |Φ⁺⟩_{E_near × E_far}`. -/
noncomputable def pureCosmosVec : Fin 2 × (Fin 2 × Fin 2) → ℂ
  | (0, (0, 0)) => (1 / Real.sqrt 2 : ℝ)
  | (0, (1, 1)) => (1 / Real.sqrt 2 : ℝ)
  | _ => 0

lemma pureCosmosVec_norm :
    ∑ x : Fin 2 × (Fin 2 × Fin 2), Complex.normSq (pureCosmosVec x) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, pureCosmosVec, Complex.normSq_ofReal,
    Complex.normSq_zero, add_zero, zero_add]
  field_simp
  linarith

/-- **World 2 (`k₂ = Fin 2 × Fin 2`, globally PURE entangled cosmos of bulk dimension `4 ≠ 2`)**:
`|0⟩⟨0|_A ⊗ |Φ⁺⟩⟨Φ⁺|_{E_near × E_far}` (`purity = 1`). -/
noncomputable def pureCosmosState : DensityOp (Fin 2 × (Fin 2 × Fin 2)) :=
  DensityOp.pureState pureCosmosVec pureCosmosVec_norm

/-- Environment-to-agent CNOT gate `|a, e⟩ ↦ |a + e, e⟩` flipping the agent qubit from the
environment register `e`. -/
def cnotEnvToAgent : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 + q.2 ∧ p.2 = q.2 then 1 else 0

lemma cnotEnvToAgent_unitary : cnotEnvToAgent * cnotEnvToAgentᴴ = 1 := by
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [cnotEnvToAgent, conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- Un-rotated computational-basis Lüders instrument `K_a = |a⟩⟨a|` on the agent qubit `Fin 2`. -/
noncomputable def qubitZInstrument : SelectiveInstrument (Fin 2) (Fin 2) where
  krausRank := 1
  kraus a _ := Matrix.diagonal fun i => if i = a then 1 else 0
  posSemidef_defect := by
    have hzero : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ∑ a : Fin 2, ∑ _j : Fin 1,
          (Matrix.diagonal fun i : Fin 2 => if i = a then (1 : ℂ) else 0)ᴴ *
            (Matrix.diagonal fun i : Fin 2 => if i = a then (1 : ℂ) else 0) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
    rw [hzero]
    exact PosSemidef.zero

lemma partialTraceFar_pureCosmosState :
    partialTraceFar pureCosmosState.mat = mixedCosmosState.mat := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [partialTraceFar, pureCosmosState, DensityOp.pureState, vecMulVec_apply, pureCosmosVec,
      mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
      DensityOp.basisState_mat_apply, Fin.sum_univ_two, Complex.real_smul, hsq]

private lemma applyMat_cnotEnv_qubitZ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a : Fin 2) (p q : Fin 2 × Fin 2) :
    (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument).applyMat
      M a p q =
      if p.1 = a ∧ q.1 = a then M (a + p.2, p.2) (a + q.2, q.2) else 0 := by
  dsimp only [SelectiveInstrument.applyMat, globalAgentInstrument, qubitZInstrument]
  rw [Matrix.sum_apply, Fin.sum_univ_one]
  rcases p with ⟨a₁, e₁⟩
  rcases q with ⟨a₂, e₂⟩
  fin_cases a <;> fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [cnotEnvToAgent, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.diagonal_apply, conjTranspose_apply]

private lemma streamProb_mixedCosmos_two (a b : Fin 2) :
    streamProb mixedCosmosState
      (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [a, b] =
      if b = 0 then 1 / 2 else 0 := by
  have hr : streamProbReal mixedCosmosState
      (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [a, b] =
      if b = 0 then 1 / 2 else 0 := by
    fin_cases a <;> fin_cases b <;>
      (simp only [streamProbReal, SelectiveInstrument.applyList_cons,
        SelectiveInstrument.applyList_nil, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, applyMat_cnotEnv_qubitZ,
        mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
        DensityOp.basisState_mat_apply, Matrix.kronecker_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, Fin.isValue, one_ne_zero];
       norm_num)
  rw [streamProb, hr]
  fin_cases b <;> simp

/-- **Classical Mixture vs. Pure Entangled Cosmos Witness (`mixed_vs_pure_cosmos_indistinguishable`)**:
1. World 1 (`mixedCosmosState`, bulk `Fin 2` of dimension `2`) is a globally mixed classical
   mixture with `purity = 1/2`;
2. World 2 (`pureCosmosState`, bulk `Fin 2 × Fin 2` of dimension `4 ≠ 2`) is a globally **pure**
   entangled quantum state (`purity = 1`) across an inaccessible horizon `E_far`;
3. For **every** unitary agent-environment interaction `U₁` on `Fin 2 × Fin 2` (in particular both
   `cnot` and `cnotEnvToAgent`), **every** fixed, un-rotated local agent instrument `instA`, and
   **every** finite horizon `h : List α`, World 1 and World 2 generate the **exact same multi-step
   observation stream `streamProb`**;
4. Under `cnotEnvToAgent` and `qubitZInstrument`, the shared stream exhibits genuine multi-step
   temporal memory (`P([0, 0]) = 1/2`, `P([0, 1]) = 0`, `P([1, 0]) = 1/2`). -/
theorem mixed_vs_pure_cosmos_indistinguishable :
    purity mixedCosmosState = 1 / 2 ∧
      purity pureCosmosState = 1 ∧
      Fintype.card (Fin 2) ≠ Fintype.card (Fin 2 × Fin 2) ∧
      (∀ (α : Type) [Fintype α] (U₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (hU₁ : U₁ * U₁ᴴ = 1) (instA : SelectiveInstrument (Fin 2) α) (h : List α),
        streamProb pureCosmosState
          (globalAgentInstrument (liftHorizon (Fin 2) U₁) (liftHorizon_unitary hU₁) instA) h =
          streamProb mixedCosmosState (globalAgentInstrument U₁ hU₁ instA) h) ∧
      streamProb pureCosmosState
        (globalAgentInstrument (liftHorizon (Fin 2) cnotEnvToAgent)
          (liftHorizon_unitary cnotEnvToAgent_unitary) qubitZInstrument) [0, 0] = 1 / 2 ∧
      streamProb pureCosmosState
        (globalAgentInstrument (liftHorizon (Fin 2) cnotEnvToAgent)
          (liftHorizon_unitary cnotEnvToAgent_unitary) qubitZInstrument) [0, 1] = 0 ∧
      streamProb pureCosmosState
        (globalAgentInstrument (liftHorizon (Fin 2) cnotEnvToAgent)
          (liftHorizon_unitary cnotEnvToAgent_unitary) qubitZInstrument) [1, 0] = 1 / 2 := by
  have hp1 : purity mixedCosmosState = 1 / 2 := by
    simp only [purity, mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, Matrix.add_apply, Matrix.smul_apply, DensityOp.basisState_mat_apply,
      Complex.real_smul]
    norm_num
  have hp2 : purity pureCosmosState = 1 := purity_pureState pureCosmosVec pureCosmosVec_norm
  have hcard : Fintype.card (Fin 2) ≠ Fintype.card (Fin 2 × Fin 2) := by simp
  have hind : ∀ (α : Type) [Fintype α] (U₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hU₁ : U₁ * U₁ᴴ = 1) (instA : SelectiveInstrument (Fin 2) α) (h : List α),
      streamProb pureCosmosState
        (globalAgentInstrument (liftHorizon (Fin 2) U₁) (liftHorizon_unitary hU₁) instA) h =
        streamProb mixedCosmosState (globalAgentInstrument U₁ hU₁ instA) h :=
    fun α _ U₁ hU₁ instA h =>
      horizon_partialTrace_indistinguishability mixedCosmosState pureCosmosState
        partialTraceFar_pureCosmosState hU₁ instA h
  refine ⟨hp1, hp2, hcard, hind, ?_, ?_, ?_⟩
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [0, 0]]
    simp [streamProb_mixedCosmos_two]
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [0, 1]]
    simp [streamProb_mixedCosmos_two]
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [1, 0]]
    simp [streamProb_mixedCosmos_two]

end BulkIsometryAndHorizon

end SOA.Quantum

#print axioms SOA.Quantum.bornProb_liftLeft_eq_partialTraceRight
#print axioms SOA.Quantum.no_self_evidence_quantum
#print axioms SOA.Quantum.no_self_evidence_bornProb
#print axioms SOA.Quantum.entangling_boundary_witness
#print axioms SOA.Quantum.boundary_mismatch_distinguishable
#print axioms SOA.Quantum.partialTraceRight_intertwine_bulk_isometry
#print axioms SOA.Quantum.fixed_agent_bulk_isometry_indistinguishability
#print axioms SOA.Quantum.horizon_partialTrace_indistinguishability
#print axioms SOA.Quantum.mixed_vs_pure_cosmos_indistinguishable
