import SOA.Quantum.Instrument
import SOA.Solomonoff.Pinsker

/-!
# Quantum Reference Frames (*No Self-Evidence*), Active-Inference Markov Blankets, and Müller's Loophole

Three bridges between observer-state / active-inference partitions and quantum/nonlocal operational
statistics:

1. **Quantum Reference Frames, Stinespring Bulk Isometries & *There Is No Self-Evidence***
   (Sandved-Smith, Fields, Doctor, Laukkonen & Hohwy 2026, PsyArXiv `m78z2`):
   * `TensorPartition m k`: a global unitary `W : Matrix (m × k) (m × k) ℂ` (`W * Wᴴ = 1`)
     re-identifying the global Hilbert space with an `Agent (m) ⊗ Environment (k)` factorization.
   * **`no_self_evidence_quantum`** and **`entangling_boundary_witness`**: co-rotating `(ρ, U, instA)`
     by any global unitary `W` preserves `streamProb` at every horizon `h : List α` even when `W`
     turns a pure product state (`purity = 1`) into a maximally entangled Bell state (`purity = 1/2`),
     paired with `boundary_mismatch_distinguishable`.
   * **`fixed_agent_bulk_isometry_indistinguishability`**: with the agent's local Hilbert space `m`
     and local Kraus instrument `instA` held **strictly fixed and un-rotated**, any two external
     environments `(k₁, ρ₁, U₁)` and `(k₂, ρ₂, U₂)` of **potentially different dimensions**
     intertwined by a bulk Stinespring isometry `V : Matrix k₂ k₁ ℂ` (`Vᴴ * V = 1`) induce the
     **exact same multi-step stream semimeasure `streamProb`** at every finite horizon `h : List α`.
   * **`horizon_partialTrace_indistinguishability`** and **`mixed_vs_pure_cosmos_indistinguishable`**:
     partial trace over an inaccessible bulk horizon `k_far` intertwines `applyList` at every step,
     so a `2`-dimensional mixed classical environment `|0⟩⟨0|_A ⊗ (I₂/2)_E` (`purity = 1/2`) and a
     `4`-dimensional globally **pure** entangled cosmos `|0⟩⟨0|_A ⊗ |Φ⁺⟩⟨Φ⁺|_{E_near × E_far}`
     (`purity = 1`, `card (Fin 2) ≠ card (Fin 2 × Fin 2)`) yield **identical multi-step observation
     streams** under the **exact same un-rotated local agent instrument `instA`**.

2. **Dynamical Markov Blankets and Variational Free Energy (Active Inference)**:
   * Static `IsMarkovBlanket` screening (`posteriorExt_eq_blanketPosterior_of_markovBlanket`,
     `posteriorExt_indep_internal`, `markovChainBlanket`, `leakingBlanket`).
   * **`DynamicalBlanket`** (`dynamicalBlanket_isJointDist`, **`dynamicalBlanket_isMarkovBlanket`**,
     **`dynamicalBlanket_sensory_indistinguishability`**): discrete-time coupled `(Ext, Sens, Act,
     IntSt)` active-inference process proving inductive Markov-blanket screening at **every** horizon
     `T : ℕ`, plus exact invariance of `(Sens, Act, IntSt)` trajectory distributions whenever one
     external world `(Ext₁, envInit₁, envStep₁)` is replaced by another `(Ext₂, envInit₂, envStep₂)`
     sharing causal sensory marginals `P(s_{0..T} ‖ a_{0..T-1})`.
   * **Variational Free Energy (`variationalFreeEnergy`, Friston 2010 / Da Costa et al. 2020)**:
     exact decomposition **`variationalFreeEnergy_eq_klDiv_add_surprisal`**
     (`F(q, s) = D_KL(q ‖ P(· | s)) + (-ln P(s))`), evidence upper bound
     **`surprisal_le_variationalFreeEnergy`**, and exact variational recognition
     **`variationalFreeEnergy_eq_surprisal_iff`** (`F(q, s) = -ln P(s) ↔ q = bayesPosterior P s`).

3. **Müller (2020), §7 Lemmas 7.4 & 7.5 and Appendix Lemma A.2**:
   * **`cosmological_detection_loophole`** (Lemma 7.4): Müller's explicit 4-state classical local
     model `{+∅++, ∅++-, ∅--+, -∅--}` with observer state-reset / forgetting (`none = '∅'`), whose
     post-selected remembered correlations equal `SOA.Bell.prBox` (`chsh = 4 > 2√2`).
   * **`noSignalling_of_empty_indep`** (Lemma 7.5 & Appendix Lemma A.2): conditional independence
     `∅ ⊥ b | x, y` of observer reset from Bob's outcome implies two-way `SOA.Bell.NoSignalling` of
     the post-selected table, while dropping `EmptyIndep` allows classical local models to signal
     under post-selection (`exists_extLocal_signalling_postSelect`).

## References

* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann (1988), §3.2.
* K. Friston, *The free-energy principle: a unified brain theory?*, Nat. Rev. Neurosci. 11 (2010)
  127–138; L. Da Costa et al., *Active inference on discrete state-spaces*, J. Math. Psychol. 99
  (2020) 102447.
* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020), arXiv:1712.01826, §7 (Lemmas 7.4, 7.5) and Appendix Lemma A.2.
-/

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker ENNReal

/-! ### 1. Quantum Reference Frames and *There Is No Self-Evidence* (`m78z2`) -/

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

/-- Single-qubit Hadamard unitary `H = (Z + X)/√2` (`SOA.Bell.obsB0` lifted to `ℂ`). -/
noncomputable def hadamardQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  SOA.Bell.obsB0.map Complex.ofRealHom

lemma hadamardQubit_conjTranspose : hadamardQubitᴴ = hadamardQubit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardQubit, SOA.Bell.obsB0]

lemma hadamardQubit_unitary : hadamardQubit * hadamardQubitᴴ = 1 := by
  rw [hadamardQubit_conjTranspose, hadamardQubit, ← Matrix.map_mul, SOA.Bell.obsB0_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Real two-qubit CNOT matrix `|a, b⟩ ↦ |a, b ⊕ a⟩`. -/
def cnotTwoQubitReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- Complex two-qubit CNOT gate `|a, b⟩ ↦ |a, b ⊕ a⟩` on `Fin 2 × Fin 2`. -/
def cnotTwoQubit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cnotTwoQubitReal.map Complex.ofRealHom

lemma cnotTwoQubit_conjTranspose : cnotTwoQubitᴴ = cnotTwoQubit := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [cnotTwoQubit, cnotTwoQubitReal]

lemma cnotTwoQubit_unitary : cnotTwoQubit * cnotTwoQubitᴴ = 1 := by
  rw [cnotTwoQubit_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [cnotTwoQubit, cnotTwoQubitReal, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Real Bell boundary orthogonal matrix `CNOT ∘ (H ⊗ I)`. -/
noncomputable def bellPartitionReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  cnotTwoQubitReal * (SOA.Bell.obsB0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Entangling Bell boundary unitary `W = CNOT ∘ (H ⊗ I)` on `Fin 2 × Fin 2`, mapping the product
state `|00⟩` to the maximally entangled Bell pair `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bellPartition : TensorPartition (Fin 2) (Fin 2) where
  W := cnotTwoQubit * (hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  isUnitary := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    have h1 : (hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (hadamardQubitᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [← mul_kronecker_mul, hadamardQubit_unitary, one_mul, one_kronecker_one]
    calc cnotTwoQubit * (hadamardQubit ⊗ₖ 1) * ((hadamardQubitᴴ ⊗ₖ 1) * cnotTwoQubitᴴ)
        = cnotTwoQubit * ((hadamardQubit ⊗ₖ 1) * (hadamardQubitᴴ ⊗ₖ 1)) * cnotTwoQubitᴴ := by
          noncomm_ring
      _ = 1 := by rw [h1, mul_one, cnotTwoQubit_unitary]

private lemma bellPartition_W_eq_map :
    bellPartition.W = bellPartitionReal.map Complex.ofRealHom := by
  have hk : hadamardQubit ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (SOA.Bell.obsB0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [hadamardQubit]
  change cnotTwoQubit * (hadamardQubit ⊗ₖ 1) = _
  rw [hk, cnotTwoQubit, ← Matrix.map_mul, bellPartitionReal]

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
    rw [bellPartition_W_eq_map]
    ext p q
    simp [conjTranspose_apply, transpose_apply]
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
      simp [bellPartitionReal, cnotTwoQubitReal, SOA.Bell.obsB0, Matrix.mul_apply,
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
   horizon `h : List α` for every global unitary `U` and agent instrument `instA`! -/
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

/-! #### Stinespring Bulk Isometries & Pure-vs-Mixed Cosmos with Fixed Agent -/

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
      simp [conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply, Ne.symm haj]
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
    simp [liftHorizon, Matrix.kronecker_apply, Matrix.one_apply, Prod.ext_iff, he, hf]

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
    exact (Fintype.sum_prod_type (fun x : m × k₁ => A (a₁, e₁) x * M (x.1, (x.2, f)) q)).symm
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
    simp_rw [hf_col, hL, Finset.sum_mul]
    exact (Fintype.sum_prod_type (fun y : m × k₁ =>
      ∑ x : m × k₁, A (a₁, e₁) x * M (x.1, (x.2, f)) (y.1, (y.2, f)) * Aᴴ y (a₂, e₂))).symm
  ext p q
  simp only [partialTraceFar, hentry]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]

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
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [hzero]
    exact PosSemidef.zero

lemma partialTraceFar_pureCosmosState :
    partialTraceFar pureCosmosState.mat = mixedCosmosState.mat := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext ⟨a₁, e₁⟩ ⟨a₂, e₂⟩
  fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [partialTraceFar, pureCosmosState, DensityOp.pureState, vecMulVec_apply, pureCosmosVec,
      mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
      DensityOp.basisState_mat_apply, Fin.sum_univ_two, Complex.real_smul, hsq] <;>
    norm_num

private lemma applyMat_cnotEnv_qubitZ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a : Fin 2) (p q : Fin 2 × Fin 2) :
    (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument).applyMat
      M a p q =
      if p.1 = a ∧ q.1 = a then M (a + p.2, p.2) (a + q.2, q.2) else 0 := by
  rw [SelectiveInstrument.applyMat]
  simp only [globalAgentInstrument, qubitZInstrument, Fin.sum_univ_one, Matrix.sum_apply,
    Finset.sum_singleton]
  rcases p with ⟨a₁, e₁⟩
  rcases q with ⟨a₂, e₂⟩
  fin_cases a <;> fin_cases a₁ <;> fin_cases e₁ <;> fin_cases a₂ <;> fin_cases e₂ <;>
    simp [cnotEnvToAgent, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.diagonal_apply, conjTranspose_apply]

/-- **Classical Mixture vs. Pure Entangled Cosmos Witness (`mixed_vs_pure_cosmos_indistinguishable`)**:
1. World 1 (`mixedCosmosState`, bulk `Fin 2` of dimension `2`) is a globally mixed classical
   mixture with `purity = 1/2`;
2. World 2 (`pureCosmosState`, bulk `Fin 2 × Fin 2` of dimension `4 ≠ 2`) is a globally **pure**
   entangled quantum state (`purity = 1`) across an inaccessible horizon `E_far`;
3. For **every** unitary agent-environment interaction `U₁` on `Fin 2 × Fin 2` (in particular both
   `cnotTwoQubit` and `cnotEnvToAgent`), **every** fixed, un-rotated local agent instrument
   `instA`, and **every** finite horizon `h : List α`, World 1 and World 2 generate the **exact
   same multi-step observation stream `streamProb`**;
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
  have hofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hmem00 : streamProb mixedCosmosState
      (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [0, 0] =
      1 / 2 := by
    have hr : streamProbReal mixedCosmosState
        (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [0, 0] =
        1 / 2 := by
      simp only [streamProbReal, SelectiveInstrument.applyList_cons,
        SelectiveInstrument.applyList_nil, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, applyMat_cnotEnv_qubitZ,
        mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
        DensityOp.basisState_mat_apply, Matrix.kronecker_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
      norm_num
    rw [streamProb, hr, hofReal_half]
  have hmem01 : streamProb mixedCosmosState
      (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [0, 1] = 0 := by
    have hr : streamProbReal mixedCosmosState
        (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [0, 1] = 0 := by
      simp only [streamProbReal, SelectiveInstrument.applyList_cons,
        SelectiveInstrument.applyList_nil, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, applyMat_cnotEnv_qubitZ,
        mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
        DensityOp.basisState_mat_apply, Matrix.kronecker_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
      norm_num
    rw [streamProb, hr, ENNReal.ofReal_zero]
  have hmem10 : streamProb mixedCosmosState
      (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [1, 0] =
      1 / 2 := by
    have hr : streamProbReal mixedCosmosState
        (globalAgentInstrument cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument) [1, 0] =
        1 / 2 := by
      simp only [streamProbReal, SelectiveInstrument.applyList_cons,
        SelectiveInstrument.applyList_nil, Matrix.trace, Matrix.diag_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, applyMat_cnotEnv_qubitZ,
        mixedCosmosState, maximallyMixedQubit, DensityOp.kronecker, DensityOp.mix,
        DensityOp.basisState_mat_apply, Matrix.kronecker_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
      norm_num
    rw [streamProb, hr, hofReal_half]
  refine ⟨hp1, hp2, hcard, hind, ?_, ?_, ?_⟩
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [0, 0], hmem00]
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [0, 1], hmem01]
  · rw [hind (Fin 2) cnotEnvToAgent cnotEnvToAgent_unitary qubitZInstrument [1, 0], hmem10]

end BulkIsometryAndHorizon

/-! ### 2. Classical Markov Blankets and Exact Bayesian Screening -/

section MarkovBlanket

variable {Ext Sens Act IntSt : Type*} [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]

/-- `P` is a joint probability distribution over `(External, Sensory, Active, Internal)` states
(or finite-horizon trajectories). -/
def IsJointDist (P : Ext → Sens → Act → IntSt → ℝ) : Prop :=
  (∀ e s a i, 0 ≤ P e s a i) ∧ ∑ e, ∑ s, ∑ a, ∑ i, P e s a i = 1

/-- Blanket marginal `P(s, a) = ∑_{e, i} P(e, s, a, i)`. -/
def blanketProb (P : Ext → Sens → Act → IntSt → ℝ) (s : Sens) (a : Act) : ℝ :=
  ∑ e, ∑ i, P e s a i

/-- External-blanket marginal `P(e, s, a) = ∑_i P(e, s, a, i)`. -/
def extBlanketProb (P : Ext → Sens → Act → IntSt → ℝ) (e : Ext) (s : Sens) (a : Act) : ℝ :=
  ∑ i, P e s a i

/-- Internal-blanket marginal `P(s, a, i) = ∑_e P(e, s, a, i)`. -/
def intBlanketProb (P : Ext → Sens → Act → IntSt → ℝ) (s : Sens) (a : Act) (i : IntSt) : ℝ :=
  ∑ e, P e s a i

/-- **Classical Markov Blanket (`IsMarkovBlanket P`)**: external and internal states are
conditionally independent given `(Sensory, Active)` blanket states:
`P(e, i | s, a) = P(e | s, a) · P(i | s, a)`, written multiplication-free as
`P(e, s, a, i) · P(s, a) = P(e, s, a) · P(s, a, i)`. -/
def IsMarkovBlanket (P : Ext → Sens → Act → IntSt → ℝ) : Prop :=
  ∀ e s a i, P e s a i * blanketProb P s a = extBlanketProb P e s a * intBlanketProb P s a i

/-- Conditional-probability form of `IsMarkovBlanket` whenever `P(s, a) ≠ 0`. -/
omit [Fintype Sens] [Fintype Act] in
theorem isMarkovBlanket_iff_cond (P : Ext → Sens → Act → IntSt → ℝ)
    (hpos : ∀ s a, blanketProb P s a ≠ 0) :
    IsMarkovBlanket P ↔
      ∀ e s a i, P e s a i / blanketProb P s a =
        (extBlanketProb P e s a / blanketProb P s a) *
          (intBlanketProb P s a i / blanketProb P s a) := by
  refine ⟨fun hMB e s a i => ?_, fun hcond e s a i => ?_⟩
  · have hb := hpos s a
    rw [div_mul_div_comm, ← hMB e s a i, mul_div_mul_right _ _ hb]
  · have hb := hpos s a
    have h := hcond e s a i
    rw [div_mul_div_comm, div_eq_div_iff hb (mul_ne_zero hb hb)] at h
    have h' : (P e s a i * blanketProb P s a) * blanketProb P s a =
        (extBlanketProb P e s a * intBlanketProb P s a i) * blanketProb P s a := by linarith
    exact mul_right_cancel₀ hb h'

/-- Bayesian posterior `P(e | s, a, i)` over external world-states given blanket `(s, a)` and
internal state `i`. -/
noncomputable def posteriorExt (P : Ext → Sens → Act → IntSt → ℝ)
    (s : Sens) (a : Act) (i : IntSt) (e : Ext) : ℝ :=
  P e s a i / intBlanketProb P s a i

/-- Blanket-only posterior `P(e | s, a)` over external world-states given `(s, a)` alone. -/
noncomputable def blanketPosteriorExt (P : Ext → Sens → Act → IntSt → ℝ)
    (s : Sens) (a : Act) (e : Ext) : ℝ :=
  extBlanketProb P e s a / blanketProb P s a

/-- **Exact Bayesian Screening by a Markov Blanket**: for any realisable `(s, a, i)`
(`intBlanketProb P s a i ≠ 0`), conditioning on internal state `i` leaves the external world
posterior unchanged: `P(e | s, a, i) = P(e | s, a)`. -/
theorem posteriorExt_eq_blanketPosterior_of_markovBlanket {P : Ext → Sens → Act → IntSt → ℝ}
    (hJ : IsJointDist P) (hMB : IsMarkovBlanket P) {s : Sens} {a : Act} {i : IntSt}
    (hi : intBlanketProb P s a i ≠ 0) (e : Ext) :
    posteriorExt P s a i e = blanketPosteriorExt P s a e := by
  have hi_pos : 0 < intBlanketProb P s a i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun e' _ => hJ.1 e' s a i) (Ne.symm hi)
  have hb_ge : intBlanketProb P s a i ≤ blanketProb P s a := by
    rw [blanketProb, Finset.sum_comm]
    exact Finset.single_le_sum (f := intBlanketProb P s a)
      (fun i' _ => Finset.sum_nonneg fun e' _ => hJ.1 e' s a i') (Finset.mem_univ i)
  have hb_ne : blanketProb P s a ≠ 0 := (hi_pos.trans_le hb_ge).ne'
  rw [posteriorExt, blanketPosteriorExt, div_eq_div_iff hi hb_ne]
  exact hMB e s a i

/-- Consequently, any two realisable internal states `i₁, i₂` induce the exact same external
world-state posterior given `(s, a)`. -/
theorem posteriorExt_indep_internal {P : Ext → Sens → Act → IntSt → ℝ}
    (hJ : IsJointDist P) (hMB : IsMarkovBlanket P) {s : Sens} {a : Act} {i₁ i₂ : IntSt}
    (hi₁ : intBlanketProb P s a i₁ ≠ 0) (hi₂ : intBlanketProb P s a i₂ ≠ 0) (e : Ext) :
    posteriorExt P s a i₁ e = posteriorExt P s a i₂ e := by
  rw [posteriorExt_eq_blanketPosterior_of_markovBlanket hJ hMB hi₁,
    posteriorExt_eq_blanketPosterior_of_markovBlanket hJ hMB hi₂]

/-- **Non-vacuity witness (`markovChainBlanket`)**: a correlated causal chain `Ext → Sens → Act → IntSt`
on `Bool` (`P(e) = 1/2`, noisy channel `3/4` at each link) satisfies `IsJointDist` and
`IsMarkovBlanket` while `Ext` and `IntSt` are unconditionally correlated! -/
noncomputable def markovChainBlanket (e s a i : Bool) : ℝ :=
  (1 / 2) * (if s = e then 3 / 4 else 1 / 4) *
    (if a = s then 3 / 4 else 1 / 4) * (if i = a then 3 / 4 else 1 / 4)

theorem markovChainBlanket_valid_and_nontrivial :
    IsJointDist markovChainBlanket ∧ IsMarkovBlanket markovChainBlanket ∧
      posteriorExt markovChainBlanket true true true true = 3 / 4 ∧
      posteriorExt markovChainBlanket false true true true = 1 / 4 := by
  refine ⟨⟨fun e s a i => by unfold markovChainBlanket; split_ifs <;> norm_num,
    by simp [markovChainBlanket]; norm_num⟩,
    fun e s a i => by
      cases e <;> cases s <;> cases a <;> cases i <;>
        simp [markovChainBlanket, blanketProb, extBlanketProb, intBlanketProb] <;>
        norm_num,
    by simp [posteriorExt, intBlanketProb, markovChainBlanket]; norm_num,
    by simp [posteriorExt, intBlanketProb, markovChainBlanket]; norm_num⟩

/-- **Negative test (`leakingBlanket`)**: when `Ext` bypasses the blanket to equal `IntSt` directly,
`IsMarkovBlanket` fails and `posteriorExt` depends on `i`. -/
noncomputable def leakingBlanket (e s a i : Bool) : ℝ :=
  if e = i ∧ s = true ∧ a = true then 1 / 2 else 0

theorem leakingBlanket_not_markovBlanket :
    IsJointDist leakingBlanket ∧ ¬ IsMarkovBlanket leakingBlanket ∧
      posteriorExt leakingBlanket true true true true ≠
        posteriorExt leakingBlanket true true false true := by
  refine ⟨⟨fun e s a i => by unfold leakingBlanket; split_ifs <;> norm_num,
    by simp [leakingBlanket]; norm_num⟩,
    fun hMB => ?_, ?_⟩
  · have h := hMB true true true true
    simp [leakingBlanket, blanketProb, extBlanketProb, intBlanketProb] at h
    norm_num at h
  · simp [posteriorExt, intBlanketProb, leakingBlanket]

end MarkovBlanket

/-! #### Multi-Step Dynamical Markov Blankets -/

section DynamicalMarkovBlanket

universe u

/-- Nonempty finite-horizon trajectory `[x₀, …, x_T]` of length `T + 1`, represented as nested
pairs so `Fintype` and `Traj.last` compute structurally. -/
@[reducible] def Traj (X : Type u) : ℕ → Type u
  | 0 => X
  | T + 1 => Traj X T × X

instance instFintypeTraj {X : Type u} [Fintype X] : ∀ T : ℕ, Fintype (Traj X T)
  | 0 => inferInstance
  | T + 1 => @instFintypeProd (Traj X T) X (instFintypeTraj T) _

/-- Current (most recent) value `x_T` of a horizon-`T` trajectory. -/
def Traj.last {X : Type u} : ∀ {T : ℕ}, Traj X T → X
  | 0, x => x
  | _ + 1, (_, x) => x

lemma sum_traj_succ {X : Type u} [Fintype X] (T : ℕ) (f : Traj X (T + 1) → ℝ) :
    ∑ p : Traj X (T + 1), f p = ∑ h : Traj X T, ∑ x : X, f (h, x) :=
  Fintype.sum_prod_type f

/-- Factorisation criterion for `IsMarkovBlanket`: whenever `P(e, s, a, i) = f_{s,a}(e) · g_{s,a}(i)`
for each fixed blanket pair `(s, a)`, `P` satisfies `IsMarkovBlanket`. -/
lemma isMarkovBlanket_of_factorised {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    {P : Ext → Sens → Act → IntSt → ℝ}
    (hfac : ∀ s a, ∃ (f : Ext → ℝ) (g : IntSt → ℝ), ∀ e i, P e s a i = f e * g i) :
    IsMarkovBlanket P := by
  intro e s a i
  obtain ⟨f, g, hfg⟩ := hfac s a
  simp only [blanketProb, extBlanketProb, intBlanketProb, hfg, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Discrete-time coupled **Active Inference / Dynamical Markov Blanket** system:
* `init`: initial joint distribution over `(Ext, Sens, Act, IntSt)` satisfying `IsJointDist` and
  `IsMarkovBlanket`;
* `envStep`: generative process transition `P(e_{t+1}, s_{t+1} | e_t, s_t, a_t)` (independent of
  internal state `i_t`);
* `agentStep`: agent recognition/action policy `P(a_{t+1}, i_{t+1} | s_t, a_t, i_t, s_{t+1})`
  (independent of external state `e_t, e_{t+1}`). -/
structure DynamicalBlanket (Ext Sens Act IntSt : Type*)
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt] where
  init : Ext → Sens → Act → IntSt → ℝ
  init_joint : IsJointDist init
  init_blanket : IsMarkovBlanket init
  envStep : Ext → Sens → Act → Ext → Sens → ℝ
  envStep_nonneg : ∀ e s a e' s', 0 ≤ envStep e s a e' s'
  envStep_sum_one : ∀ e s a, ∑ e', ∑ s', envStep e s a e' s' = 1
  agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ
  agentStep_nonneg : ∀ s a i s' a' i', 0 ≤ agentStep s a i s' a' i'
  agentStep_sum_one : ∀ s a i s', ∑ a', ∑ i', agentStep s a i s' a' i' = 1

namespace DynamicalBlanket

variable {Ext Sens Act IntSt : Type*}
  [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]

/-- Coupled `T`-step joint distribution `P(e_T, s_{0..T}, a_{0..T}, i_{0..T})` over the terminal
external state `e_T` and full sensory, active, and internal trajectories up to horizon `T`. -/
noncomputable def trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ (T : ℕ), Ext → Traj Sens T → Traj Act T → Traj IntSt T → ℝ
  | 0, e₀, s₀, a₀, i₀ => D.init e₀ s₀ a₀ i₀
  | T + 1, e', (sh, s'), (ah, a'), (ih, i') =>
      (∑ e : Ext, D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s') *
        D.agentStep sh.last ah.last ih.last s' a' i'

/-- At every horizon `T : ℕ`, `D.trajDist T` is a normalised probability distribution. -/
theorem isJointDist_trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ T : ℕ, IsJointDist (D.trajDist T)
  | 0 => D.init_joint
  | T + 1 => by
    obtain ⟨h0, h1⟩ := D.isJointDist_trajDist T
    refine ⟨fun e' sp ap ip => ?_, ?_⟩
    · rcases sp with ⟨sh, s'⟩
      rcases ap with ⟨ah, a'⟩
      rcases ip with ⟨ih, i'⟩
      exact mul_nonneg
        (Finset.sum_nonneg fun e _ => mul_nonneg (h0 e sh ah ih) (D.envStep_nonneg _ _ _ _ _))
        (D.agentStep_nonneg _ _ _ _ _ _)
    · simp_rw [sum_traj_succ]
      have hinner_ai : ∀ (e' : Ext) (sh : Traj Sens T) (s' : Sens) (ah : Traj Act T)
          (ih : Traj IntSt T),
          ∑ a' : Act, ∑ i' : IntSt, D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i') =
            ∑ e : Ext, D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s' := by
        intro e' sh s' ah ih
        simp only [trajDist, ← Finset.mul_sum, D.agentStep_sum_one, mul_one]
      have hswap :
          (∑ e' : Ext, ∑ sh : Traj Sens T, ∑ s' : Sens, ∑ ah : Traj Act T, ∑ a' : Act,
              ∑ ih : Traj IntSt T, ∑ i' : IntSt,
                D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i')) =
          ∑ sh : Traj Sens T, ∑ ah : Traj Act T, ∑ ih : Traj IntSt T,
            ∑ e' : Ext, ∑ s' : Sens, ∑ a' : Act, ∑ i' : IntSt,
              D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun sh _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => enter [2, s']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ah _ => ?_
        have hstep : ∀ e' s',
            (∑ a' : Act, ∑ ih : Traj IntSt T, ∑ i' : IntSt,
              D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i')) =
            ∑ ih : Traj IntSt T, ∑ a' : Act, ∑ i' : IntSt,
              D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i') :=
          fun _ _ => Finset.sum_comm
        simp_rw [hstep]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, e']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]
      simp_rw [hinner_ai]
      have hinner_es : ∀ (sh : Traj Sens T) (ah : Traj Act T) (ih : Traj IntSt T),
          ∑ e' : Ext, ∑ s' : Sens, ∑ e : Ext,
            D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s' =
          ∑ e : Ext, D.trajDist T e sh ah ih := by
        intro sh ah ih
        have hc1 : (∑ e' : Ext, ∑ s' : Sens, ∑ e : Ext,
            D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s') =
          ∑ e : Ext, ∑ e' : Ext, ∑ s' : Sens,
            D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s' := by
          rw [Finset.sum_comm]
          conv_lhs => enter [2, s']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hc1]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [← Finset.mul_sum, D.envStep_sum_one, mul_one]
      simp_rw [hinner_es]
      have hfinal :
          (∑ sh : Traj Sens T, ∑ ah : Traj Act T, ∑ ih : Traj IntSt T, ∑ e : Ext,
            D.trajDist T e sh ah ih) =
          ∑ e : Ext, ∑ sh : Traj Sens T, ∑ ah : Traj Act T, ∑ ih : Traj IntSt T,
            D.trajDist T e sh ah ih := by
        conv_lhs => enter [2, sh, 2, ah]; rw [Finset.sum_comm]
        conv_lhs => enter [2, sh]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hfinal, h1]

/-- **Inductive Multi-Step Markov Blanket Theorem (`dynamicalBlanket_isMarkovBlanket`)**:
at **every** finite horizon `T : ℕ`, conditioned on the sensory-active blanket trajectory
`[(s₀, a₀), …, (s_T, a_T)]`, the external state `e_T` and the full internal state trajectory
`[i₀, …, i_T]` are conditionally independent (`IsMarkovBlanket (D.trajDist T)`). -/
theorem isMarkovBlanket_trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ T : ℕ, IsMarkovBlanket (D.trajDist T)
  | 0 => D.init_blanket
  | T + 1 => by
    have ih_MB := D.isMarkovBlanket_trajDist T
    have ih_J := D.isJointDist_trajDist T
    refine isMarkovBlanket_of_factorised fun ⟨sh, s'⟩ ⟨ah, a'⟩ => ?_
    by_cases hb : blanketProb (D.trajDist T) sh ah = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun e' ⟨ih, i'⟩ => ?_⟩
      have hzero_all : ∀ e : Ext, D.trajDist T e sh ah ih = 0 := by
        intro e
        have hsum_e : ∑ e' : Ext, ∑ ih' : Traj IntSt T, D.trajDist T e' sh ah ih' = 0 := hb
        have he_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
          Finset.sum_nonneg fun ih' _ => ih_J.1 e' sh ah ih').mp hsum_e e (Finset.mem_univ e)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ih' _ => ih_J.1 e sh ah ih').mp
          he_zero ih (Finset.mem_univ ih)
      simp [trajDist, hzero_all]
    · refine ⟨fun e' => ∑ e : Ext,
          (extBlanketProb (D.trajDist T) e sh ah / blanketProb (D.trajDist T) sh ah) *
            D.envStep e sh.last ah.last e' s',
        fun ip => intBlanketProb (D.trajDist T) sh ah ip.1 *
          D.agentStep sh.last ah.last ip.1.last s' a' ip.2,
        fun e' ⟨ih, i'⟩ => ?_⟩
      have hPT : ∀ e : Ext, D.trajDist T e sh ah ih =
          (extBlanketProb (D.trajDist T) e sh ah / blanketProb (D.trajDist T) sh ah) *
            intBlanketProb (D.trajDist T) sh ah ih := by
        intro e
        rw [div_mul_eq_mul_div, eq_div_iff hb, ih_MB e sh ah ih]
      simp only [trajDist, hPT, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring

/-- Multi-step Bayesian screening corollary: at every horizon `T : ℕ`, any two realisable internal
state trajectories `ih₁, ih₂ : Traj IntSt T` induce the exact same posterior over the current
external state `e_T` given the sensory-active blanket trajectory `(sh, ah)`. -/
theorem posteriorExt_trajDist_indep_internal (D : DynamicalBlanket Ext Sens Act IntSt)
    (T : ℕ) {sh : Traj Sens T} {ah : Traj Act T} {ih₁ ih₂ : Traj IntSt T}
    (h₁ : intBlanketProb (D.trajDist T) sh ah ih₁ ≠ 0)
    (h₂ : intBlanketProb (D.trajDist T) sh ah ih₂ ≠ 0) (e : Ext) :
    posteriorExt (D.trajDist T) sh ah ih₁ e = posteriorExt (D.trajDist T) sh ah ih₂ e :=
  posteriorExt_indep_internal (D.isJointDist_trajDist T) (D.isMarkovBlanket_trajDist T) h₁ h₂ e

/-- Canonical active-inference constructor from an initial generative environment distribution
`envInit : Ext → Sens → ℝ` and an initial agent recognition/policy kernel
`agentInit : Sens → Act → IntSt → ℝ`. -/
def ofGenerative
    (envInit : Ext → Sens → ℝ)
    (henv0 : ∀ e s, 0 ≤ envInit e s)
    (henv1 : ∑ e, ∑ s, envInit e s = 1)
    (agentInit : Sens → Act → IntSt → ℝ)
    (hag0 : ∀ s a i, 0 ≤ agentInit s a i)
    (hag1 : ∀ s, ∑ a, ∑ i, agentInit s a i = 1)
    (envStep : Ext → Sens → Act → Ext → Sens → ℝ)
    (henvStep0 : ∀ e s a e' s', 0 ≤ envStep e s a e' s')
    (henvStep1 : ∀ e s a, ∑ e', ∑ s', envStep e s a e' s' = 1)
    (agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ)
    (hagStep0 : ∀ s a i s' a' i', 0 ≤ agentStep s a i s' a' i')
    (hagStep1 : ∀ s a i s', ∑ a', ∑ i', agentStep s a i s' a' i' = 1) :
    DynamicalBlanket Ext Sens Act IntSt where
  init e s a i := envInit e s * agentInit s a i
  init_joint := by
    refine ⟨fun e s a i => mul_nonneg (henv0 e s) (hag0 s a i), ?_⟩
    have h1 : ∀ e s, ∑ a, ∑ i, envInit e s * agentInit s a i = envInit e s := fun e s => by
      simp only [← Finset.mul_sum, hag1 s, mul_one]
    simp_rw [h1, henv1]
  init_blanket := isMarkovBlanket_of_factorised fun s a =>
    ⟨fun e => envInit e s, fun i => agentInit s a i, fun _ _ => rfl⟩
  envStep := envStep
  envStep_nonneg := henvStep0
  envStep_sum_one := henvStep1
  agentStep := agentStep
  agentStep_nonneg := hagStep0
  agentStep_sum_one := hagStep1

end DynamicalBlanket

/-- Causal environment state-sensory weight `P(e_T, s_{0..T} ‖ a_{0..T-1})` (note that the terminal
action `a_T` does not enter at step `T`). -/
noncomputable def envCausalState {Ext Sens Act : Type*} [Fintype Ext]
    (envInit : Ext → Sens → ℝ) (envStep : Ext → Sens → Act → Ext → Sens → ℝ) :
    ∀ (T : ℕ), Ext → Traj Sens T → Traj Act T → ℝ
  | 0, e₀, s₀, _a₀ => envInit e₀ s₀
  | T + 1, e', (sh, s'), (ah, _a') =>
      ∑ e : Ext, envCausalState envInit envStep T e sh ah * envStep e sh.last ah.last e' s'

/-- Causal sensory marginal `P(s_{0..T} ‖ a_{0..T-1}) = ∑_{e_T} P(e_T, s_{0..T} ‖ a_{0..T-1})`. -/
noncomputable def sensoryCausalMarginal {Ext Sens Act : Type*} [Fintype Ext]
    (envInit : Ext → Sens → ℝ) (envStep : Ext → Sens → Act → Ext → Sens → ℝ)
    (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) : ℝ :=
  ∑ e : Ext, envCausalState envInit envStep T e sh ah

/-- Causal conditioning check: `sensoryCausalMarginal` at horizon `T + 1` depends only on
`s_{0..T+1}` and past actions `a_{0..T}`, never on the terminal action `a_{T+1}`. -/
lemma sensoryCausalMarginal_indep_lastAct {Ext Sens Act : Type*} [Fintype Ext]
    (envInit : Ext → Sens → ℝ) (envStep : Ext → Sens → Act → Ext → Sens → ℝ)
    (T : ℕ) (sh : Traj Sens (T + 1)) (ah : Traj Act T) (a₁ a₂ : Act) :
    sensoryCausalMarginal envInit envStep (T + 1) sh (ah, a₁) =
      sensoryCausalMarginal envInit envStep (T + 1) sh (ah, a₂) := by
  rcases sh with ⟨sh₀, s'⟩
  rfl

/-- Causal agent recognition/action kernel `P(a_{0..T}, i_{0..T} ‖ s_{0..T})`. -/
def agentCausalKernel {Sens Act IntSt : Type*}
    (agentInit : Sens → Act → IntSt → ℝ)
    (agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ) :
    ∀ (T : ℕ), Traj Sens T → Traj Act T → Traj IntSt T → ℝ
  | 0, s₀, a₀, i₀ => agentInit s₀ a₀ i₀
  | T + 1, (sh, s'), (ah, a'), (ih, i') =>
      agentCausalKernel agentInit agentStep T sh ah ih *
        agentStep sh.last ah.last ih.last s' a' i'

/-- Exact causal factorisation of `trajDist` into the external-world causal weight and the
internal-agent causal kernel at every horizon `T : ℕ`. -/
theorem trajDist_ofGenerative_eq {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    (envInit : Ext → Sens → ℝ) (henv0 : ∀ e s, 0 ≤ envInit e s)
    (henv1 : ∑ e, ∑ s, envInit e s = 1)
    (agentInit : Sens → Act → IntSt → ℝ) (hag0 : ∀ s a i, 0 ≤ agentInit s a i)
    (hag1 : ∀ s, ∑ a, ∑ i, agentInit s a i = 1)
    (envStep : Ext → Sens → Act → Ext → Sens → ℝ)
    (henvStep0 : ∀ e s a e' s', 0 ≤ envStep e s a e' s')
    (henvStep1 : ∀ e s a, ∑ e', ∑ s', envStep e s a e' s' = 1)
    (agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ)
    (hagStep0 : ∀ s a i s' a' i', 0 ≤ agentStep s a i s' a' i')
    (hagStep1 : ∀ s a i s', ∑ a', ∑ i', agentStep s a i s' a' i' = 1) :
    ∀ (T : ℕ) (e : Ext) (sh : Traj Sens T) (ah : Traj Act T) (ih : Traj IntSt T),
      (DynamicalBlanket.ofGenerative envInit henv0 henv1 agentInit hag0 hag1
        envStep henvStep0 henvStep1 agentStep hagStep0 hagStep1).trajDist T e sh ah ih =
      envCausalState envInit envStep T e sh ah *
        agentCausalKernel agentInit agentStep T sh ah ih
  | 0, e₀, s₀, a₀, i₀ => rfl
  | T + 1, e', (sh, s'), (ah, a'), (ih, i') => by
    simp only [DynamicalBlanket.trajDist,
      trajDist_ofGenerative_eq envInit henv0 henv1 agentInit hag0 hag1
        envStep henvStep0 henvStep1 agentStep hagStep0 hagStep1 T,
      envCausalState, agentCausalKernel, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- **Multi-Step Environment Indistinguishability Across a Dynamical Markov Blanket**:
replacing an external generative process `(Ext₁, envInit₁, envStep₁)` with **any** other external
process `(Ext₂, envInit₂, envStep₂)` (even on a state space of different cardinality!) that shares
identical causal sensory marginals `P(s_{0..T} ‖ a_{0..T-1})` produces the **exact same joint
distribution over `(Sens, Act, IntSt)` trajectories** `intBlanketProb` at horizon `T`. -/
theorem dynamicalBlanket_sensory_indistinguishability
    {Ext₁ Ext₂ Sens Act IntSt : Type*}
    [Fintype Ext₁] [Fintype Ext₂] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    (envInit₁ : Ext₁ → Sens → ℝ) (henv0₁ : ∀ e s, 0 ≤ envInit₁ e s)
    (henv1₁ : ∑ e, ∑ s, envInit₁ e s = 1)
    (envStep₁ : Ext₁ → Sens → Act → Ext₁ → Sens → ℝ)
    (henvStep0₁ : ∀ e s a e' s', 0 ≤ envStep₁ e s a e' s')
    (henvStep1₁ : ∀ e s a, ∑ e', ∑ s', envStep₁ e s a e' s' = 1)
    (envInit₂ : Ext₂ → Sens → ℝ) (henv0₂ : ∀ e s, 0 ≤ envInit₂ e s)
    (henv1₂ : ∑ e, ∑ s, envInit₂ e s = 1)
    (envStep₂ : Ext₂ → Sens → Act → Ext₂ → Sens → ℝ)
    (henvStep0₂ : ∀ e s a e' s', 0 ≤ envStep₂ e s a e' s')
    (henvStep1₂ : ∀ e s a, ∑ e', ∑ s', envStep₂ e s a e' s' = 1)
    (agentInit : Sens → Act → IntSt → ℝ) (hag0 : ∀ s a i, 0 ≤ agentInit s a i)
    (hag1 : ∀ s, ∑ a, ∑ i, agentInit s a i = 1)
    (agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ)
    (hagStep0 : ∀ s a i s' a' i', 0 ≤ agentStep s a i s' a' i')
    (hagStep1 : ∀ s a i s', ∑ a', ∑ i', agentStep s a i s' a' i' = 1)
    (T : ℕ)
    (hsens : sensoryCausalMarginal envInit₁ envStep₁ T =
      sensoryCausalMarginal envInit₂ envStep₂ T) :
    intBlanketProb
      ((DynamicalBlanket.ofGenerative envInit₁ henv0₁ henv1₁ agentInit hag0 hag1
        envStep₁ henvStep0₁ henvStep1₁ agentStep hagStep0 hagStep1).trajDist T) =
    intBlanketProb
      ((DynamicalBlanket.ofGenerative envInit₂ henv0₂ henv1₂ agentInit hag0 hag1
        envStep₂ henvStep0₂ henvStep1₂ agentStep hagStep0 hagStep1).trajDist T) := by
  funext sh ah ih
  simp only [intBlanketProb, trajDist_ofGenerative_eq, ← Finset.sum_mul]
  change sensoryCausalMarginal envInit₁ envStep₁ T sh ah *
      agentCausalKernel agentInit agentStep T sh ah ih =
    sensoryCausalMarginal envInit₂ envStep₂ T sh ah *
      agentCausalKernel agentInit agentStep T sh ah ih
  rw [congrFun (congrFun hsens sh) ah]

/-- **Non-vacuity witness for multi-step dynamical blankets**: a `1`-state memoryless environment
(`Ext₁ = Unit`) and a `2`-state action-driven hidden Markov environment (`Ext₂ = Bool`,
`card Unit ≠ card Bool`) have identical uniform causal sensory marginals `(1/2)^(T+1)` at **every**
horizon `T : ℕ`, hence induce identical `(Sens, Act, IntSt)` trajectory laws for every agent. -/
theorem dynamicalBlanket_nonvacuity_witness :
    let envInit₁ : Unit → Bool → ℝ := fun _ _ => 1 / 2
    let envStep₁ : Unit → Bool → Bool → Unit → Bool → ℝ := fun _ _ _ _ _ => 1 / 2
    let envInit₂ : Bool → Bool → ℝ := fun _ _ => 1 / 4
    let envStep₂ : Bool → Bool → Bool → Bool → Bool → ℝ :=
      fun e _ a e' _ => if e' = (e == a) then 1 / 2 else 0
    Fintype.card Unit ≠ Fintype.card Bool ∧
      ∀ T : ℕ, sensoryCausalMarginal envInit₁ envStep₁ T =
        sensoryCausalMarginal envInit₂ envStep₂ T := by
  intro envInit₁ envStep₁ envInit₂ envStep₂
  refine ⟨by decide, fun T => ?_⟩
  have hval₁ : ∀ (t : ℕ) (sh : Traj Bool t) (ah : Traj Bool t),
      sensoryCausalMarginal envInit₁ envStep₁ t sh ah = (1 / 2 : ℝ) ^ (t + 1) := by
    intro t
    induction t with
    | zero => intro s₀ a₀; simp [sensoryCausalMarginal, envCausalState, envInit₁]
    | succ t ih =>
      rintro ⟨sh, s'⟩ ⟨ah, a'⟩
      have h := ih sh ah
      simp only [sensoryCausalMarginal, Fintype.univ_punit, Finset.sum_singleton] at h
      simp [sensoryCausalMarginal, envCausalState, envStep₁, h, pow_succ]
  have hval₂ : ∀ (t : ℕ) (sh : Traj Bool t) (ah : Traj Bool t),
      sensoryCausalMarginal envInit₂ envStep₂ t sh ah = (1 / 2 : ℝ) ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro s₀ a₀
      simp [sensoryCausalMarginal, envCausalState, envInit₂]
      norm_num
    | succ t ih =>
      rintro ⟨sh, s'⟩ ⟨ah, a'⟩
      have h := ih sh ah
      simp only [sensoryCausalMarginal, envCausalState]
      rw [Finset.sum_comm]
      have hsum_e' : ∀ e : Bool,
          ∑ e' : Bool, envCausalState envInit₂ envStep₂ t e sh ah *
            envStep₂ e sh.last ah.last e' s' =
          envCausalState envInit₂ envStep₂ t e sh ah * (1 / 2 : ℝ) := by
        intro e
        rw [← Finset.mul_sum]
        congr 1
        cases e <;> cases ah.last <;> simp [envStep₂]
      simp_rw [hsum_e', ← Finset.sum_mul]
      change sensoryCausalMarginal envInit₂ envStep₂ t sh ah * (1 / 2 : ℝ) = _
      rw [h, pow_succ]
  funext sh ah
  rw [hval₁, hval₂]

end DynamicalMarkovBlanket

/-! #### Variational Free Energy and Exact Bayesian Recognition -/

section VariationalFreeEnergy

variable {Ext Sens : Type*} [Fintype Ext]

/-- Sensory marginal / model evidence `P(s) = ∑_e P(e, s)` of a generative model `P`. -/
def modelEvidence (P : Ext → Sens → ℝ) (s : Sens) : ℝ :=
  ∑ e : Ext, P e s

/-- Exact Bayesian posterior `P(e | s) = P(e, s) / ∑_{e'} P(e', s)`. -/
noncomputable def bayesPosterior (P : Ext → Sens → ℝ) (s : Sens) (e : Ext) : ℝ :=
  P e s / modelEvidence P s

/-- Sensory surprisal (negative log model evidence) `-ln P(s) = -ln (∑_e P(e, s))`. -/
noncomputable def surprisal (P : Ext → Sens → ℝ) (s : Sens) : ℝ :=
  -Real.log (∑ e : Ext, P e s)

/-- Kullback–Leibler divergence `D_KL(q ‖ p) = ∑_e q(e) ln (q(e) / p(e))`. -/
noncomputable def klDiv (q p : Ext → ℝ) : ℝ :=
  ∑ e : Ext, q e * Real.log (q e / p e)

/-- **Variational Free Energy** `F(q, s) = ∑_e q(e) ln (q(e) / P(e, s))` (Friston 2010;
Da Costa et al. 2020): evaluated using only internal recognition weights `q(e)` and unnormalised
generative weights `P(e, s)`. -/
noncomputable def variationalFreeEnergy (P : Ext → Sens → ℝ) (q : Ext → ℝ) (s : Sens) : ℝ :=
  ∑ e : Ext, q e * Real.log (q e / P e s)

private lemma univ_nonempty_of_sum_eq_one {q : Ext → ℝ} (hq_sum : ∑ e : Ext, q e = 1) :
    (Finset.univ : Finset Ext).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hq_sum
  norm_num at hq_sum

lemma modelEvidence_pos {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_sum : ∑ e : Ext, q e = 1) (s : Sens) :
    0 < modelEvidence P s :=
  Finset.sum_pos (fun e _ => hP_pos e s) (univ_nonempty_of_sum_eq_one hq_sum)

lemma bayesPosterior_pos {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_sum : ∑ e : Ext, q e = 1) (s : Sens) (e : Ext) :
    0 < bayesPosterior P s e :=
  div_pos (hP_pos e s) (modelEvidence_pos hP_pos hq_sum s)

lemma bayesPosterior_sum_one {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_sum : ∑ e : Ext, q e = 1) (s : Sens) :
    ∑ e : Ext, bayesPosterior P s e = 1 := by
  simp only [bayesPosterior, ← Finset.sum_div]
  exact div_self (modelEvidence_pos hP_pos hq_sum s).ne'

/-- Gibbs' nonnegativity `0 ≤ klDiv q p` for strictly positive probability distributions. -/
theorem klDiv_nonneg {q p : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1)
    (hp_pos : ∀ e, 0 < p e) (hp_sum : ∑ e, p e = 1) :
    0 ≤ klDiv q p :=
  SOA.Solomonoff.sum_mul_log_div_nonneg
    (fun e _ => (hq_pos e).le) (fun e _ => (hp_pos e).le) (fun e _ _ => hp_pos e)
    (by rw [hp_sum, hq_sum])

/-- Strict definiteness of KL divergence: `klDiv q p = 0 ↔ q = p` (proved via Pinsker's inequality
`SOA.Solomonoff.sum_sq_sub_le_two_mul_sum_mul_log`). -/
theorem klDiv_eq_zero_iff {q p : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1)
    (hp_pos : ∀ e, 0 < p e) (hp_sum : ∑ e, p e = 1) :
    klDiv q p = 0 ↔ q = p := by
  refine ⟨fun h0 => ?_, fun hqp => ?_⟩
  · have hpinsker := SOA.Solomonoff.sum_sq_sub_le_two_mul_sum_mul_log
      (fun e => (hq_pos e).le) hq_sum (fun e => (hp_pos e).le) hp_sum.le (fun e _ => hp_pos e)
    change ∑ e : Ext, (q e - p e) ^ 2 ≤ 2 * klDiv q p at hpinsker
    rw [h0, mul_zero] at hpinsker
    have hsq0 : ∑ e : Ext, (q e - p e) ^ 2 = 0 :=
      le_antisymm hpinsker (Finset.sum_nonneg fun e _ => sq_nonneg _)
    funext e
    have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => sq_nonneg (q e' - p e')).mp
      hsq0 e (Finset.mem_univ e)
    linarith [sq_eq_zero_iff.mp he]
  · subst hqp
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [div_self (hq_pos e).ne', Real.log_one, mul_zero]

/-- **Fundamental Variational Free Energy Decomposition**:
`F(q, s) = D_KL(q ‖ P(· | s)) + (-ln P(s))`. -/
theorem variationalFreeEnergy_eq_klDiv_add_surprisal
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    variationalFreeEnergy P q s = klDiv q (bayesPosterior P s) + surprisal P s := by
  have hev : 0 < modelEvidence P s := modelEvidence_pos hP_pos hq_sum s
  have hterm : ∀ e : Ext,
      q e * Real.log (q e / P e s) =
        q e * Real.log (q e / bayesPosterior P s e) + q e * (-Real.log (modelEvidence P s)) := by
    intro e
    have hpost : 0 < bayesPosterior P s e := div_pos (hP_pos e s) hev
    rw [Real.log_div (hq_pos e).ne' (hP_pos e s).ne',
      Real.log_div (hq_pos e).ne' hpost.ne',
      bayesPosterior, Real.log_div (hP_pos e s).ne' hev.ne']
    ring
  simp only [variationalFreeEnergy, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum,
    one_mul, klDiv, surprisal, modelEvidence]

/-- **Evidence Upper Bound (`surprisal_le_variationalFreeEnergy`)**:
variational free energy is always a global upper bound on sensory surprisal `-ln P(s)`. -/
theorem surprisal_le_variationalFreeEnergy
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    surprisal P s ≤ variationalFreeEnergy P q s := by
  rw [variationalFreeEnergy_eq_klDiv_add_surprisal hP_pos hq_pos hq_sum]
  have hkl := klDiv_nonneg hq_pos hq_sum (bayesPosterior_pos hP_pos hq_sum s)
    (bayesPosterior_sum_one hP_pos hq_sum s)
  linarith

/-- **Exact Variational Recognition (`variationalFreeEnergy_eq_surprisal_iff`)**:
variational free energy equals sensory surprisal if and only if the internal recognition density
`q` equals the exact Bayesian posterior `bayesPosterior P s` (`P(· | s)`). -/
theorem variationalFreeEnergy_eq_surprisal_iff
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    variationalFreeEnergy P q s = surprisal P s ↔ q = bayesPosterior P s := by
  rw [variationalFreeEnergy_eq_klDiv_add_surprisal hP_pos hq_pos hq_sum, add_eq_right,
    klDiv_eq_zero_iff hq_pos hq_sum (bayesPosterior_pos hP_pos hq_sum s)
      (bayesPosterior_sum_one hP_pos hq_sum s)]

/-- **Non-vacuity & strictness witness**: for a noisy binary sensor `P(e, s)` (`3/8` when `e = s`,
`1/8` when `e ≠ s`), a uniform recognition density `q_unif = (1/2, 1/2)` incurs strictly higher
variational free energy than `surprisal`, while setting `q = bayesPosterior P true = (3/4, 1/4)`
achieves exact equality `F(q, true) = surprisal P true`. -/
theorem variationalFreeEnergy_binary_witness :
    let P : Bool → Bool → ℝ := fun e s => if e == s then 3 / 8 else 1 / 8
    let q_unif : Bool → ℝ := fun _ => 1 / 2
    (∑ e, ∑ s, P e s = 1) ∧
      bayesPosterior P true true = 3 / 4 ∧
      surprisal P true < variationalFreeEnergy P q_unif true ∧
      variationalFreeEnergy P (bayesPosterior P true) true = surprisal P true := by
  intro P q_unif
  have hP_pos : ∀ e s : Bool, 0 < P e s := fun e s => by
    cases e <;> cases s <;> simp [P] <;> norm_num
  have hq_pos : ∀ e : Bool, 0 < q_unif e := fun _ => by norm_num [q_unif]
  have hq_sum : ∑ e : Bool, q_unif e = 1 := by simp [q_unif, Fintype.sum_bool]
  have hpost_val : bayesPosterior P true true = 3 / 4 := by
    simp [bayesPosterior, modelEvidence, P, Fintype.sum_bool]
    norm_num
  have hne : q_unif ≠ bayesPosterior P true := by
    intro heq
    have h := congrFun heq true
    rw [hpost_val] at h
    norm_num [q_unif] at h
  have hle := surprisal_le_variationalFreeEnergy hP_pos hq_pos hq_sum true
  have hlt : surprisal P true < variationalFreeEnergy P q_unif true :=
    lt_of_le_of_ne hle fun heq =>
      hne ((variationalFreeEnergy_eq_surprisal_iff hP_pos hq_pos hq_sum true).mp heq.symm)
  have heq_opt : variationalFreeEnergy P (bayesPosterior P true) true = surprisal P true :=
    (variationalFreeEnergy_eq_surprisal_iff hP_pos
      (bayesPosterior_pos hP_pos hq_sum true)
      (bayesPosterior_sum_one hP_pos hq_sum true) true).mpr rfl
  exact ⟨by simp [P, Fintype.sum_bool]; norm_num, hpost_val, hlt, heq_opt⟩

end VariationalFreeEnergy

/-! ### 3. Müller (2020), §7 Lemmas 7.4 & 7.5 and Appendix Lemma A.2 -/

section MullerCosmologicalLoophole

/-- Extended bipartite table `P₀ x y oa b = P₀(oa, b | x, y)` where Alice's raw outcome is
`Option Bool` (`none` = `'∅'`, observer forgetting / reset to earlier state `x`; `some a` =
remembered outcome `a : Bool`). -/
abbrev ExtTable := Bool → Bool → Option Bool → Bool → ℝ

/-- `P₀` is a valid probability distribution on `Option Bool × Bool` for every setting pair. -/
def IsExtBehaviour (P₀ : ExtTable) : Prop :=
  (∀ x y oa b, 0 ≤ P₀ x y oa b) ∧ ∀ x y, ∑ oa : Option Bool, ∑ b : Bool, P₀ x y oa b = 1

/-- Two-way no-signalling on the extended outcome alphabet `Option Bool × Bool`. -/
def ExtNoSignalling (P₀ : ExtTable) : Prop :=
  (∀ x oa, ∑ b, P₀ x false oa b = ∑ b, P₀ x true oa b) ∧
    ∀ y b, ∑ oa, P₀ false y oa b = ∑ oa, P₀ true y oa b

/-- `P₀` arises from a purely classical local hidden-variable model on a finite space `Λ`. -/
def IsExtLocal (P₀ : ExtTable) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (μ : Λ → ℝ)
    (A : Bool → Λ → Option Bool → ℝ) (B : Bool → Λ → Bool → ℝ),
    (∀ l, 0 ≤ μ l) ∧ (∑ l, μ l = 1) ∧
    (∀ x l oa, 0 ≤ A x l oa) ∧ (∀ x l, ∑ oa, A x l oa = 1) ∧
    (∀ y l b, 0 ≤ B y l b) ∧ (∀ y l, ∑ b, B y l b = 1) ∧
    ∀ x y oa b, P₀ x y oa b = ∑ l, μ l * A x l oa * B y l b

theorem isExtLocal_isExtBehaviour_and_noSignalling {P₀ : ExtTable} (hL : IsExtLocal P₀) :
    IsExtBehaviour P₀ ∧ ExtNoSignalling P₀ := by
  obtain ⟨Λ, _, μ, A, B, hμ0, hμ1, hA0, hA1, hB0, hB1, hP⟩ := hL
  refine ⟨⟨fun x y oa b => ?_, fun x y => ?_⟩, ⟨fun x oa => ?_, fun y b => ?_⟩⟩
  · rw [hP]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hμ0 l) (hA0 x l oa)) (hB0 y l b)
  · simp_rw [hP]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hl : ∀ l, ∑ b : Bool, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l := fun l => by
      have h1 : ∀ b, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l * B y l b := fun b => by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hA1 x l, one_mul]
      simp_rw [h1, ← Finset.mul_sum, hB1 y l, mul_one]
    simp_rw [hl, hμ1]
  · simp_rw [hP]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Bool))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [← Finset.mul_sum, hB1 _ l, mul_one]
  · simp_rw [hP]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Option Bool))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∀ x, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l * B y l b := fun x => by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hA1 x l, one_mul]
    rw [h1, h1]

/-- Probability `P₀(∅ | x, y) = ∑_b P₀(none, b | x, y)` that Alice resets / forgets the run. -/
def abortProb (P₀ : ExtTable) (x y : Bool) : ℝ :=
  ∑ b : Bool, P₀ x y none b

/-- **Post-selected remembered correlation** `P(a, b | x, y) = P₀(some a, b | x, y) / (1 - P₀(∅ | x, y))`
(Müller 2020, eq. (10) & Lemma A.2). -/
noncomputable def postSelect (P₀ : ExtTable) : SOA.Bell.Table :=
  fun x y a b => P₀ x y (some a) b / (1 - abortProb P₀ x y)

lemma sum_option_bool (f : Option Bool → ℝ) :
    ∑ oa : Option Bool, f oa = f none + ∑ a : Bool, f (some a) := by
  simp [Fintype.sum_option, Fintype.sum_bool, add_assoc]

theorem postSelect_isBehaviour {P₀ : ExtTable} (hb : IsExtBehaviour P₀)
    (hab : ∀ x y, abortProb P₀ x y < 1) : SOA.Bell.IsBehaviour (postSelect P₀) := by
  refine ⟨fun x y a b => div_nonneg (hb.1 x y (some a) b) (by linarith [hab x y]), fun x y => ?_⟩
  have htot := hb.2 x y
  rw [sum_option_bool] at htot
  have hpos : 1 - abortProb P₀ x y ≠ 0 := by linarith [hab x y]
  simp only [postSelect, ← Finset.sum_div]
  rw [div_eq_iff hpos, one_mul]
  unfold abortProb at htot ⊢
  linarith

/-- **One-way no-signalling from Bob to Alice is automatic** under `ExtNoSignalling`
(Müller 2020, Lemma A.2, first claim). -/
theorem postSelect_noSignalling_bob_to_alice {P₀ : ExtTable} (hns : ExtNoSignalling P₀)
    (x a : Bool) :
    ∑ b, postSelect P₀ x false a b = ∑ b, postSelect P₀ x true a b := by
  have hab : abortProb P₀ x false = abortProb P₀ x true := hns.1 x none
  simp only [postSelect, ← Finset.sum_div, hab, hns.1 x (some a)]

/-- Conditional independence `∅ ⊥ b | x, y` (Müller 2020, eqs. (11)–(12)): Alice's reset event
`none` and Bob's outcome `b` factorise given `(x, y)`. -/
def EmptyIndep (P₀ : ExtTable) : Prop :=
  ∀ x y b, P₀ x y none b = abortProb P₀ x y * (∑ oa : Option Bool, P₀ x y oa b)

/-- **Müller (2020), Lemma 7.5 & Appendix Lemma A.2 (`noSignalling_of_empty_indep`)**:
if `P₀` is a non-signalling extended behaviour with `abortProb < 1` and Alice's forgetting event
`∅` is conditionally independent of Bob's outcome `b` given `(x, y)` (`EmptyIndep P₀`), then the
post-selected remembered correlation `postSelect P₀` is a two-way `SOA.Bell.NoSignalling`
behaviour! -/
theorem noSignalling_of_empty_indep {P₀ : ExtTable} (hns : ExtNoSignalling P₀)
    (hab : ∀ x y, abortProb P₀ x y < 1) (hind : EmptyIndep P₀) :
    SOA.Bell.NoSignalling (postSelect P₀) := by
  refine ⟨postSelect_noSignalling_bob_to_alice hns, fun y b => ?_⟩
  have hcol : ∀ x : Bool, ∑ a : Bool, postSelect P₀ x y a b =
      ∑ oa : Option Bool, P₀ false y oa b := fun x => by
    have h1 : ∑ oa : Option Bool, P₀ x y oa b = P₀ x y none b + ∑ a : Bool, P₀ x y (some a) b :=
      sum_option_bool (fun oa => P₀ x y oa b)
    have hden : 1 - abortProb P₀ x y ≠ 0 := by linarith [hab x y]
    have hmargB : ∑ oa : Option Bool, P₀ x y oa b = ∑ oa : Option Bool, P₀ false y oa b := by
      cases x
      · rfl
      · exact (hns.2 y b).symm
    simp only [postSelect, ← Finset.sum_div]
    have hnum : ∑ a : Bool, P₀ x y (some a) b =
        (1 - abortProb P₀ x y) * ∑ oa : Option Bool, P₀ x y oa b := by
      rw [hind x y b] at h1
      linarith
    rw [hnum, mul_div_cancel_left₀ _ hden, hmargB]
  rw [hcol false, hcol true]

/-! #### Müller (2020), §7 Lemma 7.4: explicit 4-state local forgetting model reaching `prBox` -/

/-- Alice's deterministic response `l_x ∈ Option Bool` on Müller's four hidden states
`{+∅++, ∅++-, ∅--+, -∅--}` (`muller2020.txt`, line 3519). -/
def mullerAliceOut : Fin 4 → Bool → Option Bool
  | 0, false => some true
  | 0, true  => none
  | 1, false => none
  | 1, true  => some true
  | 2, false => none
  | 2, true  => some false
  | 3, false => some false
  | 3, true  => none

/-- Bob's deterministic response `l'_y ∈ Bool` on Müller's four hidden states
`{+∅++, ∅++-, ∅--+, -∅--}`. -/
def mullerBobOut : Fin 4 → Bool → Bool
  | 0, _     => true
  | 1, false => true
  | 1, true  => false
  | 2, false => false
  | 2, true  => true
  | 3, _     => false

/-- Extended table `P₀` of Müller's §7 Bell experiment (`muller2020.txt`, p. 33 table). -/
noncomputable def mullerLoopProb : ExtTable :=
  fun x y oa b => ∑ l : Fin 4, (1 / 4 : ℝ) *
    (if mullerAliceOut l x = oa then 1 else 0) * (if mullerBobOut l y = b then 1 else 0)

theorem mullerLoopProb_isExtLocal : IsExtLocal mullerLoopProb :=
  ⟨Fin 4, inferInstance, fun _ => 1 / 4,
    fun x l oa => if mullerAliceOut l x = oa then 1 else 0,
    fun y l b => if mullerBobOut l y = b then 1 else 0,
    fun _ => by norm_num,
    by norm_num [Fin.sum_univ_four],
    fun _ _ _ => by split_ifs <;> norm_num,
    fun x l => by fin_cases l <;> cases x <;> simp [mullerAliceOut, Fintype.sum_option],
    fun _ _ _ => by split_ifs <;> norm_num,
    fun y l => by fin_cases l <;> cases y <;> simp [mullerBobOut],
    fun _ _ _ _ => rfl⟩

theorem mullerLoopProb_abortProb (x y : Bool) : abortProb mullerLoopProb x y = 1 / 2 := by
  cases x <;> cases y <;>
    simp [abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut, Fin.sum_univ_four] <;>
    norm_num

theorem mullerLoopProb_emptyIndep : EmptyIndep mullerLoopProb := by
  intro x y b
  cases x <;> cases y <;> cases b <;>
    simp [mullerLoopProb_abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut,
      Fin.sum_univ_four, Fintype.sum_option] <;>
    norm_num

/-- **Müller (2020), §7 Lemma 7.4 (`cosmological_detection_loophole`)**:
a purely local classical hidden-variable model (`IsExtLocal mullerLoopProb`) with observer
forgetting / state-reset (`abortProb = 1/2`) and `EmptyIndep` post-selects to the exact
Popescu–Rohrlich box `SOA.Bell.prBox` (`chsh = 4 > 2√2`), violating both Bell and quantum
Tsirelson inequalities while remaining two-way `NoSignalling`! -/
theorem cosmological_detection_loophole :
    IsExtLocal mullerLoopProb ∧
      EmptyIndep mullerLoopProb ∧
      postSelect mullerLoopProb = SOA.Bell.prBox ∧
      SOA.Bell.NoSignalling (postSelect mullerLoopProb) ∧
      SOA.Bell.chsh (postSelect mullerLoopProb) true true = 4 := by
  have hpost : postSelect mullerLoopProb = SOA.Bell.prBox := by
    funext x y a b
    cases x <;> cases y <;> cases a <;> cases b <;>
      simp [postSelect, mullerLoopProb_abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut,
        SOA.Bell.prBox, Fin.sum_univ_four] <;>
      norm_num
  have hns := noSignalling_of_empty_indep
    (isExtLocal_isExtBehaviour_and_noSignalling mullerLoopProb_isExtLocal).2
    (fun x y => by rw [mullerLoopProb_abortProb]; norm_num)
    mullerLoopProb_emptyIndep
  exact ⟨mullerLoopProb_isExtLocal, mullerLoopProb_emptyIndep, hpost, hns,
    by rw [hpost, SOA.Bell.chsh_prBox]⟩

/-- **Negative test (`exists_extLocal_signalling_postSelect`, Müller 2020, p. 40)**:
the conditional independence hypothesis `EmptyIndep` in Lemma 7.5 / A.2 cannot be dropped! Without
it, a classical local correlation (`IsExtLocal P₀`, hence `ExtNoSignalling P₀`) with `abortProb < 1`
can become **Alice-to-Bob signalling** after post-selecting on Alice not forgetting. -/
theorem exists_extLocal_signalling_postSelect :
    ∃ P₀ : ExtTable, IsExtLocal P₀ ∧ (∀ x y, abortProb P₀ x y < 1) ∧
      ¬ EmptyIndep P₀ ∧ ¬ SOA.Bell.NoSignalling (postSelect P₀) := by
  let A : Bool → Bool → Option Bool → ℝ := fun x l oa =>
    if x = false then (if oa = some true then 1 else 0)
    else if l = true then (if oa = some true then 1 else 0)
    else (if oa = none then 1 else 0)
  let B : Bool → Bool → Bool → ℝ := fun _ l b => if b = l then 1 else 0
  let P₀ : ExtTable := fun x y oa b => ∑ l : Bool, (1 / 2 : ℝ) * A x l oa * B y l b
  have hLocal : IsExtLocal P₀ :=
    ⟨Bool, inferInstance, fun _ => 1 / 2, A, B,
      fun _ => by norm_num,
      by simp; norm_num,
      fun x l oa => by dsimp only [A]; split_ifs <;> norm_num,
      fun x l => by cases x <;> cases l <;> simp [A, Fintype.sum_option],
      fun _ l b => by dsimp only [B]; split_ifs <;> norm_num,
      fun _ l => by cases l <;> simp [B],
      fun _ _ _ _ => rfl⟩
  refine ⟨P₀, hLocal, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;>
      simp [abortProb, P₀, A, B] <;> norm_num
  · intro hind
    have h := hind true false true
    simp [abortProb, P₀, A, B, Fintype.sum_option] at h
    norm_num at h
  · rintro ⟨-, hAB⟩
    have h := hAB false true
    simp [postSelect, abortProb, P₀, A, B] at h
    norm_num at h

end MullerCosmologicalLoophole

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
#print axioms SOA.Quantum.isMarkovBlanket_iff_cond
#print axioms SOA.Quantum.posteriorExt_eq_blanketPosterior_of_markovBlanket
#print axioms SOA.Quantum.posteriorExt_indep_internal
#print axioms SOA.Quantum.markovChainBlanket_valid_and_nontrivial
#print axioms SOA.Quantum.leakingBlanket_not_markovBlanket
#print axioms SOA.Quantum.DynamicalBlanket.isJointDist_trajDist
#print axioms SOA.Quantum.DynamicalBlanket.isMarkovBlanket_trajDist
#print axioms SOA.Quantum.DynamicalBlanket.posteriorExt_trajDist_indep_internal
#print axioms SOA.Quantum.dynamicalBlanket_sensory_indistinguishability
#print axioms SOA.Quantum.dynamicalBlanket_nonvacuity_witness
#print axioms SOA.Quantum.variationalFreeEnergy_eq_klDiv_add_surprisal
#print axioms SOA.Quantum.surprisal_le_variationalFreeEnergy
#print axioms SOA.Quantum.variationalFreeEnergy_eq_surprisal_iff
#print axioms SOA.Quantum.variationalFreeEnergy_binary_witness
#print axioms SOA.Quantum.noSignalling_of_empty_indep
#print axioms SOA.Quantum.cosmological_detection_loophole
#print axioms SOA.Quantum.exists_extLocal_signalling_postSelect
