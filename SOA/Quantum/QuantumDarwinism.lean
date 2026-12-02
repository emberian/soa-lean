import SOA.Quantum.Instrument
import SOA.Quantum.SelfEvidence
import SOA.Quantum.SpectralGeometry
import SOA.Quantum.GaussianMeanWidth

/-!
# Quantum Darwinism, Pointer-Basis Decoherence, and Convex-Hull Redundancy

This module unifies the operational Hilbert-space layer (`SOA.Quantum.Instrument`), the quantum
reference-frame and partial-trace boundary layer (`SOA.Quantum.SelfEvidence`), multipartite shared
classical record tensors (`SOA.Quantum.SpectralGeometry`), and Euclidean Gaussian mean width
(`SOA.Quantum.GaussianMeanWidth`):

1. **Quantum Darwinism Broadcast States & Pointer-Basis Decoherence (`sharedRecord` ↔ `DensityOp` /
   `partialTraceRight`)**:
   * `broadcastVec` and `broadcastState` embed any `p : ProbWeights (Fin q)` along the shared-record
     support of `PartyTensor.sharedRecord S q` across an arbitrary bipartition `(I, Iᶜ)` of observer
     fragment `I : Finset J` versus environment `complCut I = Iᶜ` (with uniform pointer weights
     `ProbWeights.uniform (Fin q)` proportional to `flatteningMatrix I (PartyTensor.sharedRecord S q)`).
   * **`partialTraceRight_broadcastState_eq_pointerMixture`**: whenever `(S \ I).Nonempty` (at least
     one orthogonal copy of the record resides in the traced-out environment `Iᶜ`), tracing out `Iᶜ`
     via `DensityOp.partialTraceRight` kills every off-diagonal interference term
     (`broadcastState_partialTraceRight_offDiag_zero`) and reduces the globally pure broadcast state
     (`purity = 1`) to the classical diagonal pointer mixture `pointerMixture S I p`
     ($\sum_a p_a |a\rangle\langle a|$, with reduced purity $\sum_a p_a^2$).
   * **Sharpness counterpart (`purity_partialTraceRight_broadcastState_eq_one_of_subset` &
     `broadcastState_coherence_persists_of_subset`)**: when `S ⊆ I` (no record copy escapes into
     `Iᶜ`), the reduced state on `I` stays pure (`purity = 1`) and retains nonzero off-diagonal
     quantum coherence $\sqrt{p_a p_b}$ for $a \neq b$.

2. **Intersubjective Pointer Agreement (`POVM` / `bornProb`) & Environment Gauge Invariance**:
   * `observerPointerPOVM` and `jointPointerPOVM` model single-observer and two-observer projective
     computational-basis measurements within `I ∩ S`.
   * **`bornProb_broadcastState_observer`** and **`bornProb_broadcastState_joint`**: every observer
     in `I ∩ S` observes the exact marginal distribution `p a`, and any two observers in `I ∩ S`
     agree with probability `1` (`bornProb = if a = b then p a else 0`, zero disagreement for
     `a ≠ b`).
   * **`broadcastState_env_unitary_decoherence_and_agreement`**: rotating or Stinespring-dilating
     the unrecorded environment by an arbitrary unitary `1_I ⊗ₖ U_E` leaves the observers' reduced
     pointer mixture and all single/joint `bornProb` outcomes strictly invariant.

3. **Zero-Cost Euclidean Convex-Hull Record Duplication (`meanWidth_insert_eq_iff_mem_convexHull`)**:
   * **`euclidean_quantum_darwinism_duplication`** and **`euclidean_quantum_darwinism_range`**:
     connect redundant record copying to Euclidean spectral geometry, packaging the exact convex-hull
     dichotomy (`meanWidth (insert z X) = meanWidth X ↔ z ∈ convexHull ℝ (Set.range x)`) together
     with pointer-basis decoherence, exact `bornProb` marginal reproduction and intersubjective
     agreement for the new observer `z`, and `1 ⊗ U_E` environment gauge invariance, accompanied by
     an explicit 2D interior-midpoint vs exterior-site witness (`midpoint_duplication_witness`).

(Fermionic exterior-algebra CAR operators and Fock-space occupation projectors live in
`SOA.Quantum.FermionicFock`.)

## References

* W. H. Zurek, *Quantum Darwinism*, Nature Physics 5 (2009), 181–188.
* R. Blume-Kohout, W. H. Zurek, *Quantum Darwinism: Entanglement, branches, and the emergent
  classicality of redundant records*, Phys. Rev. A 73 (2006), 062310.
* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026), §5.2.
* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
-/

namespace SOA.Quantum

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder RealInnerProductSpace Kronecker NNReal ENNReal

/-! ## Section 1: Quantum Darwinism Broadcast States and Pointer-Basis Decoherence -/

section BroadcastAndDecoherence

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Canonical global basis multi-index of `PartyTensor.sharedRecord S q` encoding classical pointer
value `a : Fin q` at every site `j ∈ S` (and `0 : Fin 1` off `S`). -/
def recordBasisIdx (S : Finset J) {q : ℕ} (a : Fin q) (j : J) :
    Fin ((PartyTensor.sharedRecord (K := ℂ) S q).dim j) :=
  if hj : j ∈ S then
    ⟨a.1, by simp [PartyTensor.sharedRecord, hj]⟩
  else
    ⟨0, by simp [PartyTensor.sharedRecord, hj]⟩

@[simp]
lemma recordBasisIdx_val_of_mem {S : Finset J} {q : ℕ} (a : Fin q) {j : J} (hj : j ∈ S) :
    (recordBasisIdx S a j).1 = a.1 := by
  simp [recordBasisIdx, hj]

@[simp]
lemma recordBasisIdx_val_of_notMem {S : Finset J} {q : ℕ} (a : Fin q) {j : J} (hj : j ∉ S) :
    (recordBasisIdx S a j).1 = 0 := by
  simp [recordBasisIdx, hj]

/-- Whenever `S` is nonempty, distinct pointer values `a ≠ b` map to distinct global basis indices. -/
theorem recordBasisIdx_injective {S : Finset J} (hS : S.Nonempty) {q : ℕ} :
    Function.Injective (recordBasisIdx S (q := q)) := by
  intro a b hab
  obtain ⟨j₀, hj₀⟩ := hS
  have hj := congrArg (fun f => (f j₀).1) hab
  simp only [recordBasisIdx_val_of_mem _ hj₀] at hj
  exact Fin.ext hj

/-- Every summand of `(PartyTensor.sharedRecord (K := ℂ) S q).coeff α` is the indicator of
`α = recordBasisIdx S a`. -/
theorem sharedRecord_coeff_eq_sum_recordBasisIdx (S : Finset J) (q : ℕ)
    (α : ∀ j : J, Fin ((PartyTensor.sharedRecord (K := ℂ) S q).dim j)) :
    (PartyTensor.sharedRecord (K := ℂ) S q).coeff α =
      ∑ a : Fin q, if α = recordBasisIdx S a then 1 else 0 := by
  rw [PartyTensor.sharedRecord_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hα : α = recordBasisIdx S a
  · subst hα
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj]
  · simp only [hα, ↓reduceIte]
    have hnot : ¬ ∀ j : J, α j = recordBasisIdx S a j := fun hall => hα (funext hall)
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    by_cases hjS : j₀ ∈ S
    · have hne : (α j₀).1 ≠ a.1 := by
        intro heq
        apply hj₀
        apply Fin.ext
        simpa [hjS] using heq
      simp [hjS, hne]
    · exfalso
      apply hj₀
      apply Fin.ext
      have hlt : (α j₀).1 < 1 := by
        simpa [PartyTensor.sharedRecord, hjS] using (α j₀).2
      simp [hjS]
      omega

/-- Restriction of `recordBasisIdx S a` to any party subset / cut `C : Finset J`. -/
def cutBasisIdx (C S : Finset J) {q : ℕ} (a : Fin q) :
    CutIndex C (PartyTensor.sharedRecord (K := ℂ) S q).dim :=
  fun j => recordBasisIdx S a j.1

@[simp]
lemma cutBasisIdx_val_of_mem {C S : Finset J} {q : ℕ} (a : Fin q)
    (j : C) (hjS : j.1 ∈ S) :
    (cutBasisIdx C S a j).1 = a.1 :=
  recordBasisIdx_val_of_mem a hjS

/-- Splitting `recordBasisIdx S a` across `(I, complCut I)` via `mergeCutIndex` factors into exact
agreement on `I` and on `complCut I`. -/
theorem mergeCutIndex_eq_recordBasisIdx_iff (I S : Finset J) {q : ℕ} (a : Fin q)
    (r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
    (c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    mergeCutIndex I r c = recordBasisIdx S a ↔
      r = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a := by
  constructor
  · intro h
    refine ⟨funext fun ⟨j, hj⟩ => ?_, funext fun ⟨j, hj⟩ => ?_⟩
    · have hj_eq := congrFun h j
      simpa [mergeCutIndex, hj, cutBasisIdx] using hj_eq
    · have hj_eq := congrFun h j
      have hj' : j ∉ I := Finset.mem_compl.mp hj
      simpa [mergeCutIndex, hj', cutBasisIdx] using hj_eq
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : j ∈ I <;> simp [mergeCutIndex, hj, cutBasisIdx]

/-- If `S ∩ C` is nonempty (at least one site in `C` holds the record), `cutBasisIdx C S` embeds
`Fin q` injectively into computational basis states of `C`. -/
theorem cutBasisIdx_injective {C S : Finset J} (hSC : (S ∩ C).Nonempty) {q : ℕ} :
    Function.Injective (cutBasisIdx C S (q := q)) := by
  intro a b hab
  obtain ⟨j₀, hj₀⟩ := hSC
  obtain ⟨hjS, hjC⟩ := Finset.mem_inter.mp hj₀
  have hj := congrArg (fun f => (f ⟨j₀, hjC⟩).1) hab
  simp only [cutBasisIdx, recordBasisIdx_val_of_mem _ hjS] at hj
  exact Fin.ext hj

/-- If `S \ I` is nonempty (at least one record copy resides in the environment `Iᶜ`), the
environment pointer states `cutBasisIdx (complCut I) S a` are mutually distinct (hence orthogonal). -/
theorem cutBasisIdx_compl_injective {S I : Finset J} (hEnv : (S \ I).Nonempty) {q : ℕ} :
    Function.Injective (cutBasisIdx (complCut I) S (q := q)) := by
  apply cutBasisIdx_injective
  obtain ⟨e, he⟩ := hEnv
  obtain ⟨heS, heI⟩ := Finset.mem_sdiff.mp he
  exact ⟨e, Finset.mem_inter.mpr ⟨heS, Finset.mem_compl.mpr heI⟩⟩

/-- If `S ⊆ I` (no record copy resides in `Iᶜ`), all environment basis states coincide. -/
theorem cutBasisIdx_compl_subsingleton_of_subset {S I : Finset J} (hsub : S ⊆ I) {q : ℕ} :
    Subsingleton (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) := by
  refine ⟨fun c₁ c₂ => funext fun ⟨j, hj⟩ => Fin.ext ?_⟩
  have hjI : j ∉ I := Finset.mem_compl.mp hj
  have hjS : j ∉ S := fun hs => hjI (hsub hs)
  have h1 : (c₁ ⟨j, hj⟩).1 < 1 := by
    simpa [PartyTensor.sharedRecord, hjS] using (c₁ ⟨j, hj⟩).2
  have h2 : (c₂ ⟨j, hj⟩).1 < 1 := by
    simpa [PartyTensor.sharedRecord, hjS] using (c₂ ⟨j, hj⟩).2
  omega

/-- Amplitude vector of the Quantum Darwinism broadcast state $|\Psi\rangle = \sum_{a < q}
\sqrt{p_a}\,|a\rangle_I \otimes |a\rangle_{I^c}$ on `CutIndex I d × CutIndex (complCut I) d`,
built directly from the computational-basis support of `PartyTensor.sharedRecord S q`. -/
noncomputable def broadcastVec (S I : Finset J) {q : ℕ} (p : ProbWeights (Fin q))
    (rc : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
          CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) : ℂ :=
  ∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
    if mergeCutIndex I rc.1 rc.2 = recordBasisIdx S a then 1 else 0

/-- Factored form of `broadcastVec` separating observer fragment `I` and environment `complCut I`. -/
lemma broadcastVec_eq_sum_cutBasisIdx (S I : Finset J) {q : ℕ} (p : ProbWeights (Fin q))
    (r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
    (c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    broadcastVec S I p (r, c) =
      ∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
        if r = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a then 1 else 0 := by
  unfold broadcastVec
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mergeCutIndex_eq_recordBasisIdx_iff]

/-- **Bridge to `SpectralGeometry.flatteningMatrix`**: for uniform pointer weights
`ProbWeights.uniform (Fin q)`, `broadcastVec` equals `(1 / √q)` times the bipartite flattening
matrix of `PartyTensor.sharedRecord S q` across `(I, Iᶜ)`. -/
theorem broadcastVec_uniform_eq_flatteningMatrix (S I : Finset J) {q : ℕ} [NeZero q]
    (r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
    (c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    broadcastVec S I (ProbWeights.uniform (Fin q)) (r, c) =
      ((1 / Real.sqrt q : ℝ) : ℂ) *
        flatteningMatrix I (PartyTensor.sharedRecord (K := ℂ) S q) r c := by
  rw [flatteningMatrix, sharedRecord_coeff_eq_sum_recordBasisIdx, Finset.mul_sum, broadcastVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ProbWeights.uniform_apply, Fintype.card_fin]
  rw [one_div, Real.sqrt_inv, ← one_div]

/-- Whenever `S` is nonempty and `p : ProbWeights (Fin q)`, `broadcastVec` is a unit vector in
$\mathcal{H}_I \otimes \mathcal{H}_{I^c}$. -/
theorem broadcastVec_normSq_sum {S : Finset J} (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    ∑ rc : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
           CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      Complex.normSq (broadcastVec S I p rc) = 1 := by
  have hinj := recordBasisIdx_injective (q := q) hS
  have hcomp :
      (∑ rc : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
              CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim,
        Complex.normSq (broadcastVec S I p rc)) =
      ∑ α : ∀ j : J, Fin ((PartyTensor.sharedRecord (K := ℂ) S q).dim j),
        Complex.normSq (∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
          if α = recordBasisIdx S a then 1 else 0) :=
    (cutEquiv I (PartyTensor.sharedRecord (K := ℂ) S q).dim).sum_comp
      (fun α => Complex.normSq (∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
        if α = recordBasisIdx S a then 1 else 0))
  rw [hcomp]
  have hpointwise :
      ∀ α : ∀ j : J, Fin ((PartyTensor.sharedRecord (K := ℂ) S q).dim j),
        Complex.normSq (∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
            if α = recordBasisIdx S a then 1 else 0) =
          ∑ a : Fin q, if α = recordBasisIdx S a then p a else 0 := by
    intro α
    by_cases hex : ∃ a : Fin q, α = recordBasisIdx S a
    · obtain ⟨a₀, rfl⟩ := hex
      have h1 : (∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
          if recordBasisIdx S a₀ = recordBasisIdx S a then 1 else 0) =
          (Real.sqrt (p a₀) : ℂ) := by
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro b _ hba
          have hne : recordBasisIdx S a₀ ≠ recordBasisIdx S b := fun h => hba (hinj h).symm
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ a₀) habs
      have h2 : (∑ a : Fin q, if recordBasisIdx S a₀ = recordBasisIdx S a then p a else 0) =
          p a₀ := by
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro b _ hba
          have hne : recordBasisIdx S a₀ ≠ recordBasisIdx S b := fun h => hba (hinj h).symm
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ a₀) habs
      rw [h1, h2, Complex.normSq_ofReal, Real.mul_self_sqrt (p.nonneg a₀)]
    · push Not at hex
      simp [hex]
  simp_rw [hpointwise]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin q,
      (∑ α : ∀ j : J, Fin ((PartyTensor.sharedRecord (K := ℂ) S q).dim j),
        if α = recordBasisIdx S a then p a else 0) = p a := by
    intro a
    rw [Finset.sum_eq_single (recordBasisIdx S a)]
    · simp
    · intro α _ hα; simp [hα]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hinner]
  exact p.sum_eq_one

/-- **Quantum Darwinism Pure Broadcast State (`broadcastState`)**: the pure entangled density
operator $|\Psi\rangle\langle\Psi|$ on $\mathcal{H}_I \otimes \mathcal{H}_{I^c}$ carrying redundant
copies of the $q$-outcome pointer distribution `p` across all parties in `S`. -/
noncomputable def broadcastState (S : Finset J) (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    DensityOp (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
               CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :=
  DensityOp.pureState (broadcastVec S I p) (broadcastVec_normSq_sum hS I p)

/-- The global broadcast state is pure (`purity = 1`). -/
theorem purity_broadcastState (S : Finset J) (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    purity (broadcastState S hS I p) = 1 :=
  purity_pureState _ _

/-- **Classical Diagonal Pointer Mixture (`pointerMixture`)**: the completely decohered classical
ensemble $\sum_{a < q} p_a \,|a\rangle_I\langle a|_I$ on observer fragment `I`. -/
noncomputable def pointerMixture (S I : Finset J) {q : ℕ} (p : ProbWeights (Fin q)) :
    DensityOp (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) :=
  DensityOp.convexSum p (fun a => DensityOp.basisState (cutBasisIdx I S a))

@[simp]
lemma pointerMixture_mat_apply (S I : Finset J) {q : ℕ} (p : ProbWeights (Fin q))
    (r₁ r₂ : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    (pointerMixture S I p).mat r₁ r₂ =
      ∑ a : Fin q, if r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a then (p a : ℂ) else 0 := by
  simp only [pointerMixture, DensityOp.convexSum, Matrix.sum_apply, Matrix.smul_apply,
    DensityOp.basisState_mat_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- **Pointer-Basis Decoherence Theorem (`partialTraceRight_broadcastState_eq_pointerMixture`)**:
whenever `(S \ I).Nonempty` (at least one orthogonal copy of the record resides in the traced-out
environment `complCut I`), tracing out `complCut I` via `DensityOp.partialTraceRight` eliminates
all off-diagonal coherences $a \neq b$ and reduces `broadcastState` to the exact classical diagonal
pointer mixture `pointerMixture S I p`. -/
theorem partialTraceRight_broadcastState_eq_pointerMixture
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    (broadcastState S hS I p).partialTraceRight = pointerMixture S I p := by
  have hinj_env := cutBasisIdx_compl_injective (q := q) hEnv
  ext r₁ r₂
  rw [pointerMixture_mat_apply]
  simp only [DensityOp.partialTraceRight, SOA.Quantum.partialTraceRight, broadcastState,
    DensityOp.pureState, vecMulVec_apply, Pi.star_apply, broadcastVec_eq_sum_cutBasisIdx]
  have hinner :
      ∀ c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim,
        (∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
            if r₁ = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a then 1 else 0) *
          (starRingEnd ℂ) (∑ b : Fin q, (Real.sqrt (p b) : ℂ) *
            if r₂ = cutBasisIdx I S b ∧ c = cutBasisIdx (complCut I) S b then (1 : ℂ) else 0) =
        ∑ a : Fin q, ∑ b : Fin q,
          ((Real.sqrt (p a) : ℂ) * (Real.sqrt (p b) : ℂ)) *
            (if (r₁ = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a) ∧
                (r₂ = cutBasisIdx I S b ∧ c = cutBasisIdx (complCut I) S b)
              then 1 else 0) := by
    intro c
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal, apply_ite (starRingEnd ℂ), map_one, map_zero]
    by_cases h1 : r₁ = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a <;>
      by_cases h2 : r₂ = cutBasisIdx I S b ∧ c = cutBasisIdx (complCut I) S b <;>
      simp [h1, h2]
  change (∑ c, (∑ a, (Real.sqrt (p a) : ℂ) *
      if r₁ = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a then 1 else 0) *
    (starRingEnd ℂ) (∑ b, (Real.sqrt (p b) : ℂ) *
      if r₂ = cutBasisIdx I S b ∧ c = cutBasisIdx (complCut I) S b then (1 : ℂ) else 0)) = _
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (cutBasisIdx (complCut I) S a)]
    · simp only [and_true]
      by_cases hr : r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a
      · simp [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg a)]
      · simp [hr]
    · intro c _ hca
      simp [hca]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro b _ hba
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hca : c = cutBasisIdx (complCut I) S a
    · have hcb : c ≠ cutBasisIdx (complCut I) S b := fun hcb =>
        hba (hinj_env (hca.symm.trans hcb)).symm
      simp [hcb]
    · simp [hca]
  · intro habs; exact absurd (Finset.mem_univ a) habs

/-- **Exact Off-Diagonal Decoherence**: when `(S \ I).Nonempty`, every off-diagonal entry `r₁ ≠ r₂`
of `(broadcastState S hS I p).partialTraceRight` vanishes identically. -/
theorem broadcastState_partialTraceRight_offDiag_zero
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q))
    {r₁ r₂ : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim} (hne : r₁ ≠ r₂) :
    ((broadcastState S hS I p).partialTraceRight).mat r₁ r₂ = 0 := by
  rw [partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p, pointerMixture_mat_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hn : ¬ (r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a) := by
    rintro ⟨h1, h2⟩
    exact hne (h1.trans h2.symm)
  simp [hn]

/-- When `(S ∩ I).Nonempty` and `(S \ I).Nonempty`, the reduced purity on observer fragment `I`
equals the classical collision purity $\sum_a p_a^2$. -/
theorem purity_partialTraceRight_broadcastState
    {S I : Finset J} (hS : S.Nonempty) (hObs : (S ∩ I).Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    purity ((broadcastState S hS I p).partialTraceRight) = ∑ a : Fin q, p a ^ 2 := by
  have hinj := cutBasisIdx_injective (q := q) hObs
  rw [partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p]
  unfold purity
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p).mat * (pointerMixture S I p).mat) r r =
        ∑ a : Fin q, if r = cutBasisIdx I S a then ((p a ^ 2 : ℝ) : ℂ) else 0 := by
    intro r
    rw [Matrix.mul_apply]
    by_cases hex : ∃ a : Fin q, r = cutBasisIdx I S a
    · obtain ⟨a₀, rfl⟩ := hex
      rw [Finset.sum_eq_single (cutBasisIdx I S a₀)]
      · have hentry : (pointerMixture S I p).mat
            (cutBasisIdx I S a₀) (cutBasisIdx I S a₀) = (p a₀ : ℂ) := by
          rw [pointerMixture_mat_apply, Finset.sum_eq_single a₀]
          · simp
          · intro b _ hba
            have hne : cutBasisIdx I S a₀ ≠ cutBasisIdx I S b := fun h => hba (hinj h).symm
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ a₀) habs
        rw [hentry]
        symm
        rw [Finset.sum_eq_single a₀]
        · simp [sq]
        · intro b _ hba
          have hne : cutBasisIdx I S a₀ ≠ cutBasisIdx I S b := fun h => hba (hinj h).symm
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ a₀) habs
      · intro r' _ hr'
        have h0 : (pointerMixture S I p).mat (cutBasisIdx I S a₀) r' = 0 := by
          rw [pointerMixture_mat_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hn : ¬ (cutBasisIdx I S a₀ = cutBasisIdx I S b ∧ r' = cutBasisIdx I S b) := by
            rintro ⟨h1, h2⟩
            exact hr' (h2.trans h1.symm)
          simp [hn]
        rw [h0, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · push Not at hex
      have h0 : ∑ r', (pointerMixture S I p).mat r r' *
          (pointerMixture S I p).mat r' r = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hl : (pointerMixture S I p).mat r r' = 0 := by
          rw [pointerMixture_mat_apply]
          refine Finset.sum_eq_zero fun b _ => by simp [hex b]
        rw [hl, zero_mul]
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun b _ => by simp [hex b]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Finset.sum_comm]
  have hcol : ∀ a : Fin q,
      (∑ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
        if r = cutBasisIdx I S a then ((p a ^ 2 : ℝ) : ℂ) else 0) = ((p a ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Finset.sum_eq_single (cutBasisIdx I S a)]
    · simp
    · intro r _ hr; simp [hr]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hcol, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- **Sharpness / Negative Counterpart (`purity_partialTraceRight_broadcastState_eq_one_of_subset`)**:
if `S ⊆ I` (no copy of the record escapes into `complCut I`), tracing out `complCut I` does **not**
decohere the superposition: the reduced state on `I` remains pure (`purity = 1`). -/
theorem purity_partialTraceRight_broadcastState_eq_one_of_subset
    {S I : Finset J} (hS : S.Nonempty) (hsub : S ⊆ I)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    purity ((broadcastState S hS I p).partialTraceRight) = 1 := by
  have hsub_env := cutBasisIdx_compl_subsingleton_of_subset (q := q) hsub
  let c₀ : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim :=
    fun j =>
      have hjI : j.1 ∉ I := Finset.mem_compl.mp j.2
      have hjS : j.1 ∉ S := fun hs => hjI (hsub hs)
      ⟨0, by simp [PartyTensor.sharedRecord, hjS]⟩
  have huniq : ∀ c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim, c = c₀ :=
    fun c => hsub_env.elim c c₀
  let ψI : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim → ℂ :=
    fun r => broadcastVec S I p (r, c₀)
  have hψI : ∑ r, Complex.normSq (ψI r) = 1 := by
    have hnorm := broadcastVec_normSq_sum hS I p
    rw [Fintype.sum_prod_type] at hnorm
    have hrow : ∀ r,
        (∑ c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim,
          Complex.normSq (broadcastVec S I p (r, c))) = Complex.normSq (ψI r) := by
      intro r
      rw [Finset.sum_eq_single c₀]
      · intro c _ hc; exact absurd (huniq c) hc
      · intro habs; exact absurd (Finset.mem_univ c₀) habs
    simpa only [hrow] using hnorm
  have hpt : (broadcastState S hS I p).partialTraceRight = DensityOp.pureState ψI hψI := by
    ext r₁ r₂
    simp only [DensityOp.partialTraceRight, SOA.Quantum.partialTraceRight, broadcastState,
      DensityOp.pureState, vecMulVec_apply, Pi.star_apply, ψI]
    rw [Finset.sum_eq_single c₀]
    · intro c _ hc; exact absurd (huniq c) hc
    · intro habs; exact absurd (Finset.mem_univ c₀) habs
  rw [hpt]
  exact purity_pureState ψI hψI

/-- **Off-Diagonal Quantum Coherence Persists Without Environment Record**: when `S ⊆ I`, for any
two distinct outcomes `a ≠ b` with positive weights `0 < p a` and `0 < p b`, the off-diagonal
matrix element between `cutBasisIdx I S a` and `cutBasisIdx I S b` is $\sqrt{p_a p_b} \neq 0$. -/
theorem broadcastState_coherence_persists_of_subset
    {S I : Finset J} (hS : S.Nonempty) (hsub : S ⊆ I)
    {q : ℕ} (p : ProbWeights (Fin q))
    {a b : Fin q} (hpa : 0 < p a) (hpb : 0 < p b) :
    ((broadcastState S hS I p).partialTraceRight).mat
        (cutBasisIdx I S a) (cutBasisIdx I S b) =
      (Real.sqrt (p a * p b) : ℂ) ∧
    ((broadcastState S hS I p).partialTraceRight).mat
        (cutBasisIdx I S a) (cutBasisIdx I S b) ≠ 0 := by
  have hsub_env := cutBasisIdx_compl_subsingleton_of_subset (q := q) hsub
  have hObs : (S ∩ I).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hS
    exact ⟨j₀, Finset.mem_inter.mpr ⟨hj₀, hsub hj₀⟩⟩
  have hinj := cutBasisIdx_injective (q := q) hObs
  let c₀ := cutBasisIdx (complCut I) S a
  have hval : ∀ x : Fin q,
      broadcastVec S I p (cutBasisIdx I S x, c₀) = (Real.sqrt (p x) : ℂ) := by
    intro x
    rw [broadcastVec_eq_sum_cutBasisIdx, Finset.sum_eq_single x]
    · have hc : c₀ = cutBasisIdx (complCut I) S x := hsub_env.elim _ _
      simp [hc]
    · intro y _ hyx
      have hne : cutBasisIdx I S x ≠ cutBasisIdx I S y := fun h => hyx (hinj h).symm
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ x) habs
  have hentry :
      ((broadcastState S hS I p).partialTraceRight).mat
        (cutBasisIdx I S a) (cutBasisIdx I S b) =
      (Real.sqrt (p a * p b) : ℂ) := by
    simp only [DensityOp.partialTraceRight, SOA.Quantum.partialTraceRight, broadcastState,
      DensityOp.pureState, vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single c₀]
    · rw [hval a, hval b, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.sqrt_mul (p.nonneg a)]
    · intro c _ hc; exact absurd (hsub_env.elim c c₀) hc
    · intro habs; exact absurd (Finset.mem_univ c₀) habs
  refine ⟨hentry, ?_⟩
  rw [hentry, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.mpr (mul_pos hpa hpb)).ne'

end BroadcastAndDecoherence

/-! ## Section 2: Intersubjective Pointer Agreement and Environment Gauge Invariance -/

section IntersubjectiveAgreementAndGaugeInvariance

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Local computational-basis pointer `POVM` read by observer `j ∈ I` (`j ∈ S`) on fragment `I`. -/
def observerPointerPOVM {S I : Finset J} {q : ℕ} {j : J} (hjI : j ∈ I) (_hjS : j ∈ S) :
    POVM (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) (Fin q) where
  effect a := Matrix.diagonal fun r => if (r ⟨j, hjI⟩).1 = a.1 then 1 else 0
  posSemidef a := PosSemidef.diagonal fun r => by
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by
    ext r₁ r₂
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      have hlt : (r₁ ⟨j, hjI⟩).1 < q := by
        simpa [PartyTensor.sharedRecord, _hjS] using (r₁ ⟨j, hjI⟩).2
      let a₀ : Fin q := ⟨(r₁ ⟨j, hjI⟩).1, hlt⟩
      rw [Finset.sum_eq_single a₀]
      · simp [a₀]
      · intro b _ hb
        have hne : (r₁ ⟨j, hjI⟩).1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
        simp [hne]
      · intro habs; exact absurd (Finset.mem_univ a₀) habs
    · simp [hr]

theorem observerPointerPOVM_isProjective {S I : Finset J} {q : ℕ} {j : J}
    (hjI : j ∈ I) (hjS : j ∈ S) :
    (observerPointerPOVM (q := q) hjI hjS).IsProjective := by
  intro a b
  ext r₁ r₂
  simp only [observerPointerPOVM, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases hval : (r₁ ⟨j, hjI⟩).1 = a.1 <;> simp [hval]
    · simp [hr]
  · by_cases hr : r₁ = r₂
    · subst hr
      simp only [hab, ↓reduceIte, Matrix.zero_apply, Matrix.diagonal_apply_eq]
      split_ifs
      · exfalso
        exact hab (Fin.ext (by omega))
      · ring
      · ring
      · ring
    · simp [hab, hr]

/-- Joint pointer `POVM` simultaneously measuring observers `j₁ ∈ I ∩ S` and `j₂ ∈ I ∩ S` in their
computational pointer bases. -/
def jointPointerPOVM {S I : Finset J} {q : ℕ} {j₁ j₂ : J}
    (hj₁I : j₁ ∈ I) (_hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (_hj₂S : j₂ ∈ S) :
    POVM (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) (Fin q × Fin q) where
  effect ab := Matrix.diagonal fun r =>
    if (r ⟨j₁, hj₁I⟩).1 = ab.1.1 ∧ (r ⟨j₂, hj₂I⟩).1 = ab.2.1 then 1 else 0
  posSemidef ab := PosSemidef.diagonal fun r => by
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by
    ext r₁ r₂
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      have hlt₁ : (r₁ ⟨j₁, hj₁I⟩).1 < q := by
        simpa [PartyTensor.sharedRecord, _hj₁S] using (r₁ ⟨j₁, hj₁I⟩).2
      have hlt₂ : (r₁ ⟨j₂, hj₂I⟩).1 < q := by
        simpa [PartyTensor.sharedRecord, _hj₂S] using (r₁ ⟨j₂, hj₂I⟩).2
      let ab₀ : Fin q × Fin q := (⟨(r₁ ⟨j₁, hj₁I⟩).1, hlt₁⟩, ⟨(r₁ ⟨j₂, hj₂I⟩).1, hlt₂⟩)
      rw [Finset.sum_eq_single ab₀]
      · simp [ab₀]
      · intro ab _ hab
        have hn : ¬ ((r₁ ⟨j₁, hj₁I⟩).1 = ab.1.1 ∧ (r₁ ⟨j₂, hj₂I⟩).1 = ab.2.1) := by
          rintro ⟨h1, h2⟩
          exact hab (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        simp [hn]
      · intro habs; exact absurd (Finset.mem_univ ab₀) habs
    · simp [hr]

theorem jointPointerPOVM_isProjective {S I : Finset J} {q : ℕ} {j₁ j₂ : J}
    (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S) :
    (jointPointerPOVM (q := q) hj₁I hj₁S hj₂I hj₂S).IsProjective := by
  intro ab₁ ab₂
  ext r₁ r₂
  simp only [jointPointerPOVM, Matrix.diagonal_mul_diagonal]
  by_cases hab : ab₁ = ab₂
  · subst hab
    by_cases hr : r₁ = r₂
    · subst hr
      by_cases hc : (r₁ ⟨j₁, hj₁I⟩).1 = ab₁.1.1 ∧ (r₁ ⟨j₂, hj₂I⟩).1 = ab₁.2.1 <;> simp [hc]
    · simp [hr]
  · by_cases hr : r₁ = r₂
    · subst hr
      simp only [hab, ↓reduceIte, Matrix.zero_apply, Matrix.diagonal_apply_eq]
      split_ifs with h1 h2
      · exfalso
        exact hab (Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2)))
      · ring
      · ring
      · ring
    · simp [hab, hr]

/-- Every observer `j ∈ I ∩ S` measuring `pointerMixture S I p` in the pointer basis observes the
exact marginal distribution `p a`. -/
theorem bornProb_pointerMixture_observer {S I : Finset J} {q : ℕ} (p : ProbWeights (Fin q))
    {j : J} (hjI : j ∈ I) (hjS : j ∈ S) (a : Fin q) :
    bornProb (pointerMixture S I p) (observerPointerPOVM hjI hjS) a = p a := by
  unfold bornProb
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p).mat * observerPointerPOVM hjI hjS a) r r =
        if r = cutBasisIdx I S a then (p a : ℂ) else 0 := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [observerPointerPOVM, Matrix.diagonal_apply, ↓reduceIte, pointerMixture_mat_apply]
      by_cases hra : (r ⟨j, hjI⟩).1 = a.1
      · simp only [hra, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          have hne : r ≠ cutBasisIdx I S b := by
            intro hr_eq
            have hv := congrArg (fun f => (f ⟨j, hjI⟩).1) hr_eq
            rw [cutBasisIdx_val_of_mem (C := I) (S := S) b ⟨j, hjI⟩ hjS] at hv
            exact hba (Fin.ext (hra.symm.trans hv)).symm
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ a) habs
      · simp [hra]
        intro hreq
        have hv := congrArg (fun f => (f ⟨j, hjI⟩).1) hreq
        rw [cutBasisIdx_val_of_mem (C := I) (S := S) a ⟨j, hjI⟩ hjS] at hv
        exact absurd hv hra
    · intro r' _ hr'
      rw [observerPointerPOVM]
      dsimp only
      rw [Matrix.diagonal_apply_ne _ hr', mul_zero]
    · intro habs; exact absurd (Finset.mem_univ r) habs
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Finset.sum_eq_single (cutBasisIdx I S a)]
  · simp
  · intro r _ hr; simp [hr]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Pairwise Intersubjective Pointer Agreement on `pointerMixture`**: any two observers
`j₁, j₂ ∈ I ∩ S` jointly observe `(a, b)` with probability `p a` when `a = b` and `0` when
`a ≠ b`. -/
theorem bornProb_pointerMixture_joint {S I : Finset J} {q : ℕ} (p : ProbWeights (Fin q))
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    (a b : Fin q) :
    bornProb (pointerMixture S I p) (jointPointerPOVM hj₁I hj₁S hj₂I hj₂S) (a, b) =
      if a = b then p a else 0 := by
  unfold bornProb
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p).mat * jointPointerPOVM hj₁I hj₁S hj₂I hj₂S (a, b)) r r =
        if a = b ∧ r = cutBasisIdx I S a then (p a : ℂ) else 0 := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [jointPointerPOVM, Matrix.diagonal_apply, ↓reduceIte, pointerMixture_mat_apply]
      by_cases hc : (r ⟨j₁, hj₁I⟩).1 = a.1 ∧ (r ⟨j₂, hj₂I⟩).1 = b.1
      · simp only [hc, and_self, ↓reduceIte, mul_one]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa
            have hne : r ≠ cutBasisIdx I S x := by
              intro hr_eq
              have hv := congrArg (fun f => (f ⟨j₁, hj₁I⟩).1) hr_eq
              rw [cutBasisIdx_val_of_mem (C := I) (S := S) x ⟨j₁, hj₁I⟩ hj₁S] at hv
              exact hxa (Fin.ext (hc.1.symm.trans hv)).symm
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ a) habs
        · simp only [hab, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : r ≠ cutBasisIdx I S x := by
            intro hr_eq
            have hv₁ := congrArg (fun f => (f ⟨j₁, hj₁I⟩).1) hr_eq
            have hv₂ := congrArg (fun f => (f ⟨j₂, hj₂I⟩).1) hr_eq
            rw [cutBasisIdx_val_of_mem (C := I) (S := S) x ⟨j₁, hj₁I⟩ hj₁S] at hv₁
            rw [cutBasisIdx_val_of_mem (C := I) (S := S) x ⟨j₂, hj₂I⟩ hj₂S] at hv₂
            exact hab (Fin.ext ((hc.1.symm.trans hv₁).trans (hc.2.symm.trans hv₂).symm))
          simp [hne]
      · simp only [hc, ↓reduceIte, mul_zero]
        by_cases hab : a = b
        · subst hab
          have hne : r ≠ cutBasisIdx I S a := by
            intro hr_eq
            apply hc
            rw [hr_eq]
            exact ⟨cutBasisIdx_val_of_mem a _ hj₁S, cutBasisIdx_val_of_mem a _ hj₂S⟩
          simp [hne]
        · simp [hab]
    · intro r' _ hr'
      rw [jointPointerPOVM]
      dsimp only
      rw [Matrix.diagonal_apply_ne _ hr', mul_zero]
    · intro habs; exact absurd (Finset.mem_univ r) habs
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (cutBasisIdx I S a)]
    · simp
    · intro r _ hr; simp [hr]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp [hab]

/-- **Single-Observer Marginal on `broadcastState`**: when `(S \ I).Nonempty`, every observer
`j ∈ I ∩ S` measuring the global broadcast state observes `p a`. -/
theorem bornProb_broadcastState_observer {S I : Finset J}
    (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q))
    {j : J} (hjI : j ∈ I) (hjS : j ∈ S) (a : Fin q) :
    bornProb (broadcastState S hS I p)
      ((observerPointerPOVM hjI hjS).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) a = p a := by
  rw [bornProb_liftLeft_eq_partialTraceRight,
    partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p,
    bornProb_pointerMixture_observer]

/-- **Intersubjective Pointer Agreement on `broadcastState`**: when `(S \ I).Nonempty`, any two
observers `j₁, j₂ ∈ I ∩ S` measuring `broadcastState` agree with probability `1` (`bornProb = p a`
for `a = b`, and `0` for `a ≠ b`). -/
theorem bornProb_broadcastState_joint {S I : Finset J}
    (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q))
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    (a b : Fin q) :
    bornProb (broadcastState S hS I p)
      ((jointPointerPOVM hj₁I hj₁S hj₂I hj₂S).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) (a, b) =
      if a = b then p a else 0 := by
  rw [bornProb_liftLeft_eq_partialTraceRight,
    partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p,
    bornProb_pointerMixture_joint]

/-- Explicit zero-disagreement corollary (`a ≠ b → bornProb = 0`). -/
theorem bornProb_broadcastState_disagreement_zero {S I : Finset J}
    (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q))
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    {a b : Fin q} (hne : a ≠ b) :
    bornProb (broadcastState S hS I p)
      ((jointPointerPOVM hj₁I hj₁S hj₂I hj₂S).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) (a, b) = 0 := by
  simp [bornProb_broadcastState_joint hS hEnv p hj₁I hj₁S hj₂I hj₂S a b, hne]

/-- Lifting an environment unitary `U_E * U_Eᴴ = 1` trivially across observer space `m` yields a
global unitary `1_m ⊗ₖ U_E`. -/
theorem kronecker_one_left_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    {U_E : Matrix k k ℂ} (hU : U_E * U_Eᴴ = 1) :
    ((1 : Matrix m m ℂ) ⊗ₖ U_E) * ((1 : Matrix m m ℂ) ⊗ₖ U_E)ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, hU,
    one_kronecker_one]

/-- **Stinespring / Unitary Environment Gauge Invariance of `DensityOp.partialTraceRight`**:
conjugating any bipartite state `ρ : DensityOp (m × k₁)` by `1_m ⊗ₖ V_E` along any bulk isometry
`V_E : Matrix k₂ k₁ ℂ` (`V_Eᴴ * V_E = 1`) leaves the observer's reduced `DensityOp` strictly
unchanged. -/
theorem partialTraceRight_conjIsometry_env {m k₁ k₂ : Type*}
    [Fintype m] [DecidableEq m] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (ρ : DensityOp (m × k₁)) {V_E : Matrix k₂ k₁ ℂ} (hV : V_Eᴴ * V_E = 1) :
    (ρ.conjIsometry ((1 : Matrix m m ℂ) ⊗ₖ V_E) (kronecker_one_left_isometry hV)).partialTraceRight =
      ρ.partialTraceRight := by
  ext i j
  exact congrFun (congrFun (partialTraceRight_bulk_isometry hV ρ.mat) i) j

/-- Unitary specialisation: local basis rotations `1_m ⊗ₖ U_E` on the unrecorded environment leave
every observer's reduced `DensityOp` strictly invariant. -/
theorem partialTraceRight_conjUnitary_env {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (ρ : DensityOp (m × k)) {U_E : Matrix k k ℂ} (hU : U_E * U_Eᴴ = 1) :
    (ρ.conjUnitary ((1 : Matrix m m ℂ) ⊗ₖ U_E) (kronecker_one_left_unitary hU)).partialTraceRight =
      ρ.partialTraceRight :=
  partialTraceRight_conjIsometry_env ρ (mul_eq_one_comm.mp hU)

/-- Local basis rotations `1_m ⊗ₖ U_E` on the unrecorded environment leave every observer's
`bornProb` strictly invariant for every observer `POVM`. -/
theorem bornProb_conjUnitary_env {m k α : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype α]
    (ρ : DensityOp (m × k)) {U_E : Matrix k k ℂ} (hU : U_E * U_Eᴴ = 1)
    (E : POVM m α) (a : α) :
    bornProb (ρ.conjUnitary ((1 : Matrix m m ℂ) ⊗ₖ U_E) (kronecker_one_left_unitary hU))
      (E.liftLeft k) a = bornProb ρ (E.liftLeft k) a := by
  rw [bornProb_liftLeft_eq_partialTraceRight, bornProb_liftLeft_eq_partialTraceRight,
    partialTraceRight_conjUnitary_env ρ hU]

/-- **Environment Basis-Rotation Invariance of Quantum Darwinism
(`broadcastState_env_unitary_decoherence_and_agreement`)**:
even after scrambling the unrecorded environment `complCut I` by an *arbitrary* unitary `U_E`,
the observers in `I` still obtain the exact diagonal `pointerMixture S I p` and exact
intersubjective `bornProb` consensus. -/
theorem broadcastState_env_unitary_decoherence_and_agreement
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q))
    (U_E : Matrix (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                  (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ)
    (hU : U_E * U_Eᴴ = 1) :
    let ρ' := (broadcastState S hS I p).conjUnitary
      ((1 : Matrix (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                   (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ) ⊗ₖ U_E)
      (kronecker_one_left_unitary hU)
    ρ'.partialTraceRight = pointerMixture S I p ∧
      (∀ {j : J} (hjI : j ∈ I) (hjS : j ∈ S) (a : Fin q),
        bornProb ρ' ((observerPointerPOVM hjI hjS).liftLeft _) a = p a) ∧
      (∀ {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
        (a b : Fin q),
        bornProb ρ' ((jointPointerPOVM hj₁I hj₁S hj₂I hj₂S).liftLeft _) (a, b) =
          if a = b then p a else 0) := by
  intro ρ'
  refine ⟨?_, fun hjI hjS a => ?_, fun hj₁I hj₁S hj₂I hj₂S a b => ?_⟩
  · dsimp only [ρ']
    rw [partialTraceRight_conjUnitary_env _ hU,
      partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p]
  · dsimp only [ρ']
    rw [bornProb_conjUnitary_env _ hU, bornProb_broadcastState_observer hS hEnv p]
  · dsimp only [ρ']
    rw [bornProb_conjUnitary_env _ hU, bornProb_broadcastState_joint hS hEnv p]

end IntersubjectiveAgreementAndGaugeInvariance

/-! ## Section 3: Euclidean Convex-Hull Record Duplication and Quantum Darwinism Synthesis -/

section EuclideanConvexHullDarwinism

/-- **Euclidean Convex-Hull Redundant-Record Theorem (`euclidean_quantum_darwinism_duplication`)**:
given existing observers `I : Finset J` (`I.Nonempty`, `I ⊆ S`) at Euclidean sites
`pos : J → EuclideanSpace ℝ (Fin D)`, a new observer `j_new ∈ S` at `pos j_new`, and at least one
unrecorded environment copy `(S \ insert j_new I).Nonempty`:
1. **Zero marginal Euclidean record cost iff convex-hull interpolation**:
   `meanWidth ((insert j_new I).image pos) = meanWidth (I.image pos)` iff
   `pos j_new ∈ convexHull ℝ (pos '' (I : Set J))`;
2. **Pointer-basis decoherence**: tracing out the remaining environment reduces the broadcast state
   on `insert j_new I` to the classical diagonal mixture `pointerMixture S (insert j_new I) p`;
3. **Marginal & intersubjective agreement**: the new observer `j_new` observes `bornProb = p a` and
   agrees (`bornProb = 0` for `a ≠ b`) with *every* existing observer `j ∈ I`;
4. **Environment gauge invariance**: all of the above are strictly invariant under arbitrary local
   unitaries `1 ⊗ U_E` on the unrecorded environment. -/
theorem euclidean_quantum_darwinism_duplication
    {D : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (pos : J → EuclideanSpace ℝ (Fin D))
    {S I : Finset J} (hI : I.Nonempty) (hIS : I ⊆ S)
    {j_new : J} (hj_new : j_new ∈ S)
    (hEnv : (S \ insert j_new I).Nonempty)
    {q : ℕ} (p : ProbWeights (Fin q)) :
    let hS : S.Nonempty := ⟨j_new, hj_new⟩
    let I' : Finset J := insert j_new I
    let ρ := broadcastState S hS I' p
    (meanWidth (I'.image pos) ((Finset.insert_nonempty j_new I).image pos) =
        meanWidth (I.image pos) (hI.image pos) ↔
      pos j_new ∈ convexHull ℝ (pos '' (I : Set J))) ∧
    ρ.partialTraceRight = pointerMixture S I' p ∧
    (∀ a : Fin q,
      bornProb ρ ((observerPointerPOVM (Finset.mem_insert_self j_new I) hj_new).liftLeft _) a =
        p a) ∧
    (∀ {j : J} (hj : j ∈ I) (a b : Fin q),
      bornProb ρ ((jointPointerPOVM (Finset.mem_insert_self j_new I) hj_new
        (Finset.mem_insert_of_mem hj) (hIS hj)).liftLeft _) (a, b) =
        if a = b then p a else 0) ∧
    (∀ (U_E : Matrix (CutIndex (complCut I') (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                     (CutIndex (complCut I') (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ)
      (hU : U_E * U_Eᴴ = 1),
      (ρ.conjUnitary (1 ⊗ₖ U_E) (kronecker_one_left_unitary hU)).partialTraceRight =
        pointerMixture S I' p) := by
  intro hS I' ρ
  have himg_ins : I'.image pos = insert (pos j_new) (I.image pos) := by
    simp [I', Finset.image_insert]
  have hmw_congr :
      meanWidth (I'.image pos) ((Finset.insert_nonempty j_new I).image pos) =
        meanWidth (insert (pos j_new) (I.image pos))
          (Finset.insert_nonempty (pos j_new) (I.image pos)) := by
    congr 1
  have hcoe : ((I.image pos : Finset (EuclideanSpace ℝ (Fin D))) :
      Set (EuclideanSpace ℝ (Fin D))) = pos '' (I : Set J) := by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hmw_congr, meanWidth_insert_eq_iff_mem_convexHull (I.image pos) (hI.image pos) (pos j_new),
      hcoe]
  · exact partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p
  · intro a
    exact bornProb_broadcastState_observer hS hEnv p
      (Finset.mem_insert_self j_new I) hj_new a
  · intro j hj a b
    exact bornProb_broadcastState_joint hS hEnv p
      (Finset.mem_insert_self j_new I) hj_new (Finset.mem_insert_of_mem hj) (hIS hj) a b
  · intro U_E hU
    exact (broadcastState_env_unitary_decoherence_and_agreement hS hEnv p U_E hU).1

/-- Canonical party space `(Option ι) ⊕ Unit` for `ι`-indexed existing observers (`Sum.inl (some i)`
at `x i`), a new observer (`Sum.inl none` at `z`), and an unrecorded environment (`Sum.inr ()`). -/
abbrev DuplicationParty (ι : Type*) := Option ι ⊕ Unit

/-- Observer cut `{Sum.inl o | o : Option ι}` containing both the existing observers `ι` and the
new observer `none`, excluding the environment `Sum.inr ()`. -/
def dupObserverCut (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (DuplicationParty ι) :=
  Finset.univ.filter fun p => p.isLeft = true

/-- **Parametric `Set.range` Synthesis (`euclidean_quantum_darwinism_range`)**:
for any nonempty finite family of existing observer sites `x : ι → EuclideanSpace ℝ (Fin D)` and any
candidate new observer location `z : EuclideanSpace ℝ (Fin D)`, redundant copying onto `z` incurs
zero additional Gaussian mean width (`meanWidth (insert z X) = meanWidth X`) iff
`z ∈ convexHull ℝ (Set.range x)`, while tracing out the unrecorded environment `Sum.inr ()` yields
pointer-basis decoherence and exact `bornProb` consensus between `z` and every `i : ι`. -/
theorem euclidean_quantum_darwinism_range
    {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → EuclideanSpace ℝ (Fin D)) (z : EuclideanSpace ℝ (Fin D))
    {q : ℕ} (p : ProbWeights (Fin q)) :
    let X : Finset (EuclideanSpace ℝ (Fin D)) := Finset.univ.image x
    let hX : X.Nonempty := Finset.univ_nonempty.image x
    let S : Finset (DuplicationParty ι) := Finset.univ
    let hS : S.Nonempty := ⟨Sum.inr (), Finset.mem_univ _⟩
    let I' : Finset (DuplicationParty ι) := dupObserverCut ι
    let hzI' : (Sum.inl none : DuplicationParty ι) ∈ I' := by simp [I', dupObserverCut]
    let hzS : (Sum.inl none : DuplicationParty ι) ∈ S := Finset.mem_univ _
    let ρ := broadcastState S hS I' p
    (meanWidth (insert z X) (Finset.insert_nonempty z X) = meanWidth X hX ↔
      z ∈ convexHull ℝ (Set.range x)) ∧
    ρ.partialTraceRight = pointerMixture S I' p ∧
    (∀ a : Fin q,
      bornProb ρ ((observerPointerPOVM hzI' hzS).liftLeft _) a = p a) ∧
    (∀ (i : ι) (a b : Fin q),
      bornProb ρ ((jointPointerPOVM hzI' hzS
        (by simp [I', dupObserverCut] : (Sum.inl (some i) : DuplicationParty ι) ∈ I')
        (Finset.mem_univ _)).liftLeft _) (a, b) =
        if a = b then p a else 0) ∧
    (∀ (U_E : Matrix (CutIndex (complCut I') (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                     (CutIndex (complCut I') (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ)
      (hU : U_E * U_Eᴴ = 1),
      (ρ.conjUnitary (1 ⊗ₖ U_E) (kronecker_one_left_unitary hU)).partialTraceRight =
        pointerMixture S I' p) := by
  intro X hX S hS I' hzI' hzS ρ
  have hEnv : (S \ I').Nonempty :=
    ⟨Sum.inr (), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [I', dupObserverCut]⟩⟩
  have hcoe : (X : Set (EuclideanSpace ℝ (Fin D))) = Set.range x := by
    simp [X]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [meanWidth_insert_eq_iff_mem_convexHull X hX z, hcoe]
  · exact partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p
  · intro a
    exact bornProb_broadcastState_observer hS hEnv p hzI' hzS a
  · intro i a b
    exact bornProb_broadcastState_joint hS hEnv p hzI' hzS _ (Finset.mem_univ _) a b
  · intro U_E hU
    exact (broadcastState_env_unitary_decoherence_and_agreement hS hEnv p U_E hU).1

/-- **Concrete 2D Non-Vacuity & Sharpness Witness (`midpoint_duplication_witness`)**:
for two existing observers in `ℝ²` at `0` and `2 e₀` (`meanWidth = 2`), placing a third observer at
the midpoint `e₀ ∈ convexHull ℝ {0, 2 e₀}` incurs **zero** marginal Euclidean record cost
(`meanWidth = 2`), whereas placing a third observer outside the segment at `3 e₀` strictly increases
the record cost (`meanWidth = 3 > 2`), while a biased `(1/3, 2/3)` binary broadcast state decoheres
to `purity = 5/9 < 1` with zero intersubjective disagreement. -/
theorem midpoint_duplication_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => if i = 0 then 0 else (2 : ℝ) • e₀
    let X : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image x
    let hX : X.Nonempty := Finset.univ_nonempty.image x
    let p : ProbWeights (Fin 2) :=
      { w := fun a => if a = 0 then 1 / 3 else 2 / 3
        nonneg := fun a => by fin_cases a <;> norm_num
        sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
    let S : Finset (DuplicationParty (Fin 2)) := Finset.univ
    let hS : S.Nonempty := ⟨Sum.inr (), Finset.mem_univ _⟩
    let I' : Finset (DuplicationParty (Fin 2)) := dupObserverCut (Fin 2)
    let ρ := broadcastState S hS I' p
    meanWidth X hX = 2 ∧
      meanWidth (insert e₀ X) (Finset.insert_nonempty e₀ X) = 2 ∧
      meanWidth (insert ((3 : ℝ) • e₀) X) (Finset.insert_nonempty ((3 : ℝ) • e₀) X) = 3 ∧
      purity ρ = 1 ∧
      purity ρ.partialTraceRight = 5 / 9 ∧
      bornProb ρ ((jointPointerPOVM
        (by simp [I', dupObserverCut] : (Sum.inl none : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)
        (by simp [I', dupObserverCut] : (Sum.inl (some 0) : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)).liftLeft _) (0, 1) = 0 := by
  intro e₀ x X hX p S hS I' ρ
  have he₀_norm : ‖e₀‖ = 1 := by
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
    exact horth.1 0
  have hX_pair : X = {0, (2 : ℝ) • e₀} := by
    ext v
    simp only [X, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [x]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [x]⟩
      · exact ⟨1, by simp [x]⟩
  have hmwX : meanWidth X hX = 2 := by
    have hc : meanWidth X hX = meanWidth {0, (2 : ℝ) • e₀} (by simp) := by congr 1
    rw [hc, meanWidth_pair, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      he₀_norm, mul_one]
  have he₀_mem : e₀ ∈ convexHull ℝ (Set.range x) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range x := ⟨0, by simp [x]⟩
    have h2 : (2 : ℝ) • e₀ ∈ Set.range x := ⟨1, by simp [x]⟩
    have hconv := convex_convexHull ℝ (Set.range x)
      (subset_convexHull ℝ (Set.range x) h0)
      (subset_convexHull ℝ (Set.range x) h2)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • ((2 : ℝ) • e₀) =
        e₀ := by
      rw [smul_zero, zero_add, smul_smul]
      norm_num
    rwa [hmid] at hconv
  have hmw_in : meanWidth (insert e₀ X) (Finset.insert_nonempty e₀ X) = 2 := by
    have hdup := (euclidean_quantum_darwinism_range x e₀ p).1.mpr he₀_mem
    rw [hdup, hmwX]
  have hmw_out : meanWidth (insert ((3 : ℝ) • e₀) X)
      (Finset.insert_nonempty ((3 : ℝ) • e₀) X) = 3 := by
    have hins_tri : insert ((3 : ℝ) • e₀) X = {(3 : ℝ) • e₀, 0, (2 : ℝ) • e₀} := by
      rw [hX_pair]
    have hc : meanWidth (insert ((3 : ℝ) • e₀) X)
        (Finset.insert_nonempty ((3 : ℝ) • e₀) X) =
        meanWidth {(3 : ℝ) • e₀, 0, (2 : ℝ) • e₀} (by simp) := by congr 1
    have hn1 : ‖(3 : ℝ) • e₀ - 0‖ = 3 := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    have hn2 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • e₀‖ = 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    have hn3 : ‖(2 : ℝ) • e₀ - (3 : ℝ) • e₀‖ = 1 := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      norm_num
    rw [hc, meanWidth_triangle, hn1, hn2, hn3]
    norm_num
  have hObs : (S ∩ I').Nonempty :=
    ⟨Sum.inl none, Finset.mem_inter.mpr ⟨Finset.mem_univ _, by simp [I', dupObserverCut]⟩⟩
  have hEnv : (S \ I').Nonempty :=
    ⟨Sum.inr (), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [I', dupObserverCut]⟩⟩
  have hpur_pt : purity ρ.partialTraceRight = 5 / 9 := by
    rw [purity_partialTraceRight_broadcastState hS hObs hEnv p, Fin.sum_univ_two]
    norm_num [p]
  have hdis :
      bornProb ρ ((jointPointerPOVM
        (by simp [I', dupObserverCut] : (Sum.inl none : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)
        (by simp [I', dupObserverCut] : (Sum.inl (some 0) : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)).liftLeft _) (0, 1) = 0 :=
    bornProb_broadcastState_disagreement_zero hS hEnv p _ _ _ _ (by decide)
  exact ⟨hmwX, hmw_in, hmw_out, purity_broadcastState S hS I' p, hpur_pt, hdis⟩

end EuclideanConvexHullDarwinism

end SOA.Quantum

#print axioms SOA.Quantum.broadcastVec_uniform_eq_flatteningMatrix
#print axioms SOA.Quantum.partialTraceRight_broadcastState_eq_pointerMixture
#print axioms SOA.Quantum.broadcastState_partialTraceRight_offDiag_zero
#print axioms SOA.Quantum.purity_partialTraceRight_broadcastState
#print axioms SOA.Quantum.purity_partialTraceRight_broadcastState_eq_one_of_subset
#print axioms SOA.Quantum.broadcastState_coherence_persists_of_subset
#print axioms SOA.Quantum.bornProb_broadcastState_observer
#print axioms SOA.Quantum.bornProb_broadcastState_joint
#print axioms SOA.Quantum.broadcastState_env_unitary_decoherence_and_agreement
#print axioms SOA.Quantum.euclidean_quantum_darwinism_duplication
#print axioms SOA.Quantum.euclidean_quantum_darwinism_range
#print axioms SOA.Quantum.midpoint_duplication_witness
