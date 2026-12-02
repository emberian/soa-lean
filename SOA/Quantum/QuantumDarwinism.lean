import SOA.Quantum.Instrument
import SOA.Quantum.SelfEvidence
import SOA.Quantum.SpectralGeometry

set_option autoImplicit false

/-!
# Quantum Darwinism, Pointer-Basis Decoherence, Convex-Hull Redundancy, and Fermionic Fock Projectors

This module unifies the operational Hilbert-space layer (`SOA.Quantum.Instrument`), the quantum
reference-frame and partial-trace boundary layer (`SOA.Quantum.SelfEvidence`), and the multipartite
tensor-spectrum / Euclidean mean-width / CAR layer (`SOA.Quantum.SpectralGeometry`):

1. **Quantum Darwinism Broadcast States & Pointer-Basis Decoherence (`sharedRecord` ↔ `DensityOp` /
   `partialTraceRight`)**:
   * `broadcastVec` and `broadcastState` embed any $q$-outcome probability distribution `p` along
     the shared-record support of `PartyTensor.sharedRecord S q` across an arbitrary bipartition
     `(I, Iᶜ)` of observer fragment `I : Finset J` versus environment `complCut I = Iᶜ` (with uniform
     pointer weights proportional to `flatteningMatrix I (PartyTensor.sharedRecord S q)`).
   * **`partialTraceRight_broadcastState_eq_pointerMixture`**: whenever `(S \ I).Nonempty` (at least
     one orthogonal copy of the record resides in the traced-out environment `Iᶜ`), tracing out `Iᶜ`
     via `SelfEvidence.DensityOp.partialTraceRight` kills every off-diagonal interference term
     (`broadcastState_partialTraceRight_offDiag_zero`) and reduces the globally pure broadcast state
     (`purity = 1`) to the classical diagonal pointer mixture `pointerMixture S I p`
     ($\sum_a p_a |a\rangle\langle a|$, with reduced purity $\sum_a p_a^2$).
   * **Sharpness counterpart (`purity_partialTraceRight_broadcastState_eq_one_of_subset` &
     `broadcastState_coherence_persists_of_subset`)**: when `S ⊆ I` (no record copy escapes into
     `Iᶜ`), the reduced state on `I` stays pure (`purity = 1`) and retains nonzero off-diagonal
     quantum coherence $\sqrt{p_a p_b}$ for $a \neq b$.

2. **Intersubjective Pointer Agreement (`POVM` / `bornProb`) & Environment Gauge Invariance
   (`SelfEvidence`)**:
   * `observerPointerPOVM` and `jointPointerPOVM` model single-observer and two-observer projective
     computational-basis measurements within `I ∩ S`.
   * **`bornProb_broadcastState_observer`** and **`bornProb_broadcastState_joint`**: every observer
     in `I ∩ S` observes the exact marginal distribution `p a`, and any two observers in `I ∩ S`
     agree with probability `1` (`bornProb = if a = b then p a else 0`, zero disagreement for
     `a ≠ b`).
   * **`broadcastState_env_unitary_decoherence_and_agreement`**: rotating or Stinespring-dilating
     the unrecorded environment by an arbitrary unitary `1_I ⊗ₖ U_E` (erasing any preferred basis
     inside `E`) leaves the observers' reduced pointer mixture and all single/joint `bornProb`
     outcomes strictly invariant.

3. **Zero-Cost Euclidean Convex-Hull Record Duplication (`meanWidth_insert_eq_iff_mem_convexHull`)**:
   * **`euclidean_quantum_darwinism_duplication`** and **`euclidean_quantum_darwinism_range`**:
     connect redundant record copying to Euclidean spectral geometry, packaging the exact convex-hull
     dichotomy (`meanWidth (insert z X) = meanWidth X ↔ z ∈ convexHull ℝ (Set.range x)`) together
     with pointer-basis decoherence, exact `bornProb` marginal reproduction and intersubjective
     agreement for the new observer `z`, and `1 ⊗ U_E` environment gauge invariance, accompanied by
     an explicit 2D interior-midpoint vs exterior-site witness (`midpoint_duplication_witness`).

4. **Fermionic Exterior-Algebra & Fock-Space Occupation Projectors (CAR §2 ↔ `ExteriorAlgebra` /
   `Matrix.rank` / `PartyTensor` / `POVM`)**:
   * Coordinate-free CAR operators `extAlgWedge u` and `extAlgContract u` on
     `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` (via `innerSL ℝ u`), proving complementary
     idempotency `P_u^2 = P_u`, `Q_u^2 = Q_u`, `Q_u + P_u = 1`, `P_u Q_u = Q_u P_u = 0` when
     `‖u‖ = 1` (`extAlg_unit_projectors`).
   * Concrete $2^d \times 2^d$ Fock-space operators `dirWedge u`, `dualContract f`, `dirContract u`,
     `fockOccProj u`, and `fockVacProj u` built from `SpectralGeometry.extWedge` and `extContract`,
     intertwined equivariantly with `ExteriorAlgebra` via `fockVecMap` (`fockVecMap_surjective`),
     with exact trace $2^{d-1}$ and exact matrix rank $2^{d-1}$ (`fock_unit_projectors_and_rank`),
     bipartite `PartyTensor` entanglement-cut rank $2^{d-1}$ (`flatteningRank_fockOccTensor`), and
     quantum projective `POVM` Malus's law `bornProb = ⟪u, v⟫^2` varying continuously with Euclidean
     direction `u` (`bornProb_fockModeState_true`, `continuous_fockOccExpectation`).

## References

* W. H. Zurek, *Quantum Darwinism*, Nature Physics 5 (2009), 181–188.
* R. Blume-Kohout, W. H. Zurek, *Quantum Darwinism: Entanglement, branches, and the emergent
  classicality of redundant records*, Phys. Rev. A 73 (2006), 062310.
* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026), §§3.2, 5.2.
* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
-/

namespace SOA.Quantum

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder RealInnerProductSpace Kronecker NNReal ENNReal

/-!
## Section 1: Quantum Darwinism Broadcast States and Pointer-Basis Decoherence
-/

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

/-- General entanglement-cut rank of `PartyTensor.sharedRecord S q` over any field `K`: whenever a
cut `C` splits `S` (`(S ∩ C).Nonempty` and `(S \ C).Nonempty`), `flatteningRank C` equals `q`. -/
theorem flatteningRank_sharedRecord_of_split {K : Type*} [Field K]
    {C S : Finset J} (hIn : (S ∩ C).Nonempty) (hOut : (S \ C).Nonempty) (q : ℕ) :
    flatteningRank C (PartyTensor.sharedRecord (K := K) S q) = q := by
  classical
  obtain ⟨j₁, hj₁⟩ := hIn
  obtain ⟨hj₁S, hj₁C⟩ := Finset.mem_inter.mp hj₁
  obtain ⟨j₂, hj₂⟩ := hOut
  obtain ⟨hj₂S, hj₂C⟩ := Finset.mem_sdiff.mp hj₂
  have hj₂Cc : j₂ ∈ complCut C := Finset.mem_compl.mpr hj₂C
  let d := (PartyTensor.sharedRecord (K := K) S q).dim
  have hd_mem : ∀ j ∈ S, d j = q := fun j hj => by simp [d, PartyTensor.sharedRecord, hj]
  have hd_notMem : ∀ j ∉ S, d j = 1 := fun j hj => by simp [d, PartyTensor.sharedRecord, hj]
  let V : Matrix (CutIndex C d) (Fin q) K :=
    fun row s => if ∀ j : C, j.1 ∈ S → (row j).1 = s.1 then 1 else 0
  let W : Matrix (Fin q) (CutIndex (complCut C) d) K :=
    fun s col => if ∀ j : complCut C, j.1 ∈ S → (col j).1 = s.1 then 1 else 0
  have hVW : flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) = V * W := by
    ext row col
    rw [Matrix.mul_apply, flatteningMatrix, PartyTensor.sharedRecord_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : ∀ j : C, j.1 ∈ S → (row j).1 = s.1
    · by_cases h2 : ∀ j : complCut C, j.1 ∈ S → (col j).1 = s.1
      · have hall : ∀ j ∈ S, (mergeCutIndex C row col j).1 = s.1 := by
          intro j hjS
          by_cases hjC : j ∈ C
          · simpa [mergeCutIndex, hjC] using h1 ⟨j, hjC⟩ hjS
          · simpa [mergeCutIndex, hjC] using h2 ⟨j, Finset.mem_compl.mpr hjC⟩ hjS
        have hprod : (∏ j : J,
            if _ : j ∈ S then
              (if (mergeCutIndex C row col j).1 = s.1 then (1 : K) else 0) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hjS : j ∈ S <;> simp [hjS, hall j]
        rw [hprod]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
      · have h2' := h2
        push Not at h2'
        obtain ⟨⟨j, hjCc⟩, hjS, hne⟩ := h2'
        have hjC : j ∉ C := Finset.mem_compl.mp hjCc
        have h0 : (∏ j' : J,
            if _ : j' ∈ S then
              (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hjC, hjS, hne])
        rw [h0]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
    · have h1' := h1
      push Not at h1'
      obtain ⟨⟨j, hjC⟩, hjS, hne⟩ := h1'
      have h0 : (∏ j' : J,
          if _ : j' ∈ S then
            (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hjC, hjS, hne])
      rw [h0]
      dsimp only [V]
      split_ifs <;> first | tauto | simp
  let rowPick : Fin q → CutIndex C d := fun s j =>
    if hjS : j.1 ∈ S then ⟨s.1, by rw [hd_mem j.1 hjS]; exact s.2⟩
    else ⟨0, by rw [hd_notMem j.1 hjS]; exact Nat.zero_lt_one⟩
  let colPick : Fin q → CutIndex (complCut C) d := fun s j =>
    if hjS : j.1 ∈ S then ⟨s.1, by rw [hd_mem j.1 hjS]; exact s.2⟩
    else ⟨0, by rw [hd_notMem j.1 hjS]; exact Nat.zero_lt_one⟩
  let L : Matrix (Fin q) (CutIndex C d) K := fun s row => if row = rowPick s then 1 else 0
  let R : Matrix (CutIndex (complCut C) d) (Fin q) K :=
    fun col s => if col = colPick s then 1 else 0
  have hLV : L * V = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (rowPick s₁)]
    · simp only [L, V, ↓reduceIte, one_mul, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        have hall : ∀ j : C, j.1 ∈ S → (rowPick s₁ j).1 = s₁.1 := fun j hj => by
          simp [rowPick, hj]
        split_ifs
        all_goals tauto
      · have hn : ¬ ∀ j : C, j.1 ∈ S → (rowPick s₁ j).1 = s₂.1 := fun hall =>
          hs (Fin.ext (by simpa [rowPick, hj₁S] using hall ⟨j₁, hj₁C⟩ hj₁S))
        split_ifs
        tauto
    · intro row _ hne; simp [L, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hWR : W * R = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (colPick s₂)]
    · simp only [W, R, ↓reduceIte, mul_one, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        have hall : ∀ j : complCut C, j.1 ∈ S → (colPick s₁ j).1 = s₁.1 := fun j hj => by
          simp [colPick, hj]
        split_ifs
        all_goals tauto
      · have hn : ¬ ∀ j : complCut C, j.1 ∈ S → (colPick s₂ j).1 = s₁.1 := fun hall =>
          hs (Fin.ext (by simpa [colPick, hj₂S] using (hall ⟨j₂, hj₂Cc⟩ hj₂S).symm))
        split_ifs
        tauto
    · intro col _ hne; simp [R, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hr : (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank = q := by
    apply le_antisymm
    · calc (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank
          = (V * W).rank := by rw [hVW]
        _ ≤ V.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin q) := Matrix.rank_le_card_width _
        _ = q := Fintype.card_fin q
    · have hid : L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) * R = 1 := by
        rw [hVW]
        calc L * (V * W) * R = (L * V) * (W * R) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLV, hWR, mul_one]
      calc q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
        _ = (1 : Matrix (Fin q) (Fin q) K).rank := Matrix.rank_one.symm
        _ = (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) * R).rank := by
            rw [hid]
        _ ≤ (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank :=
            Matrix.rank_mul_le_left _ _
        _ ≤ (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank :=
            Matrix.rank_mul_le_right _ _
  simp [flatteningRank, hr]

/-- Amplitude vector of the Quantum Darwinism broadcast state $|\Psi\rangle = \sum_{a < q}
\sqrt{p_a}\,|a\rangle_I \otimes |a\rangle_{I^c}$ on `CutIndex I d × CutIndex (complCut I) d`,
built directly from the computational-basis support of `PartyTensor.sharedRecord S q`. -/
noncomputable def broadcastVec (S I : Finset J) {q : ℕ} (p : Fin q → ℝ)
    (rc : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
          CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) : ℂ :=
  ∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
    if mergeCutIndex I rc.1 rc.2 = recordBasisIdx S a then 1 else 0

/-- factored form of `broadcastVec` separating observer fragment `I` and environment `complCut I`. -/
lemma broadcastVec_eq_sum_cutBasisIdx (S I : Finset J) {q : ℕ} (p : Fin q → ℝ)
    (r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
    (c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    broadcastVec S I p (r, c) =
      ∑ a : Fin q, (Real.sqrt (p a) : ℂ) *
        if r = cutBasisIdx I S a ∧ c = cutBasisIdx (complCut I) S a then 1 else 0 := by
  unfold broadcastVec
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mergeCutIndex_eq_recordBasisIdx_iff]

/-- **Bridge to `SpectralGeometry.flatteningMatrix`**: for uniform pointer weights `p a = 1 / q`,
`broadcastVec` equals `(1 / √q)` times the bipartite flattening matrix of
`PartyTensor.sharedRecord S q` across `(I, Iᶜ)`. -/
theorem broadcastVec_uniform_eq_flatteningMatrix (S I : Finset J) (q : ℕ)
    (r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
    (c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    broadcastVec S I (fun _ : Fin q => (1 / (q : ℝ))) (r, c) =
      ((1 / Real.sqrt q : ℝ) : ℂ) *
        flatteningMatrix I (PartyTensor.sharedRecord (K := ℂ) S q) r c := by
  rw [flatteningMatrix, sharedRecord_coeff_eq_sum_recordBasisIdx, Finset.mul_sum, broadcastVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [one_div, Real.sqrt_inv, ← one_div]

/-- Whenever `S` is nonempty and `p` is a probability distribution on `Fin q`, `broadcastVec` is a
unit vector in $\mathcal{H}_I \otimes \mathcal{H}_{I^c}$. -/
theorem broadcastVec_normSq_sum {S : Finset J} (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} {p : Fin q → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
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
      rw [h1, h2, Complex.normSq_ofReal, Real.mul_self_sqrt (hp0 a₀)]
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
  exact hp1

/-- **Quantum Darwinism Pure Broadcast State (`broadcastState`)**: the pure entangled density
operator $|\Psi\rangle\langle\Psi|$ on $\mathcal{H}_I \otimes \mathcal{H}_{I^c}$ carrying redundant
copies of the $q$-outcome pointer distribution `p` across all parties in `S`. -/
noncomputable def broadcastState (S : Finset J) (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    DensityOp (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim ×
               CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) :=
  DensityOp.pureState (broadcastVec S I p) (broadcastVec_normSq_sum hS I hp0 hp1)

/-- The global broadcast state is pure (`purity = 1`). -/
theorem purity_broadcastState (S : Finset J) (hS : S.Nonempty) (I : Finset J)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    purity (broadcastState S hS I p hp0 hp1) = 1 :=
  purity_pureState _ _

/-- **Classical Diagonal Pointer Mixture (`pointerMixture`)**: the completely decohered classical
ensemble $\sum_{a < q} p_a \,|a\rangle_I\langle a|_I$ on observer fragment `I`. -/
noncomputable def pointerMixture (S I : Finset J) {q : ℕ}
    (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    DensityOp (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) :=
  DensityOp.convexSum p hp0 hp1 (fun a => DensityOp.basisState (cutBasisIdx I S a))

@[simp]
lemma pointerMixture_mat_apply (S I : Finset J) {q : ℕ}
    (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (r₁ r₂ : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) :
    (pointerMixture S I p hp0 hp1).mat r₁ r₂ =
      ∑ a : Fin q, if r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a then (p a : ℂ) else 0 := by
  simp only [pointerMixture, DensityOp.convexSum, Matrix.sum_apply, Matrix.smul_apply,
    DensityOp.basisState_mat_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- **Pointer-Basis Decoherence Theorem (`partialTraceRight_broadcastState_eq_pointerMixture`)**:
whenever `(S \ I).Nonempty` (at least one orthogonal copy of the record resides in the traced-out
environment `complCut I`), tracing out `complCut I` via `SelfEvidence.DensityOp.partialTraceRight`
eliminates all off-diagonal coherences $a \neq b$ and reduces `broadcastState` to the exact
classical diagonal pointer mixture `pointerMixture S I p`. -/
theorem partialTraceRight_broadcastState_eq_pointerMixture
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    (broadcastState S hS I p hp0 hp1).partialTraceRight =
      pointerMixture S I p hp0 hp1 := by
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
            (if r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S b ∧
                c = cutBasisIdx (complCut I) S a ∧ c = cutBasisIdx (complCut I) S b
              then 1 else 0) := by
    intro c
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    split_ifs <;> first | tauto | (simp only [map_one, map_zero]; ring)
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
    · by_cases hr : r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a
      · simp only [hr, and_self, ↓reduceIte, mul_one, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hp0 a)]
      · split_ifs <;> first | tauto | simp
    · intro c _ hca
      simp [hca]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro b _ hba
    refine Finset.sum_eq_zero fun c _ => ?_
    have hdisj : ¬ (c = cutBasisIdx (complCut I) S a ∧ c = cutBasisIdx (complCut I) S b) := by
      rintro ⟨hc₁, hc₂⟩
      exact hba (hinj_env (hc₁.symm.trans hc₂)).symm
    by_cases hr₁ : r₁ = cutBasisIdx I S a <;> by_cases hr₂ : r₂ = cutBasisIdx I S b <;>
      simp [hr₁, hr₂, hdisj]
  · intro habs; exact absurd (Finset.mem_univ a) habs

/-- **Exact Off-Diagonal Decoherence**: when `(S \ I).Nonempty`, every off-diagonal entry `r₁ ≠ r₂`
of `(broadcastState S hS I p hp0 hp1).partialTraceRight` vanishes identically. -/
theorem broadcastState_partialTraceRight_offDiag_zero
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {r₁ r₂ : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim} (hne : r₁ ≠ r₂) :
    ((broadcastState S hS I p hp0 hp1).partialTraceRight).mat r₁ r₂ = 0 := by
  rw [partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1,
    pointerMixture_mat_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hn : ¬ (r₁ = cutBasisIdx I S a ∧ r₂ = cutBasisIdx I S a) := by
    rintro ⟨h1, h2⟩
    exact hne (h1.trans h2.symm)
  simp [hn]

/-- When `(S ∩ I).Nonempty` and `(S \ I).Nonempty`, the reduced purity on observer fragment `I`
equals the classical collision purity $\sum_a p_a^2$. -/
theorem purity_partialTraceRight_broadcastState
    {S I : Finset J} (hS : S.Nonempty) (hObs : (S ∩ I).Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    purity ((broadcastState S hS I p hp0 hp1).partialTraceRight) =
      ∑ a : Fin q, p a ^ 2 := by
  have hinj := cutBasisIdx_injective (q := q) hObs
  rw [partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1]
  unfold purity
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p hp0 hp1).mat * (pointerMixture S I p hp0 hp1).mat) r r =
        ∑ a : Fin q, if r = cutBasisIdx I S a then ((p a ^ 2 : ℝ) : ℂ) else 0 := by
    intro r
    rw [Matrix.mul_apply]
    by_cases hex : ∃ a : Fin q, r = cutBasisIdx I S a
    · obtain ⟨a₀, rfl⟩ := hex
      rw [Finset.sum_eq_single (cutBasisIdx I S a₀)]
      · have hentry : (pointerMixture S I p hp0 hp1).mat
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
        have h0 : (pointerMixture S I p hp0 hp1).mat (cutBasisIdx I S a₀) r' = 0 := by
          rw [pointerMixture_mat_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hn : ¬ (cutBasisIdx I S a₀ = cutBasisIdx I S b ∧ r' = cutBasisIdx I S b) := by
            rintro ⟨h1, h2⟩
            exact hr' (h2.trans h1.symm)
          simp [hn]
        rw [h0, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · push Not at hex
      have h0 : ∑ r', (pointerMixture S I p hp0 hp1).mat r r' *
          (pointerMixture S I p hp0 hp1).mat r' r = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hl : (pointerMixture S I p hp0 hp1).mat r r' = 0 := by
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
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    purity ((broadcastState S hS I p hp0 hp1).partialTraceRight) = 1 := by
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
    have hnorm := broadcastVec_normSq_sum hS I hp0 hp1
    rw [Fintype.sum_prod_type] at hnorm
    have hrow : ∀ r,
        (∑ c : CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim,
          Complex.normSq (broadcastVec S I p (r, c))) = Complex.normSq (ψI r) := by
      intro r
      rw [Finset.sum_eq_single c₀]
      · intro c _ hc; exact absurd (huniq c) hc
      · intro habs; exact absurd (Finset.mem_univ c₀) habs
    simpa only [hrow] using hnorm
  have hpt : (broadcastState S hS I p hp0 hp1).partialTraceRight =
      DensityOp.pureState ψI hψI := by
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
    {q : ℕ} {p : Fin q → ℝ} (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1)
    {a b : Fin q} (hpa : 0 < p a) (hpb : 0 < p b) :
    ((broadcastState S hS I p hp0 hp1).partialTraceRight).mat
        (cutBasisIdx I S a) (cutBasisIdx I S b) =
      (Real.sqrt (p a * p b) : ℂ) ∧
    ((broadcastState S hS I p hp0 hp1).partialTraceRight).mat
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
      ((broadcastState S hS I p hp0 hp1).partialTraceRight).mat
        (cutBasisIdx I S a) (cutBasisIdx I S b) =
      (Real.sqrt (p a * p b) : ℂ) := by
    simp only [DensityOp.partialTraceRight, SOA.Quantum.partialTraceRight, broadcastState,
      DensityOp.pureState, vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single c₀]
    · rw [hval a, hval b, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.sqrt_mul (hp0 a)]
    · intro c _ hc; exact absurd (hsub_env.elim c c₀) hc
    · intro habs; exact absurd (Finset.mem_univ c₀) habs
  refine ⟨hentry, ?_⟩
  rw [hentry, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.mpr (mul_pos hpa hpb)).ne'

end BroadcastAndDecoherence

/-!
## Section 2: Intersubjective Pointer Agreement and Environment Gauge Invariance
-/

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
theorem bornProb_pointerMixture_observer {S I : Finset J} {q : ℕ}
    (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {j : J} (hjI : j ∈ I) (hjS : j ∈ S) (a : Fin q) :
    bornProb (pointerMixture S I p hp0 hp1) (observerPointerPOVM hjI hjS) a = p a := by
  unfold bornProb
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p hp0 hp1).mat * observerPointerPOVM hjI hjS a) r r =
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
theorem bornProb_pointerMixture_joint {S I : Finset J} {q : ℕ}
    (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    (a b : Fin q) :
    bornProb (pointerMixture S I p hp0 hp1)
      (jointPointerPOVM hj₁I hj₁S hj₂I hj₂S) (a, b) =
      if a = b then p a else 0 := by
  unfold bornProb
  have hdiag : ∀ r : CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim,
      ((pointerMixture S I p hp0 hp1).mat *
          jointPointerPOVM hj₁I hj₁S hj₂I hj₂S (a, b)) r r =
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
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {j : J} (hjI : j ∈ I) (hjS : j ∈ S) (a : Fin q) :
    bornProb (broadcastState S hS I p hp0 hp1)
      ((observerPointerPOVM hjI hjS).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) a = p a := by
  rw [bornProb_liftLeft_eq_partialTraceRight,
    partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1,
    bornProb_pointerMixture_observer]

/-- **Intersubjective Pointer Agreement on `broadcastState`**: when `(S \ I).Nonempty`, any two
observers `j₁, j₂ ∈ I ∩ S` measuring `broadcastState` agree with probability `1` (`bornProb = p a`
for `a = b`, and `0` for `a ≠ b`). -/
theorem bornProb_broadcastState_joint {S I : Finset J}
    (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    (a b : Fin q) :
    bornProb (broadcastState S hS I p hp0 hp1)
      ((jointPointerPOVM hj₁I hj₁S hj₂I hj₂S).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) (a, b) =
      if a = b then p a else 0 := by
  rw [bornProb_liftLeft_eq_partialTraceRight,
    partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1,
    bornProb_pointerMixture_joint]

/-- Explicit zero-disagreement corollary (`a ≠ b → bornProb = 0`). -/
theorem bornProb_broadcastState_disagreement_zero {S I : Finset J}
    (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {j₁ j₂ : J} (hj₁I : j₁ ∈ I) (hj₁S : j₁ ∈ S) (hj₂I : j₂ ∈ I) (hj₂S : j₂ ∈ S)
    {a b : Fin q} (hne : a ≠ b) :
    bornProb (broadcastState S hS I p hp0 hp1)
      ((jointPointerPOVM hj₁I hj₁S hj₂I hj₂S).liftLeft
        (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)) (a, b) = 0 := by
  simp [bornProb_broadcastState_joint hS hEnv p hp0 hp1 hj₁I hj₁S hj₂I hj₂S a b, hne]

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
even after scrambling the unrecorded environment `complCut I` by an *arbitrary* unitary `U_E`
(eliminating any preferred computational basis inside `complCut I`), the observers in `I` still
obtain the exact diagonal `pointerMixture S I p` and exact intersubjective `bornProb` consensus. -/
theorem broadcastState_env_unitary_decoherence_and_agreement
    {S I : Finset J} (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (U_E : Matrix (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                  (CutIndex (complCut I) (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ)
    (hU : U_E * U_Eᴴ = 1) :
    let ρ' := (broadcastState S hS I p hp0 hp1).conjUnitary
      ((1 : Matrix (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim)
                   (CutIndex I (PartyTensor.sharedRecord (K := ℂ) S q).dim) ℂ) ⊗ₖ U_E)
      (kronecker_one_left_unitary hU)
    ρ'.partialTraceRight = pointerMixture S I p hp0 hp1 ∧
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
      partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1]
  · dsimp only [ρ']
    rw [bornProb_conjUnitary_env _ hU, bornProb_broadcastState_observer hS hEnv p hp0 hp1]
  · dsimp only [ρ']
    rw [bornProb_conjUnitary_env _ hU, bornProb_broadcastState_joint hS hEnv p hp0 hp1]

end IntersubjectiveAgreementAndGaugeInvariance

/-!
## Section 3: Euclidean Convex-Hull Record Duplication and Quantum Darwinism Synthesis
-/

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
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    let hS : S.Nonempty := ⟨j_new, hj_new⟩
    let I' : Finset J := insert j_new I
    let ρ := broadcastState S hS I' p hp0 hp1
    (meanWidth (I'.image pos) ((Finset.insert_nonempty j_new I).image pos) =
        meanWidth (I.image pos) (hI.image pos) ↔
      pos j_new ∈ convexHull ℝ (pos '' (I : Set J))) ∧
    ρ.partialTraceRight = pointerMixture S I' p hp0 hp1 ∧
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
        pointerMixture S I' p hp0 hp1) := by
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
  · exact partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1
  · intro a
    exact bornProb_broadcastState_observer hS hEnv p hp0 hp1
      (Finset.mem_insert_self j_new I) hj_new a
  · intro j hj a b
    exact bornProb_broadcastState_joint hS hEnv p hp0 hp1
      (Finset.mem_insert_self j_new I) hj_new (Finset.mem_insert_of_mem hj) (hIS hj) a b
  · intro U_E hU
    exact (broadcastState_env_unitary_decoherence_and_agreement hS hEnv p hp0 hp1 U_E hU).1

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
    {q : ℕ} (p : Fin q → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    let X : Finset (EuclideanSpace ℝ (Fin D)) := Finset.univ.image x
    let hX : X.Nonempty := Finset.univ_nonempty.image x
    let S : Finset (DuplicationParty ι) := Finset.univ
    let hS : S.Nonempty := ⟨Sum.inr (), Finset.mem_univ _⟩
    let I' : Finset (DuplicationParty ι) := dupObserverCut ι
    let hzI' : (Sum.inl none : DuplicationParty ι) ∈ I' := by simp [I', dupObserverCut]
    let hzS : (Sum.inl none : DuplicationParty ι) ∈ S := Finset.mem_univ _
    let ρ := broadcastState S hS I' p hp0 hp1
    (meanWidth (insert z X) (Finset.insert_nonempty z X) = meanWidth X hX ↔
      z ∈ convexHull ℝ (Set.range x)) ∧
    ρ.partialTraceRight = pointerMixture S I' p hp0 hp1 ∧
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
        pointerMixture S I' p hp0 hp1) := by
  intro X hX S hS I' hzI' hzS ρ
  have hEnv : (S \ I').Nonempty :=
    ⟨Sum.inr (), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [I', dupObserverCut]⟩⟩
  have hcoe : (X : Set (EuclideanSpace ℝ (Fin D))) = Set.range x := by
    simp [X]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [meanWidth_insert_eq_iff_mem_convexHull X hX z, hcoe]
  · exact partialTraceRight_broadcastState_eq_pointerMixture hS hEnv p hp0 hp1
  · intro a
    exact bornProb_broadcastState_observer hS hEnv p hp0 hp1 hzI' hzS a
  · intro i a b
    exact bornProb_broadcastState_joint hS hEnv p hp0 hp1 hzI' hzS _ (Finset.mem_univ _) a b
  · intro U_E hU
    exact (broadcastState_env_unitary_decoherence_and_agreement hS hEnv p hp0 hp1 U_E hU).1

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
    let p : Fin 2 → ℝ := fun a => if a = 0 then 1 / 3 else 2 / 3
    let hp0 : ∀ a, 0 ≤ p a := fun a => by fin_cases a <;> norm_num [p]
    let hp1 : ∑ a, p a = 1 := by simp [Fin.sum_univ_two, p]; norm_num
    let S : Finset (DuplicationParty (Fin 2)) := Finset.univ
    let hS : S.Nonempty := ⟨Sum.inr (), Finset.mem_univ _⟩
    let I' : Finset (DuplicationParty (Fin 2)) := dupObserverCut (Fin 2)
    let ρ := broadcastState S hS I' p hp0 hp1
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
  intro e₀ x X hX p hp0 hp1 S hS I' ρ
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
    have hdup := (euclidean_quantum_darwinism_range x e₀ p hp0 hp1).1.mpr he₀_mem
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
    rw [purity_partialTraceRight_broadcastState hS hObs hEnv p hp0 hp1, Fin.sum_univ_two]
    norm_num [p]
  have hdis :
      bornProb ρ ((jointPointerPOVM
        (by simp [I', dupObserverCut] : (Sum.inl none : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)
        (by simp [I', dupObserverCut] : (Sum.inl (some 0) : DuplicationParty (Fin 2)) ∈ I')
        (Finset.mem_univ _)).liftLeft _) (0, 1) = 0 :=
    bornProb_broadcastState_disagreement_zero hS hEnv p hp0 hp1 _ _ _ _ (by decide)
  exact ⟨hmwX, hmw_in, hmw_out, purity_broadcastState S hS I' p hp0 hp1, hpur_pt, hdis⟩

end EuclideanConvexHullDarwinism

/-!
## Section 4: Fermionic Exterior-Algebra & Fock-Space Occupation Projectors (CAR §2 ↔ Euclidean Geometry)
-/

section FermionicFockProjectors

/-! ### 4.1 Coordinate-Free `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` Occupation Projectors -/

/-- Left exterior multiplication `x ↦ ι(u) * x` on `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def extAlgWedge {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ u)

/-- Interior contraction along `innerSL ℝ u` on `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def extAlgContract {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
    (innerSL ℝ u).toLinearMap

/-- Fermionic occupation operator `P_u = extAlgWedge u * extAlgContract u` on
`ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def extAlgOccProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  extAlgWedge u * extAlgContract u

/-- Fermionic vacancy operator `Q_u = extAlgContract u * extAlgWedge u` on
`ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def extAlgVacProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Module.End ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
  extAlgContract u * extAlgWedge u

theorem extAlgWedge_sq_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    extAlgWedge u * extAlgWedge u = 0 := by
  apply LinearMap.ext
  intro x
  change ExteriorAlgebra.ι ℝ u * (ExteriorAlgebra.ι ℝ u * x) = 0
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem extAlgContract_sq_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    extAlgContract u * extAlgContract u = 0 := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.contractLeft_contractLeft (innerSL ℝ u).toLinearMap x

/-- **Coordinate-Free Euclidean CAR Anticommutator**:
`extAlgContract u * extAlgWedge v + extAlgWedge v * extAlgContract u = ⟪u, v⟫ • 1` on
`ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`. -/
theorem extAlgContract_mul_extAlgWedge_add {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    extAlgContract u * extAlgWedge v + extAlgWedge v * extAlgContract u =
      ⟪u, v⟫ • (1 : Module.End ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))) := by
  apply LinearMap.ext
  intro x
  have hcar := CliffordAlgebra.contractLeft_ι_mul
    (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
    (d := (innerSL ℝ u).toLinearMap) v x
  have hval : (innerSL ℝ u).toLinearMap v = ⟪u, v⟫ := rfl
  change (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
      (innerSL ℝ u).toLinearMap)
      (CliffordAlgebra.ι (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))) v * x) +
    CliffordAlgebra.ι (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))) v *
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
        (innerSL ℝ u).toLinearMap x) = ⟪u, v⟫ • x
  rw [hcar, hval, sub_add_cancel]

/-- **Complementary Orthogonal Idempotents on `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`**:
for every Euclidean unit vector `‖u‖ = 1`, `P_u = extAlgOccProj u` and `Q_u = extAlgVacProj u`
satisfy `Q_u + P_u = 1`, `P_u * Q_u = 0`, `Q_u * P_u = 0`, `P_u^2 = P_u`, and `Q_u^2 = Q_u`. -/
theorem extAlg_unit_projectors {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    extAlgVacProj u + extAlgOccProj u = 1 ∧
      extAlgOccProj u * extAlgVacProj u = 0 ∧
      extAlgVacProj u * extAlgOccProj u = 0 ∧
      extAlgOccProj u * extAlgOccProj u = extAlgOccProj u ∧
      extAlgVacProj u * extAlgVacProj u = extAlgVacProj u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsum : extAlgVacProj u + extAlgOccProj u = 1 := by
    unfold extAlgVacProj extAlgOccProj
    rw [extAlgContract_mul_extAlgWedge_add, huu, one_smul]
  have hPQ : extAlgOccProj u * extAlgVacProj u = 0 := by
    calc extAlgOccProj u * extAlgVacProj u
        = extAlgWedge u * (extAlgContract u * extAlgContract u) * extAlgWedge u := by
            simp [extAlgOccProj, extAlgVacProj, mul_assoc]
      _ = 0 := by rw [extAlgContract_sq_zero, mul_zero, zero_mul]
  have hQP : extAlgVacProj u * extAlgOccProj u = 0 := by
    calc extAlgVacProj u * extAlgOccProj u
        = extAlgContract u * (extAlgWedge u * extAlgWedge u) * extAlgContract u := by
            simp [extAlgOccProj, extAlgVacProj, mul_assoc]
      _ = 0 := by rw [extAlgWedge_sq_zero, mul_zero, zero_mul]
  have hP2 : extAlgOccProj u * extAlgOccProj u = extAlgOccProj u := by
    calc extAlgOccProj u * extAlgOccProj u
        = extAlgOccProj u * (extAlgVacProj u + extAlgOccProj u) -
            extAlgOccProj u * extAlgVacProj u := by noncomm_ring
      _ = extAlgOccProj u := by rw [hsum, hPQ, mul_one, sub_zero]
  have hQ2 : extAlgVacProj u * extAlgVacProj u = extAlgVacProj u := by
    calc extAlgVacProj u * extAlgVacProj u
        = (extAlgVacProj u + extAlgOccProj u) * extAlgVacProj u -
            extAlgOccProj u * extAlgVacProj u := by noncomm_ring
      _ = extAlgVacProj u := by rw [hsum, hPQ, one_mul, sub_zero]
  exact ⟨hsum, hPQ, hQP, hP2, hQ2⟩

/-! ### 4.2 Concrete $2^d \times 2^d$ Subset-Basis Fock Realization, Rank, and Intertwining -/

/-- Anticommutativity $L_i L_j + L_j L_i = 0$ of `SpectralGeometry.extWedge` over `ℤ`. -/
theorem extWedge_anticomm {d : ℕ} (i j : Fin d) :
    extWedge i * extWedge j + extWedge j * extWedge i = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [extWedge_sq_zero, add_zero]
  · ext t s
    have hprod : ∀ a b : Fin d, a ≠ b →
        (extWedge a * extWedge b) t s =
          if a ∉ s ∧ b ∉ s ∧ t = insert a (insert b s) then
            koszulSign a (insert b s) * koszulSign b s
          else 0 := by
      intro a b hab
      simp only [Matrix.mul_apply, extWedge]
      rw [Finset.sum_eq_single (insert b s)]
      · by_cases hbs : b ∉ s
        · by_cases has : a ∉ s
          · have hain : a ∉ insert b s := by simp [hab, has]
            by_cases ht : t = insert a (insert b s) <;> simp [hbs, has, hain, ht]
          · simp [has]
        · simp [hbs]
      · intro u _ hu
        have h0 : (if b ∉ s ∧ u = insert b s then koszulSign b s else 0) = 0 := by
          split_ifs with h <;> [exact absurd h.2 hu; rfl]
        rw [h0, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    simp only [Matrix.add_apply, Matrix.zero_apply, hprod i j hij, hprod j i (Ne.symm hij)]
    have hins_comm : insert j (insert i s) = insert i (insert j s) := Finset.insert_comm j i s
    have hcond : (j ∉ s ∧ i ∉ s ∧ t = insert j (insert i s)) ↔
        (i ∉ s ∧ j ∉ s ∧ t = insert i (insert j s)) := by
      rw [hins_comm, and_left_comm]
    simp only [hcond]
    split_ifs with hc
    · obtain ⟨his, hjs, _⟩ := hc
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hk1 : koszulCount i (insert j s) = koszulCount i s :=
          koszulCount_insert_of_not_lt (not_lt.mpr hlt.le) s
        have hk2 : koszulCount j (insert i s) = koszulCount j s + 1 :=
          koszulCount_insert_of_lt hlt his
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
      · have hk1 : koszulCount i (insert j s) = koszulCount i s + 1 :=
          koszulCount_insert_of_lt hgt hjs
        have hk2 : koszulCount j (insert i s) = koszulCount j s :=
          koszulCount_insert_of_not_lt (not_lt.mpr hgt.le) s
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
    · rfl

theorem extWedge_anticomm_real {d : ℕ} (i j : Fin d) :
    (extWedge i).map (Int.castRingHom ℝ) * (extWedge j).map (Int.castRingHom ℝ) +
      (extWedge j).map (Int.castRingHom ℝ) * (extWedge i).map (Int.castRingHom ℝ) = 0 := by
  ext t s
  have h := congrFun (congrFun (extWedge_anticomm i j) t) s
  have hcast := congrArg (Int.castRingHom ℝ) h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul,
    Matrix.zero_apply, map_zero] at hcast ⊢
  exact hcast

/-- Directional fermionic creation matrix $L(u) = \sum_{i < d} u_i L_i$ on `Finset (Fin d)`. -/
noncomputable def dirWedge {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  ∑ i : Fin d, u i • (extWedge i).map (Int.castRingHom ℝ)

/-- Linear-map bundling of `dirWedge`. -/
noncomputable def dirWedgeLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ where
  toFun := dirWedge
  map_add' u v := by
    simp only [dirWedge, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [dirWedge, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Interior contraction matrix $D^*(f) = \sum_{j < d} f(e_j) D_j$ for any linear functional
`f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ`. -/
noncomputable def dualContract {d : ℕ} (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  ∑ j : Fin d, f (EuclideanSpace.single j (1 : ℝ)) • (extContract j).map (Int.castRingHom ℝ)

/-- Directional fermionic annihilation matrix `dirContract u := dualContract (innerSL ℝ u)` along
the Riesz dual `⟪u, ·⟫` of `u : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dirContract {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  dualContract (innerSL ℝ u).toLinearMap

/-- Coordinate expansion of `dirContract u`: since `⟪u, e_j⟫ = u j`,
`dirContract u = ∑ j, u j • D_j`. -/
theorem dirContract_eq_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    dirContract u = ∑ j : Fin d, u j • (extContract j).map (Int.castRingHom ℝ) := by
  unfold dirContract dualContract
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (innerSL ℝ u).toLinearMap (EuclideanSpace.single j (1 : ℝ)) = u j := by
    change ⟪u, EuclideanSpace.single j (1 : ℝ)⟫ = u j
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hj]

/-- `dirContract u` is the exact matrix transpose of `dirWedge u`. -/
theorem dirContract_eq_transpose_dirWedge {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    dirContract u = (dirWedge u)ᵀ := by
  rw [dirContract_eq_sum, dirWedge, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, extContract_eq_transpose_extWedge]
  ext t s
  simp

private lemma euclidean_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext k
  simp
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Ne.symm hik]
  · intro habs; exact absurd (Finset.mem_univ k) habs

/-- **Dual-Functional Fock CAR Identity**: for *every* linear functional `f` and vector `v` on
`EuclideanSpace ℝ (Fin d)`, `dualContract f * dirWedge v + dirWedge v * dualContract f = (f v) • 1`. -/
theorem dualContract_mul_dirWedge_add {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dualContract f * dirWedge v + dirWedge v * dualContract f =
      f v • (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) := by
  have h1 : dualContract f * dirWedge v =
      ∑ i : Fin d, ∑ j : Fin d,
        (v i * f (EuclideanSpace.single j (1 : ℝ))) •
          ((extContract j).map (Int.castRingHom ℝ) * (extWedge i).map (Int.castRingHom ℝ)) := by
    rw [dualContract, dirWedge, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (f _) (v i)]
  have h2 : dirWedge v * dualContract f =
      ∑ i : Fin d, ∑ j : Fin d,
        (v i * f (EuclideanSpace.single j (1 : ℝ))) •
          ((extWedge i).map (Int.castRingHom ℝ) * (extContract j).map (Int.castRingHom ℝ)) := by
    rw [dirWedge, dualContract, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hinner : ∀ i : Fin d,
      (∑ j : Fin d,
          (v i * f (EuclideanSpace.single j (1 : ℝ))) •
            ((extContract j).map (Int.castRingHom ℝ) * (extWedge i).map (Int.castRingHom ℝ)) +
        ∑ j : Fin d,
          (v i * f (EuclideanSpace.single j (1 : ℝ))) •
            ((extWedge i).map (Int.castRingHom ℝ) * (extContract j).map (Int.castRingHom ℝ))) =
      f (v i • EuclideanSpace.single i (1 : ℝ)) •
        (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) := by
    intro i
    rw [← Finset.sum_add_distrib]
    simp_rw [← smul_add, extContract_mul_extWedge_add_ring ℝ i]
    rw [Finset.sum_eq_single i]
    · simp [map_smul, smul_eq_mul]
    · intro j _ hji; simp [Ne.symm hji]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  simp_rw [hinner, ← Finset.sum_smul, ← map_sum, euclidean_eq_sum_single]

/-- **Euclidean Inner-Product Fock CAR Identity (`dirContract_mul_dirWedge_add`)**:
`dirContract u * dirWedge v + dirWedge v * dirContract u = ⟪u, v⟫ • 1` on the $2^d$-dimensional
Fock space `Finset (Fin d)`. -/
theorem dirContract_mul_dirWedge_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dirContract u * dirWedge v + dirWedge v * dirContract u =
      ⟪u, v⟫ • (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) := by
  exact dualContract_mul_dirWedge_add (innerSL ℝ u).toLinearMap v

/-- Anticommutativity $L(u) L(v) + L(v) L(u) = 0$ for all Euclidean vectors $u, v$. -/
theorem dirWedge_anticomm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dirWedge u * dirWedge v + dirWedge v * dirWedge u = 0 := by
  have h1 : dirWedge u * dirWedge v =
      ∑ i : Fin d, ∑ j : Fin d,
        (u i * v j) •
          ((extWedge i).map (Int.castRingHom ℝ) * (extWedge j).map (Int.castRingHom ℝ)) := by
    rw [dirWedge, dirWedge, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have h2 : dirWedge v * dirWedge u =
      ∑ i : Fin d, ∑ j : Fin d,
        (u i * v j) •
          ((extWedge j).map (Int.castRingHom ℝ) * (extWedge i).map (Int.castRingHom ℝ)) := by
    rw [dirWedge, dirWedge, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j) (u i)]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← smul_add, extWedge_anticomm_real, smul_zero]

/-- Exterior nilpotency $L(u)^2 = 0$ for every $u \in \mathbb{R}^d$. -/
theorem dirWedge_sq_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    dirWedge u * dirWedge u = 0 := by
  have h := dirWedge_anticomm u u
  ext t s
  have hts := congrFun (congrFun h t) s
  simp only [Matrix.add_apply, Matrix.zero_apply] at hts ⊢
  linarith

/-- Interior contraction nilpotency $D(u)^2 = 0$ for every $u \in \mathbb{R}^d$. -/
theorem dirContract_sq_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    dirContract u * dirContract u = 0 := by
  rw [dirContract_eq_transpose_dirWedge, ← Matrix.transpose_mul, dirWedge_sq_zero,
    Matrix.transpose_zero]

/-- Concrete $2^d \times 2^d$ Fock occupation operator $P_u = L(u) D(u)$. -/
noncomputable def fockOccProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  dirWedge u * dirContract u

/-- Concrete $2^d \times 2^d$ Fock vacancy operator $Q_u = D(u) L(u)$. -/
noncomputable def fockVacProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  dirContract u * dirWedge u

/-- Canonical left-regular algebra representation of `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))`
in `Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ` induced by `ExteriorAlgebra.lift`. -/
noncomputable def fockAlgHom (d : ℕ) :
    ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₐ[ℝ]
      Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ :=
  ExteriorAlgebra.lift ℝ ⟨dirWedgeLM d, dirWedge_sq_zero⟩

/-- Evaluation on the Fock vacuum `∅ : Finset (Fin d)` mapping the abstract exterior algebra onto
the $2^d$-dimensional subset-basis Fock space `Finset (Fin d) → ℝ`. -/
noncomputable def fockVecMap (d : ℕ) :
    ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (Finset (Fin d) → ℝ) where
  toFun x s := fockAlgHom d x s ∅
  map_add' x y := by ext s; simp
  map_smul' r x := by ext s; simp

lemma dirContract_apply_empty {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : Finset (Fin d)) :
    dirContract u s ∅ = 0 := by
  rw [dirContract_eq_sum]
  simp [Matrix.sum_apply, extContract]

/-- `fockVecMap` intertwines `extAlgWedge u` with `(dirWedge u).mulVec`. -/
theorem fockVecMap_extAlgWedge {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (x : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :
    fockVecMap d (extAlgWedge u x) = (dirWedge u).mulVec (fockVecMap d x) := by
  ext s
  have hlift : fockAlgHom d (ExteriorAlgebra.ι ℝ u) = dirWedge u := by
    simp [fockAlgHom, dirWedgeLM]
  change fockAlgHom d (ExteriorAlgebra.ι ℝ u * x) s ∅ =
    ∑ t : Finset (Fin d), dirWedge u s t * fockAlgHom d x t ∅
  rw [map_mul, hlift, Matrix.mul_apply]

/-- `fockVecMap` intertwines `extAlgContract u` (`contractLeft (innerSL ℝ u)`) with
`(dirContract u).mulVec`. -/
theorem fockVecMap_extAlgContract {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (x : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :
    fockVecMap d (extAlgContract u x) = (dirContract u).mulVec (fockVecMap d x) := by
  refine CliffordAlgebra.left_induction (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
    (P := fun y => fockVecMap d (extAlgContract u y) = (dirContract u).mulVec (fockVecMap d y))
    (fun r => ?_) (fun y₁ y₂ h₁ h₂ => ?_) (fun y v ih => ?_) x
  · have h0 : extAlgContract u ((algebraMap ℝ (ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))) r) =
        0 :=
      CliffordAlgebra.contractLeft_algebraMap
        (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d)))) (innerSL ℝ u).toLinearMap r
    rw [h0, map_zero]
    ext s
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have halg : fockAlgHom d ((algebraMap ℝ _) r) =
        r • (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) :=
      (AlgHom.commutes (fockAlgHom d) r).trans (Algebra.algebraMap_eq_smul_one r)
    change 0 = ∑ t : Finset (Fin d), dirContract u s t * fockAlgHom d ((algebraMap ℝ _) r) t ∅
    rw [halg, Finset.sum_eq_single ∅]
    · simp [dirContract_apply_empty]
    · intro t _ ht; simp [ht]
    · intro habs; exact absurd (Finset.mem_univ ∅) habs
  · rw [map_add, map_add, h₁, h₂, map_add, Matrix.mulVec_add]
  · have hcar := CliffordAlgebra.contractLeft_ι_mul
      (Q := (0 : QuadraticForm ℝ (EuclideanSpace ℝ (Fin d))))
      (d := (innerSL ℝ u).toLinearMap) v y
    have hstep : extAlgContract u (ExteriorAlgebra.ι ℝ v * y) =
        ⟪u, v⟫ • y - extAlgWedge v (extAlgContract u y) := hcar
    have hw : fockVecMap d (ExteriorAlgebra.ι ℝ v * y) =
        (dirWedge v).mulVec (fockVecMap d y) :=
      fockVecMap_extAlgWedge v y
    rw [hstep, map_sub, map_smul, fockVecMap_extAlgWedge, ih, hw,
      Matrix.mulVec_mulVec (fockVecMap d y) (dirContract u) (dirWedge v)]
    have hmat : dirContract u * dirWedge v =
        ⟪u, v⟫ • (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) -
          dirWedge v * dirContract u :=
      eq_sub_of_add_eq (dirContract_mul_dirWedge_add u v)
    rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec (fockVecMap d y) (dirWedge v) (dirContract u)]

/-- `fockVecMap` intertwines `extAlgOccProj u` and `extAlgVacProj u` with `fockOccProj u` and
`fockVacProj u`. -/
theorem fockVecMap_extAlgOccProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (x : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :
    fockVecMap d (extAlgOccProj u x) = (fockOccProj u).mulVec (fockVecMap d x) := by
  simp [extAlgOccProj, fockOccProj, fockVecMap_extAlgWedge,
    fockVecMap_extAlgContract, Matrix.mulVec_mulVec]

/-- `fockVecMap` is surjective onto the $2^d$-dimensional Fock space `Finset (Fin d) → ℝ`
(every subset basis vector `Pi.single s 1` is created from `1` by wedging along `s` in increasing
order, where the minimum element incurs zero Koszul inversions). -/
theorem fockVecMap_surjective (d : ℕ) :
    Function.Surjective (fockVecMap d) := by
  have hsingle : ∀ n : ℕ, ∀ s : Finset (Fin d), s.card = n →
      ∃ x : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d)),
        fockVecMap d x = Pi.single s (1 : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [Finset.card_eq_zero.mp hs]
      refine ⟨1, ?_⟩
      ext t
      change (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) t ∅ =
        (Pi.single ∅ (1 : ℝ) : Finset (Fin d) → ℝ) t
      by_cases ht : t = ∅ <;> simp [ht, Matrix.one_apply]
    | succ n ih =>
      intro s hs
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let j := s.min' hs_ne
      have hj_mem : j ∈ s := Finset.min'_mem s hs_ne
      let s' := s.erase j
      have hs'_card : s'.card = n := by
        rw [Finset.card_erase_of_mem hj_mem, hs]; rfl
      obtain ⟨x', hx'⟩ := ih s' hs'_card
      refine ⟨ExteriorAlgebra.ι ℝ (EuclideanSpace.single j (1 : ℝ)) * x', ?_⟩
      change fockVecMap d (extAlgWedge (EuclideanSpace.single j (1 : ℝ)) x') =
        Pi.single s (1 : ℝ)
      rw [fockVecMap_extAlgWedge, hx']
      have hdw : dirWedge (EuclideanSpace.single j (1 : ℝ)) =
          (extWedge j).map (Int.castRingHom ℝ) := by
        rw [dirWedge, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]
        · intro habs; exact absurd (Finset.mem_univ j) habs
      have hkc : koszulCount j s' = 0 := by
        unfold koszulCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk
        exact not_lt.mpr (Finset.min'_le s k (Finset.mem_of_mem_erase hk))
      have hks : koszulSign j s' = 1 := by simp [koszulSign, hkc]
      ext t
      rw [hdw, Matrix.mulVec, dotProduct, Finset.sum_eq_single s']
      · have hjs' : j ∉ s' := Finset.notMem_erase j s
        have hins : insert j s' = s := Finset.insert_erase hj_mem
        simp only [Pi.single_apply, ↓reduceIte, mul_one, Matrix.map_apply, extWedge, hjs',
          hins, hks]
        by_cases hts : t = s <;> simp [hts]
      · intro r _ hrs'
        simp [hrs']
      · intro habs; exact absurd (Finset.mem_univ s') habs
  intro v
  have hv : v = ∑ s : Finset (Fin d), v s • Pi.single s (1 : ℝ) := by
    ext t
    rw [Finset.sum_apply, Finset.sum_eq_single t]
    · simp
    · intro s _ hst; simp [Ne.symm hst]
    · intro habs; exact absurd (Finset.mem_univ t) habs
  choose f hf using fun s : Finset (Fin d) => hsingle s.card s rfl
  refine ⟨∑ s : Finset (Fin d), v s • f s, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hv]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, hf s]

/-- Rank additivity for complementary orthogonal matrices over any field `K` (`Q + P = 1`,
`P * Q = 0`, `Q * P = 0` implies `P.rank + Q.rank = Fintype.card N`). -/
theorem rank_add_of_add_eq_one_mul_zero {K : Type*} [Field K]
    {N : Type*} [Fintype N] [DecidableEq N]
    {P Q : Matrix N N K} (hsum : Q + P = 1) (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    P.rank + Q.rank = Fintype.card N := by
  obtain ⟨rP, hrP, VP, CP, LP, RP, hP, hLP, hCP⟩ := exists_rank_factorization P
  obtain ⟨rQ, hrQ, VQ, CQ, LQ, RQ, hQ, hLQ, hCQ⟩ := exists_rank_factorization Q
  rw [← hrP, ← hrQ]
  let Vsum : Matrix N (Fin rP ⊕ Fin rQ) K := fun i s => Sum.elim (VP i) (VQ i) s
  apply le_antisymm
  · have hPP : P * P = P := by
      calc P * P = P * (Q + P) - P * Q := by noncomm_ring
        _ = P := by rw [hsum, hPQ, Matrix.mul_one, sub_zero]
    have hQQ : Q * Q = Q := by
      calc Q * Q = (Q + P) * Q - P * Q := by noncomm_ring
        _ = Q := by rw [hsum, hPQ, Matrix.one_mul, sub_zero]
    have hPR_eq : P * RP = VP := by
      rw [hP, Matrix.mul_assoc, hCP, Matrix.mul_one]
    have hQR_eq : Q * RQ = VQ := by
      rw [hQ, Matrix.mul_assoc, hCQ, Matrix.mul_one]
    have hPVP : P * VP = VP := by rw [← hPR_eq, ← Matrix.mul_assoc, hPP]
    have hQVQ : Q * VQ = VQ := by rw [← hQR_eq, ← Matrix.mul_assoc, hQQ]
    have hPVQ : P * VQ = 0 := by rw [← hQR_eq, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
    have hQVP : Q * VP = 0 := by rw [← hPR_eq, ← Matrix.mul_assoc, hQP, Matrix.zero_mul]
    let Lsum : Matrix (Fin rP ⊕ Fin rQ) N K :=
      fun s i => Sum.elim (fun p => (LP * P) p i) (fun q => (LQ * Q) q i) s
    have hLVsum : Lsum * Vsum = 1 := by
      ext s₁ s₂
      rcases s₁ with p₁ | q₁ <;> rcases s₂ with p₂ | q₂
      · change ((LP * P) * VP) p₁ p₂ = _
        rw [Matrix.mul_assoc, hPVP, hLP]
        simp [Matrix.one_apply]
      · change ((LP * P) * VQ) p₁ q₂ = 0
        rw [Matrix.mul_assoc, hPVQ, Matrix.mul_zero]; rfl
      · change ((LQ * Q) * VP) q₁ p₂ = 0
        rw [Matrix.mul_assoc, hQVP, Matrix.mul_zero]; rfl
      · change ((LQ * Q) * VQ) q₁ q₂ = _
        rw [Matrix.mul_assoc, hQVQ, hLQ]
        simp [Matrix.one_apply]
    calc rP + rQ
        = Fintype.card (Fin rP ⊕ Fin rQ) := by simp
      _ = (1 : Matrix (Fin rP ⊕ Fin rQ) (Fin rP ⊕ Fin rQ) K).rank := Matrix.rank_one.symm
      _ = (Lsum * Vsum).rank := by rw [hLVsum]
      _ ≤ Vsum.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card N := Matrix.rank_le_card_height Vsum
  · let Csum : Matrix (Fin rP ⊕ Fin rQ) N K :=
      fun s j => Sum.elim (fun p => CP p j) (fun q => CQ q j) s
    have hVCsum : Vsum * Csum = 1 := by
      rw [← hsum, add_comm, hP, hQ]
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rfl
    calc Fintype.card N
        = (1 : Matrix N N K).rank := Matrix.rank_one.symm
      _ = (Vsum * Csum).rank := by rw [hVCsum]
      _ ≤ Vsum.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin rP ⊕ Fin rQ) := Matrix.rank_le_card_width Vsum
      _ = rP + rQ := by simp

/-- Existence of a Euclidean unit vector `‖u‖ = 1` forces positive ambient dimension `1 ≤ d`. -/
lemma one_le_dim_of_norm_eq_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, norm_zero] at hu
    norm_num at hu
  · exact hd

/-- **Exact Trace of Directional Fock Projectors** for *every* vector `u : EuclideanSpace ℝ (Fin d)`
when `1 ≤ d`: `(fockOccProj u).trace = (fockVacProj u).trace = ‖u‖^2 * 2^(d - 1)`. -/
theorem trace_fockOccProj_eq {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    (fockOccProj u).trace = ‖u‖ ^ 2 * (2 : ℝ) ^ (d - 1) ∧
      (fockVacProj u).trace = ‖u‖ ^ 2 * (2 : ℝ) ^ (d - 1) := by
  have hcomm : (fockOccProj u).trace = (fockVacProj u).trace :=
    Matrix.trace_mul_comm (dirWedge u) (dirContract u)
  have hsum : (fockVacProj u).trace + (fockOccProj u).trace = ‖u‖ ^ 2 * (2 : ℝ) ^ d := by
    rw [← Matrix.trace_add]
    change (dirContract u * dirWedge u + dirWedge u * dirContract u).trace = _
    rw [dirContract_mul_dirWedge_add, real_inner_self_eq_norm_sq, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]
    push_cast
    rfl
  have hd_pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  rw [hd_pow] at hsum
  exact ⟨by linarith, by linarith⟩

/-- **Fock-Space Directional Occupation Projector & Exact Rank Theorem
(`fock_unit_projectors_and_rank`)**:
for every Euclidean unit vector `u : EuclideanSpace ℝ (Fin d)` (`‖u‖ = 1`):
1. `fockVacProj u + fockOccProj u = 1`;
2. `fockOccProj u` and `fockVacProj u` are symmetric, mutually orthogonal (`P_u Q_u = Q_u P_u = 0`),
   and idempotent (`P_u^2 = P_u`, `Q_u^2 = Q_u`);
3. both projectors have trace `2^(d - 1)` and **exact matrix rank** `2^(d - 1)` (matching the
   ranks of `dirWedge u` and `dirContract u`). -/
theorem fock_unit_projectors_and_rank {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    fockVacProj u + fockOccProj u = 1 ∧
      (fockOccProj u)ᵀ = fockOccProj u ∧
      (fockVacProj u)ᵀ = fockVacProj u ∧
      fockOccProj u * fockVacProj u = 0 ∧
      fockVacProj u * fockOccProj u = 0 ∧
      fockOccProj u * fockOccProj u = fockOccProj u ∧
      fockVacProj u * fockVacProj u = fockVacProj u ∧
      (fockOccProj u).trace = (2 : ℝ) ^ (d - 1) ∧
      (fockVacProj u).trace = (2 : ℝ) ^ (d - 1) ∧
      (fockOccProj u).rank = 2 ^ (d - 1) ∧
      (fockVacProj u).rank = 2 ^ (d - 1) ∧
      (dirWedge u).rank = 2 ^ (d - 1) ∧
      (dirContract u).rank = 2 ^ (d - 1) := by
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one hu
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsum : fockVacProj u + fockOccProj u = 1 := by
    unfold fockVacProj fockOccProj
    rw [dirContract_mul_dirWedge_add, huu, one_smul]
  have hPsym : (fockOccProj u)ᵀ = fockOccProj u := by
    simp [fockOccProj, dirContract_eq_transpose_dirWedge, Matrix.transpose_mul]
  have hQsym : (fockVacProj u)ᵀ = fockVacProj u := by
    simp [fockVacProj, dirContract_eq_transpose_dirWedge, Matrix.transpose_mul]
  have hPQ : fockOccProj u * fockVacProj u = 0 := by
    calc fockOccProj u * fockVacProj u
        = dirWedge u * (dirContract u * dirContract u) * dirWedge u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = 0 := by rw [dirContract_sq_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hQP : fockVacProj u * fockOccProj u = 0 := by
    calc fockVacProj u * fockOccProj u
        = dirContract u * (dirWedge u * dirWedge u) * dirContract u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = 0 := by rw [dirWedge_sq_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hP2 : fockOccProj u * fockOccProj u = fockOccProj u := by
    calc fockOccProj u * fockOccProj u
        = fockOccProj u * (fockVacProj u + fockOccProj u) -
            fockOccProj u * fockVacProj u := by noncomm_ring
      _ = fockOccProj u := by rw [hsum, hPQ, Matrix.mul_one, sub_zero]
  have hQ2 : fockVacProj u * fockVacProj u = fockVacProj u := by
    calc fockVacProj u * fockVacProj u
        = (fockVacProj u + fockOccProj u) * fockVacProj u -
            fockOccProj u * fockVacProj u := by noncomm_ring
      _ = fockVacProj u := by rw [hsum, hPQ, Matrix.one_mul, sub_zero]
  obtain ⟨htrP, htrQ⟩ := trace_fockOccProj_eq hd u
  rw [hu, one_pow, one_mul] at htrP htrQ
  have hDP : dirContract u * fockOccProj u = dirContract u := by
    calc dirContract u * fockOccProj u
        = fockVacProj u * dirContract u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = (fockVacProj u + fockOccProj u) * dirContract u -
            dirWedge u * (dirContract u * dirContract u) := by
            simp [fockOccProj, add_mul, Matrix.mul_assoc]
      _ = dirContract u := by
            rw [hsum, Matrix.one_mul, dirContract_sq_zero, Matrix.mul_zero, sub_zero]
  have hLQ : dirWedge u * fockVacProj u = dirWedge u := by
    calc dirWedge u * fockVacProj u
        = fockOccProj u * dirWedge u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = (fockVacProj u + fockOccProj u) * dirWedge u -
            dirContract u * (dirWedge u * dirWedge u) := by
            simp [fockVacProj, add_mul, Matrix.mul_assoc]
      _ = dirWedge u := by
            rw [hsum, Matrix.one_mul, dirWedge_sq_zero, Matrix.mul_zero, sub_zero]
  have hrPD : (fockOccProj u).rank = (dirContract u).rank :=
    le_antisymm (Matrix.rank_mul_le_right _ _)
      (by simpa [hDP] using Matrix.rank_mul_le_right (dirContract u) (fockOccProj u))
  have hrQL : (fockVacProj u).rank = (dirWedge u).rank :=
    le_antisymm (Matrix.rank_mul_le_right _ _)
      (by simpa [hLQ] using Matrix.rank_mul_le_right (dirWedge u) (fockVacProj u))
  have hrDL : (dirContract u).rank = (dirWedge u).rank := by
    rw [dirContract_eq_transpose_dirWedge, Matrix.rank_transpose]
  have hr_sum : (fockOccProj u).rank + (fockVacProj u).rank = 2 * 2 ^ (d - 1) := by
    rw [rank_add_of_add_eq_one_mul_zero hsum hPQ hQP, Fintype.card_finset, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  have hrP : (fockOccProj u).rank = 2 ^ (d - 1) := by omega
  have hrQ : (fockVacProj u).rank = 2 ^ (d - 1) := by omega
  have hrL : (dirWedge u).rank = 2 ^ (d - 1) := by omega
  have hrD : (dirContract u).rank = 2 ^ (d - 1) := by omega
  exact ⟨hsum, hPsym, hQsym, hPQ, hQP, hP2, hQ2, htrP, htrQ, hrP, hrQ, hrL, hrD⟩

/-! ### 4.3 Bridge to `PartyTensor` Entanglement-Cut Rank and Projective Quantum `POVM`s -/

/-- Canonical enumeration `Finset (Fin d) ≃ Fin (2 ^ d)` of the Fock basis. -/
noncomputable def fockBasisEquiv (d : ℕ) : Finset (Fin d) ≃ Fin (2 ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Embed any rectangular matrix `M : Matrix (Fin m) (Fin n) K` as a two-party `PartyTensor K (Fin 2)`. -/
def matrixPartyTensor {K : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    PartyTensor K (Fin 2) where
  dim j := if j = 0 then m else n
  coeff α := M (α 0) (α 1)

theorem flatteningRank_matrixPartyTensor {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    flatteningRank {(0 : Fin 2)} (matrixPartyTensor M) = (M.rank : ℝ) := by
  let eR : CutIndex {(0 : Fin 2)} (matrixPartyTensor M).dim ≃ Fin m :=
    { toFun := fun r => r ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun i ⟨j, hj⟩ =>
        match j, hj with
        | ⟨0, _⟩, _ => i
        | ⟨1, _⟩, hj => False.elim (Nat.one_ne_zero (congrArg Fin.val (Finset.mem_singleton.mp hj)))
        | ⟨_ + 2, hlt⟩, _ => False.elim (by omega)
      left_inv := fun r => by
        funext ⟨j, hj⟩
        match j, hj with
        | ⟨0, _⟩, _ => rfl
        | ⟨1, _⟩, hj =>
          exact False.elim (Nat.one_ne_zero (congrArg Fin.val (Finset.mem_singleton.mp hj)))
        | ⟨_ + 2, hlt⟩, _ => exact False.elim (by omega)
      right_inv := fun _ => rfl }
  let eC : CutIndex (complCut {(0 : Fin 2)}) (matrixPartyTensor M).dim ≃ Fin n :=
    { toFun := fun c => c ⟨1, by simp [complCut]⟩
      invFun := fun k ⟨j, hj⟩ =>
        match j, hj with
        | ⟨0, _⟩, hj => False.elim ((Finset.mem_compl.mp hj) (Finset.mem_singleton_self 0))
        | ⟨1, _⟩, _ => k
        | ⟨_ + 2, hlt⟩, _ => False.elim (by omega)
      left_inv := fun c => by
        funext ⟨j, hj⟩
        match j, hj with
        | ⟨0, _⟩, hj => exact False.elim ((Finset.mem_compl.mp hj) (Finset.mem_singleton_self 0))
        | ⟨1, _⟩, _ => rfl
        | ⟨_ + 2, hlt⟩, _ => exact False.elim (by omega)
      right_inv := fun _ => rfl }
  have hre : Matrix.reindex eR eC (flatteningMatrix {(0 : Fin 2)} (matrixPartyTensor M)) = M := by
    rw [Matrix.reindex_apply]
    ext i k
    change M (mergeCutIndex {(0 : Fin 2)} (eR.symm i) (eC.symm k) 0)
        (mergeCutIndex {(0 : Fin 2)} (eR.symm i) (eC.symm k) 1) = M i k
    have h0 : mergeCutIndex {(0 : Fin 2)} (eR.symm i) (eC.symm k) 0 = i := by
      simp [mergeCutIndex]
      exact eR.apply_symm_apply i
    have h1 : mergeCutIndex {(0 : Fin 2)} (eR.symm i) (eC.symm k) 1 = k := by
      simp [mergeCutIndex]
      exact eC.apply_symm_apply k
    rw [h0, h1]
  have hr : (flatteningMatrix {(0 : Fin 2)} (matrixPartyTensor M)).rank = M.rank := by
    calc (flatteningMatrix {(0 : Fin 2)} (matrixPartyTensor M)).rank
        = (Matrix.reindex eR eC (flatteningMatrix {(0 : Fin 2)} (matrixPartyTensor M))).rank :=
          (Matrix.rank_reindex eR eC _).symm
      _ = M.rank := by rw [hre]
  simp [flatteningRank, hr]

/-- Two-party `PartyTensor ℝ (Fin 2)` induced by the directional Fock occupation projector `fockOccProj u`. -/
noncomputable def fockOccTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    PartyTensor ℝ (Fin 2) :=
  matrixPartyTensor (Matrix.reindex (fockBasisEquiv d) (fockBasisEquiv d) (fockOccProj u))

/-- **Bipartite `PartyTensor` Realization of Directional Fock Projectors**:
for every Euclidean unit vector `‖u‖ = 1` in `ℝ^d`, `fockOccTensor u` has entanglement-cut rank
`2^(d - 1)` and logarithmic spectral price `d - 1` ebits across `({0}, {1})` (in particular, `1`
ebit for `d = 2` in *every* planar direction `u ∈ S¹`). -/
theorem flatteningRank_fockOccTensor {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    flatteningRank {(0 : Fin 2)} (fockOccTensor u) = (2 : ℝ) ^ (d - 1) ∧
      price (flatteningSpectralPoint {(0 : Fin 2)} (by simp) ⟨1, by simp⟩) (fockOccTensor u) =
        ((d - 1 : ℕ) : ℝ) := by
  have hrP : (fockOccProj u).rank = 2 ^ (d - 1) := (fock_unit_projectors_and_rank hu).2.2.2.2.2.2.2.2.2.1
  have hrank : flatteningRank {(0 : Fin 2)} (fockOccTensor u) = (2 : ℝ) ^ (d - 1) := by
    rw [fockOccTensor, flatteningRank_matrixPartyTensor, Matrix.rank_reindex, hrP]
    push_cast
    rfl
  refine ⟨hrank, ?_⟩
  simp only [price, flatteningSpectralPoint, hrank, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Projective Quantum `POVM` Along Euclidean Direction `u` (`fockDirectionPOVM`)**:
for any unit vector `‖u‖ = 1`, `true ↦ fockOccProj u` and `false ↦ fockVacProj u` (lifted to `ℂ`)
form a projective binary `POVM` on the $2^d$-dimensional Fock space `Finset (Fin d)`. -/
noncomputable def fockDirectionPOVM {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    POVM (Finset (Fin d)) Bool where
  effect b := ((if b then fockOccProj u else fockVacProj u).map Complex.ofRealHom)
  posSemidef b := by
    obtain ⟨_, hPsym, hQsym, _, _, hP2, hQ2, _⟩ := fock_unit_projectors_and_rank hu
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hher : ((fockVacProj u).map Complex.ofRealHom)ᴴ =
          (fockVacProj u).map Complex.ofRealHom := by
        ext t s
        have hts := congrFun (congrFun hQsym t) s
        simp [conjTranspose_apply, ← hts, transpose_apply]
      have hidem : (fockVacProj u).map Complex.ofRealHom *
          (fockVacProj u).map Complex.ofRealHom = (fockVacProj u).map Complex.ofRealHom := by
        rw [← Matrix.map_mul, hQ2]
      have hpos := posSemidef_conjTranspose_mul_self ((fockVacProj u).map Complex.ofRealHom)
      rwa [hher, hidem] at hpos
    · have hher : ((fockOccProj u).map Complex.ofRealHom)ᴴ =
          (fockOccProj u).map Complex.ofRealHom := by
        ext t s
        have hts := congrFun (congrFun hPsym t) s
        simp [conjTranspose_apply, ← hts, transpose_apply]
      have hidem : (fockOccProj u).map Complex.ofRealHom *
          (fockOccProj u).map Complex.ofRealHom = (fockOccProj u).map Complex.ofRealHom := by
        rw [← Matrix.map_mul, hP2]
      have hpos := posSemidef_conjTranspose_mul_self ((fockOccProj u).map Complex.ofRealHom)
      rwa [hher, hidem] at hpos
  sum_eq_one := by
    have hsum := (fock_unit_projectors_and_rank hu).1
    ext t s
    have hts := congrFun (congrFun hsum t) s
    simp only [Matrix.add_apply] at hts
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Matrix.add_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe]
    rw [add_comm, ← Complex.ofReal_add, hts]
    by_cases h : t = s <;> simp [h, Matrix.one_apply]

theorem fockDirectionPOVM_isProjective {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    (fockDirectionPOVM u hu).IsProjective := by
  obtain ⟨_, _, _, hPQ, hQP, hP2, hQ2, _⟩ := fock_unit_projectors_and_rank hu
  intro a b
  cases a <;> cases b <;>
    simp only [fockDirectionPOVM, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      ← Matrix.map_mul, hQ2, hQP, hPQ, hP2]
  · ext t s; simp
  · ext t s; simp

/-- Single-fermion Fock state vector $L(v)|\emptyset\rangle$ along Euclidean direction `v`. -/
noncomputable def fockModeVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : Finset (Fin d)) : ℂ :=
  (dirWedge v s ∅ : ℂ)

lemma fockModeVec_normSq_sum {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∑ s : Finset (Fin d), Complex.normSq (fockModeVec v s) = 1 := by
  have hv2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hsum : ∑ s : Finset (Fin d), (dirWedge v s ∅) ^ 2 = (fockVacProj v) ∅ ∅ := by
    simp only [fockVacProj, dirContract_eq_transpose_dirWedge, Matrix.mul_apply,
      Matrix.transpose_apply, sq]
  have hocc0 : (fockOccProj v) ∅ ∅ = 0 := by
    simp only [fockOccProj, Matrix.mul_apply, dirContract_apply_empty, mul_zero,
      Finset.sum_const_zero]
  have hvac1 : (fockVacProj v) ∅ ∅ = 1 := by
    have h := congrFun (congrFun (dirContract_mul_dirWedge_add v v) ∅) ∅
    simp only [hv2, one_smul, Matrix.add_apply, Matrix.one_apply, ↓reduceIte] at h
    change fockVacProj v ∅ ∅ + fockOccProj v ∅ ∅ = 1 at h
    linarith
  simp only [fockModeVec, Complex.normSq_ofReal, ← sq, hsum, hvac1]

/-- Pure single-fermion quantum `DensityOp` $L(v)|\emptyset\rangle\langle\emptyset|D(v)$ created in
Euclidean mode `‖v‖ = 1`. -/
noncomputable def fockModeState {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    DensityOp (Finset (Fin d)) :=
  DensityOp.pureState (fockModeVec v) (fockModeVec_normSq_sum hv)

/-- **Fock Directional Malus's Law (`bornProb_fockModeState_true`)**:
measuring `fockDirectionPOVM u hu` on the single-fermion Fock mode `fockModeState v hv` yields
exact Born probabilities `⟪u, v⟫^2` (`true`) and `1 - ⟪u, v⟫^2` (`false`). -/
theorem bornProb_fockModeState_true {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    bornProb (fockModeState v hv) (fockDirectionPOVM u hu) true = ⟪u, v⟫ ^ 2 ∧
      bornProb (fockModeState v hv) (fockDirectionPOVM u hu) false = 1 - ⟪u, v⟫ ^ 2 := by
  have htrue : bornProb (fockModeState v hv) (fockDirectionPOVM u hu) true = ⟪u, v⟫ ^ 2 := by
    rw [fockModeState, bornProb_pureState]
    have hvec : ∀ t : Finset (Fin d),
        ((dirContract u * dirWedge v) t ∅) = if t = ∅ then ⟪u, v⟫ else 0 := by
      intro t
      have h := congrFun (congrFun (dirContract_mul_dirWedge_add u v) t) ∅
      have hLD0 : (dirWedge v * dirContract u) t ∅ = 0 := by
        simp only [Matrix.mul_apply, dirContract_apply_empty, mul_zero, Finset.sum_const_zero]
      simp only [Matrix.add_apply, hLD0, add_zero, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h
      rw [h]
      by_cases ht : t = ∅ <;> simp [ht]
    have hquad :
        (star (fockModeVec v) ⬝ᵥ (fockDirectionPOVM u hu true *ᵥ fockModeVec v)).re =
          ∑ s : Finset (Fin d), dirWedge v s ∅ *
            ∑ r : Finset (Fin d), fockOccProj u s r * dirWedge v r ∅ := by
      simp only [fockDirectionPOVM, ↓reduceIte, dotProduct, mulVec, fockModeVec, Pi.star_apply,
        RCLike.star_def, Complex.conj_ofReal, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hquad]
    have hmat :
        (∑ s : Finset (Fin d), dirWedge v s ∅ *
            ∑ r : Finset (Fin d), fockOccProj u s r * dirWedge v r ∅) =
          ∑ t : Finset (Fin d), ((dirContract u * dirWedge v) t ∅) ^ 2 := by
      set w : Finset (Fin d) → ℝ := fun t => (dirContract u * dirWedge v) t ∅
      have h1 : ∀ s : Finset (Fin d),
          (∑ r : Finset (Fin d), fockOccProj u s r * dirWedge v r ∅) =
            ∑ t : Finset (Fin d), dirWedge u s t * w t := by
        intro s
        have hassoc : (fockOccProj u * dirWedge v) s ∅ =
            (dirWedge u * (dirContract u * dirWedge v)) s ∅ := by
          rw [fockOccProj, Matrix.mul_assoc]
        simpa only [Matrix.mul_apply, w] using hassoc
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpull : (∑ s : Finset (Fin d), dirWedge v s ∅ * (dirWedge u s t * w t)) =
          (∑ s : Finset (Fin d), dirWedge v s ∅ * dirWedge u s t) * w t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
      have hsum_s : (∑ s : Finset (Fin d), dirWedge v s ∅ * dirWedge u s t) = w t := by
        have ht : (dirContract v * dirWedge u)ᵀ = dirContract u * dirWedge v := by
          rw [Matrix.transpose_mul, dirContract_eq_transpose_dirWedge,
            dirContract_eq_transpose_dirWedge, Matrix.transpose_transpose]
        have htrans : (dirContract v * dirWedge u) ∅ t = w t :=
          congrFun (congrFun ht t) ∅
        rw [← htrans, dirContract_eq_transpose_dirWedge, Matrix.mul_apply]
        rfl
      rw [hpull, hsum_s, sq]
    rw [hmat, Finset.sum_eq_single ∅]
    · simp [hvec]
    · intro t _ ht; simp [hvec, ht]
    · intro habs; exact absurd (Finset.mem_univ ∅) habs
  refine ⟨htrue, ?_⟩
  have htot := sum_bornProb (fockModeState v hv) (fockDirectionPOVM u hu)
  rw [Fintype.sum_bool, htrue] at htot
  linarith

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Continuity of Directional Fock Expectation on `EuclideanSpace ℝ (Fin d)`**:
for *any* Fock density operator `ρ : DensityOp (Finset (Fin d))`, the directional occupation
expectation `u ↦ Re Tr(ρ · P_u)` is continuous on all of `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_fockOccExpectation {d : ℕ} (ρ : DensityOp (Finset (Fin d))) :
    Continuous fun u : EuclideanSpace ℝ (Fin d) =>
      (ρ.mat * (fockOccProj u).map Complex.ofRealHom).trace.re := by
  have hcoord : ∀ i : Fin d, Continuous fun u : EuclideanSpace ℝ (Fin d) => u i :=
    fun i => (EuclideanSpace.proj i).continuous
  have hL_entry : ∀ s t : Finset (Fin d),
      Continuous fun u : EuclideanSpace ℝ (Fin d) => dirWedge u s t := by
    intro s t
    simp only [dirWedge, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_sum_finset _ fun i _ => (hcoord i).mul continuous_const
  have hD_entry : ∀ s t : Finset (Fin d),
      Continuous fun u : EuclideanSpace ℝ (Fin d) => dirContract u s t := by
    intro s t
    simp only [dirContract_eq_transpose_dirWedge, Matrix.transpose_apply]
    exact hL_entry t s
  have hP_entry : ∀ s t : Finset (Fin d),
      Continuous fun u : EuclideanSpace ℝ (Fin d) => fockOccProj u s t := by
    intro s t
    simp only [fockOccProj, Matrix.mul_apply]
    exact continuous_sum_finset _ fun r _ => (hL_entry s r).mul (hD_entry r t)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.re_sum]
  refine continuous_sum_finset _ fun s _ => continuous_sum_finset _ fun t _ => ?_
  have hre : ∀ u : EuclideanSpace ℝ (Fin d),
      (ρ.mat s t * (fockOccProj u t s : ℂ)).re = (ρ.mat s t).re * fockOccProj u t s :=
    fun u => by simp [Complex.mul_re]
  simp_rw [hre]
  exact continuous_const.mul (hP_entry t s)

end FermionicFockProjectors

end SOA.Quantum

/-! ### Axiom Verification on Headline Theorems -/

#print axioms SOA.Quantum.flatteningRank_sharedRecord_of_split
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
#print axioms SOA.Quantum.extAlg_unit_projectors
#print axioms SOA.Quantum.dirContract_mul_dirWedge_add
#print axioms SOA.Quantum.fockVecMap_extAlgContract
#print axioms SOA.Quantum.fockVecMap_surjective
#print axioms SOA.Quantum.fock_unit_projectors_and_rank
#print axioms SOA.Quantum.flatteningRank_fockOccTensor
#print axioms SOA.Quantum.bornProb_fockModeState_true
#print axioms SOA.Quantum.continuous_fockOccExpectation
