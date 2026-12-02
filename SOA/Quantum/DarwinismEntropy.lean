import SOA.Quantum.QuantumDarwinism
import SOA.Quantum.RelativeEntropyDPI

set_option autoImplicit false

/-! # Quantum mutual information of coherent broadcast records

The broadcast amplitudes encode exact, orthogonal copies of one classical label.
The quantum mutual information changes when the fragment gains its first copy
and when it captures the last copy outside the system.
-/

namespace SOA.Quantum

open Finset Matrix
open scoped Kronecker

noncomputable section

variable {J : Type*} [DecidableEq J] {S A B C : Finset J} {q : ℕ}

/-- Split the indices on a disjoint union into the indices on its two parts. -/
def splitCutEquiv (d : J → ℕ) (h : Disjoint A B) :
    CutIndex (A ∪ B) d ≃ CutIndex A d × CutIndex B d where
  toFun x := (fun j => x ⟨j, mem_union_left _ j.property⟩,
              fun j => x ⟨j, mem_union_right _ j.property⟩)
  invFun x j := if hj : j.val ∈ A then x.1 ⟨j,hj⟩ else
    x.2 ⟨j, (mem_union.mp j.property).resolve_left hj⟩
  left_inv x := funext fun j => by dsimp only; split <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext j
    · exact dite_eq_left j.property
    · exact dite_eq_right (fun hj => disjoint_left.mp h hj j.property)

variable [Fintype J] (H : RecordSpace S q)

/-- Reduced joint state on a system and a disjoint fragment. -/
def bipartiteCutState (hS : S.Nonempty) (A B : Finset J) (h : Disjoint A B)
    (p : Bounded.Dist (Fin q)) : DensityOp (CutIndex A H.dim × CutIndex B H.dim) :=
  ((broadcastState H hS (A ∪ B) p).partialTraceRight).reindex (splitCutEquiv H.dim h)

omit [Fintype J] in
theorem vonNeumannEntropy_pointerMixture (h : (S ∩ A).Nonempty) (p : Bounded.Dist (Fin q)) :
    vonNeumannEntropy (pointerMixture H A p) = Bounded.shannonEntropy p :=
  vonNeumannEntropy_convexSum_basisState p (H.cut_injective h)

omit [Fintype J] in
theorem pointerMixture_eq_basisState_of_no_record (hA : ¬ (S ∩ A).Nonempty) (p : Bounded.Dist (Fin q))
    (a₀ : Fin q) : pointerMixture H A p = DensityOp.basisState (H.cut A a₀) := by
  have hc (a : Fin q) : H.cut A a = H.cut A a₀ := by
    funext j
    have hj : j.val ∉ S := fun hs => hA ⟨j.val, mem_inter.mpr ⟨hs,j.property⟩⟩
    apply Fin.ext
    exact (recordBasisIdx_val_of_notMem a hj).trans (recordBasisIdx_val_of_notMem a₀ hj).symm
  apply DensityOp.ext
  change (∑ a, p.pmf a • (DensityOp.basisState (H.cut A a)).mat) = _
  simp_rw [hc]
  rw [← Finset.sum_smul, p.sum_eq_one, one_smul]

omit [Fintype J] in
theorem vonNeumannEntropy_pointerMixture_le (p : Bounded.Dist (Fin q)) :
    vonNeumannEntropy (pointerMixture H A p) ≤ Bounded.shannonEntropy p := by
  by_cases hA : (S ∩ A).Nonempty
  · exact (vonNeumannEntropy_pointerMixture H hA p).le
  · obtain ⟨a, _⟩ := p.exists_pmf_pos
    rw [pointerMixture_eq_basisState_of_no_record H hA p a]
    simpa [DensityOp.basisState] using vonNeumannEntropy_nonneg (diagState p)

/-- The uniform pointer law is the uniform finite law on its label type. -/
theorem uniformLaw_fin (q : ℕ) [NeZero q] : uniformLaw (Fin q) = uniformPointer q := by
  ext a
  simp [uniformLaw, uniformPointer, one_div]

/-- The cut entropy is the label entropy when both sides contain a record, and zero otherwise. -/
theorem vonNeumannEntropy_reduced_broadcastState (hS : S.Nonempty) (A : Finset J)
    (p : Bounded.Dist (Fin q)) :
    vonNeumannEntropy (broadcastState H hS A p).partialTraceRight =
      if (S ∩ A).Nonempty ∧ (S \ A).Nonempty then Bounded.shannonEntropy p else 0 := by
  classical
  by_cases hE : (S \ A).Nonempty
  · rw [partialTraceRight_broadcastState_eq_pointerMixture H hS hE]
    by_cases hA : (S ∩ A).Nonempty
    · simp [hA, hE, vonNeumannEntropy_pointerMixture H hA]
    · obtain ⟨a₀, _⟩ := p.exists_pmf_pos
      have hm := pointerMixture_eq_basisState_of_no_record H hA p a₀
      rw [hm]
      simp [hA, DensityOp.basisState]
  · have hs : S ⊆ A := by
      intro j hj
      by_contra ha
      exact hE ⟨j, mem_sdiff.mpr ⟨hj,ha⟩⟩
    rw [broadcastState_factor_of_subset H hS hs, partialTraceRight_kronecker]
    simp [hE]

private def splitCutOfEq (d : J → ℕ) (h : Disjoint A B) (he : C = A ∪ B) :
    CutIndex C d ≃ CutIndex A d × CutIndex B d :=
  (Equiv.cast (congrArg (fun I => CutIndex I d) he)).trans (splitCutEquiv d h)

omit [Fintype J] in
private theorem splitCutOfEq_cut (h : Disjoint A B) (he : C = A ∪ B) (a : Fin q) :
    splitCutOfEq H.dim h he (H.cut C a) = (H.cut A a, H.cut B a) := by subst C; rfl

/-- Compatibility of the amplitudes when a partial trace is taken in stages. -/
private theorem broadcastVec_regroup (L : CutIndex C H.dim ≃ CutIndex A H.dim × CutIndex B H.dim)
    (R : CutIndex (complCut A) H.dim ≃ CutIndex B H.dim × CutIndex (complCut C) H.dim)
    (hl : ∀ a, L (H.cut C a) = (H.cut A a, H.cut B a))
    (hr : ∀ a, R (H.cut (complCut A) a) = (H.cut B a,H.cut (complCut C) a))
    (p : Bounded.Dist (Fin q)) (r : CutIndex A H.dim) (b : CutIndex B H.dim)
    (c : CutIndex (complCut C) H.dim) :
    broadcastVec H C p (L.symm (r,b),c) = broadcastVec H A p (r,R.symm (b,c)) := by
  unfold broadcastVec recordAmplitude
  apply sum_congr rfl
  intro a _
  simp only [RecordSpace.pair, Prod.mk.injEq, Equiv.eq_symm_apply, hl, hr, and_assoc]

private theorem partialTrace_regroup (hS : S.Nonempty) (h : Disjoint A B) (he : C = A ∪ B)
    (L : CutIndex C H.dim ≃ CutIndex A H.dim × CutIndex B H.dim)
    (hl : ∀ a, L (H.cut C a) = (H.cut A a,H.cut B a)) (p : Bounded.Dist (Fin q)) :
    (((broadcastState H hS C p).partialTraceRight).reindex L).partialTraceRight =
      (broadcastState H hS A p).partialTraceRight := by
  have hbc : Disjoint B (complCut C) := disjoint_left.mpr fun j hj hc =>
    mem_compl.mp hc (he ▸ mem_union_right A hj)
  have hec : complCut A = B ∪ complCut C := by
    ext j
    simp only [complCut, mem_compl, mem_union, he]
    have hd : j ∈ A → j ∉ B := fun hj => disjoint_left.mp h hj
    tauto
  let R := splitCutOfEq H.dim hbc hec
  have hr := splitCutOfEq_cut H hbc hec
  ext r t
  change (∑ b, ∑ c, broadcastVec H C p (L.symm (r,b),c) * star (broadcastVec H C p (L.symm (t,b),c))) =
    ∑ z, broadcastVec H A p (r,z) * star (broadcastVec H A p (t,z))
  rw [← R.symm.sum_comp (fun z => broadcastVec H A p (r,z) * star (broadcastVec H A p (t,z))),
    Fintype.sum_prod_type]
  simp_rw [broadcastVec_regroup H L R hl hr]

theorem partialTraceRight_bipartiteCutState (hS : S.Nonempty) (h : Disjoint A B)
    (p : Bounded.Dist (Fin q)) :
    (bipartiteCutState H hS A B h p).partialTraceRight = (broadcastState H hS A p).partialTraceRight :=
  partialTrace_regroup H hS h rfl _ (fun _ => rfl) p

theorem partialTraceLeft_bipartiteCutState (hS : S.Nonempty) (h : Disjoint A B)
    (p : Bounded.Dist (Fin q)) :
    (bipartiteCutState H hS A B h p).partialTraceLeft = (broadcastState H hS B p).partialTraceRight :=
  partialTrace_regroup H hS h.symm (union_comm A B)
    ((splitCutEquiv H.dim h).trans (Equiv.prodComm _ _)) (fun _ => rfl) p

theorem mutualInfo_cut (hS : S.Nonempty) (h : Disjoint A B) (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H hS A B h p) =
      vonNeumannEntropy (broadcastState H hS A p).partialTraceRight +
      vonNeumannEntropy (broadcastState H hS B p).partialTraceRight -
      vonNeumannEntropy (broadcastState H hS (A ∪ B) p).partialTraceRight := by
  rw [quantumMutualInfo, partialTraceRight_bipartiteCutState, partialTraceLeft_bipartiteCutState,
    bipartiteCutState, vonNeumannEntropy_reindex]

private theorem mutualInfo_zero_of_disjoint_right (hS : S.Nonempty) (h : Disjoint A B)
    (hB : Disjoint S B) (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H hS A B h p) = 0 := by
  have hEmpty : S ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hB
  have hInt : S ∩ (A ∪ B) = S ∩ A := by
    rw [inter_union_distrib_left, hEmpty, union_empty]
  have hDiff : S \ (A ∪ B) = S \ A := by
    ext j
    simp only [mem_sdiff, mem_union]
    have hd : j ∈ S → j ∉ B := fun hj => disjoint_left.mp hB hj
    tauto
  simp [mutualInfo_cut, vonNeumannEntropy_reduced_broadcastState, hEmpty, hInt, hDiff]

/-- If either observer has no recording site, the two cuts share no information. -/
theorem quantumMutualInfo_bipartiteCutState_of_disjoint (hS : S.Nonempty) (h : Disjoint A B)
    (hd : Disjoint S A ∨ Disjoint S B) (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H hS A B h p) = 0 := by
  rcases hd with ha | hb
  · rw [mutualInfo_cut, add_comm, union_comm A B, ← mutualInfo_cut H hS h.symm]
    exact mutualInfo_zero_of_disjoint_right H hS h.symm ha p
  · exact mutualInfo_zero_of_disjoint_right H hS h hb p

theorem quantumMutualInfo_bipartiteCutState_plateau (h : Disjoint A B)
    (hA : (S ∩ A).Nonempty) (hB : (S ∩ B).Nonempty) (hE : (S \ (A ∪ B)).Nonempty)
    (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H (hA.mono inter_subset_left) A B h p) =
      Bounded.shannonEntropy p := by
  have ha : (S \ A).Nonempty := hE.mono (sdiff_subset_sdiff_right S subset_union_left)
  have hb : (S \ B).Nonempty := hE.mono (sdiff_subset_sdiff_right S subset_union_right)
  have hab : (S ∩ (A ∪ B)).Nonempty := hA.mono fun _ hj =>
    mem_inter.mpr ⟨(mem_inter.mp hj).1, mem_union_left _ (mem_inter.mp hj).2⟩
  simp [mutualInfo_cut, vonNeumannEntropy_reduced_broadcastState, hA, hB, ha, hb, hab, hE]

theorem quantumMutualInfo_bipartiteCutState_fullCapture (h : Disjoint A B)
    (hA : (S ∩ A).Nonempty) (hB : (S ∩ B).Nonempty) (hFull : S ⊆ A ∪ B)
    (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H (hA.mono inter_subset_left) A B h p) =
      2 * Bounded.shannonEntropy p := by
  have ha : (S \ A).Nonempty := hB.mono fun j hj =>
    mem_sdiff.mpr ⟨(mem_inter.mp hj).1, fun hjA => disjoint_left.mp h hjA (mem_inter.mp hj).2⟩
  have hb : (S \ B).Nonempty := hA.mono fun j hj =>
    mem_sdiff.mpr ⟨(mem_inter.mp hj).1, disjoint_left.mp h (mem_inter.mp hj).2⟩
  simp [mutualInfo_cut, vonNeumannEntropy_reduced_broadcastState, hA, hB, ha, hb,
    sdiff_eq_empty_iff_subset.mpr hFull, two_mul]

/-- Mutual information of any two disjoint broadcast cuts, including spectator and empty cuts. -/
theorem quantumMutualInfo_bipartiteCutState (hS : S.Nonempty) (h : Disjoint A B) (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H hS A B h p) =
      if (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty then
        if S ⊆ A ∪ B then 2 * Bounded.shannonEntropy p else Bounded.shannonEntropy p
      else 0 := by
  split_ifs with hab hFull
  · exact quantumMutualInfo_bipartiteCutState_fullCapture H h hab.1 hab.2 hFull p
  · exact quantumMutualInfo_bipartiteCutState_plateau H h hab.1 hab.2 (sdiff_nonempty.mpr hFull) p
  · apply quantumMutualInfo_bipartiteCutState_of_disjoint H hS h _ p
    simpa only [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty, not_and_or] using hab

/-- Full capture for arbitrary cuts, including an empty fragment or a system with no record. -/
theorem quantumMutualInfo_bipartiteCutState_fullCapture_eq_ite (hS : S.Nonempty)
    (h : Disjoint A B) (hFull : S ⊆ A ∪ B) (p : Bounded.Dist (Fin q)) :
    quantumMutualInfo (bipartiteCutState H hS A B h p) =
      if (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty then 2 * Bounded.shannonEntropy p else 0 := by
  simp [quantumMutualInfo_bipartiteCutState, hFull]

/-- Two local pointer readouts recover the label information even after full capture. -/
theorem mutualInfo_localPointer [NeZero q] (h : Disjoint A B) {j k : J}
    (hj : j ∈ A) (hjs : j ∈ S) (hk : k ∈ B) (hks : k ∈ S) (p : Bounded.Dist (Fin q)) :
    Bounded.mutualInfo2 (bornDist (bipartiteCutState H ⟨j,hjs⟩ A B h p)
      ((observerPointerPOVM H hj).kronecker (observerPointerPOVM H hk))) = Bounded.shannonEntropy p := by
  have Hdist : bornDist (bipartiteCutState H ⟨j,hjs⟩ A B h p)
        ((observerPointerPOVM H hj).kronecker (observerPointerPOVM H hk)) =
      bornDist (broadcastState H ⟨j,hjs⟩ (A ∪ B) p)
        ((jointPointerPOVM H (mem_union_left B hj) (mem_union_right A hk)).liftLeft _) := by
    apply Bounded.Dist.ext
    intro ab
    change bornProb _ _ ab = bornProb _ _ ab
    rw [bornProb_liftLeft_eq_partialTraceRight, observerPointerPOVM, observerPointerPOVM,
      kronecker_ofFunction]
    exact (bornProb_reindex_ofFunction _ (splitCutEquiv H.dim h) _ ab).trans (by rfl)
  rw [Hdist]
  exact mutualInfo_broadcastState_joint H ⟨j,hjs⟩ p (mem_union_left B hj) hjs (mem_union_right A hk) hks

/-- Local projective pointer readout attains the entire quantum mutual information
on the redundancy plateau. -/
theorem mutualInfo_localPointer_plateau [NeZero q] (h : Disjoint A B) {j k : J}
    (hj : j ∈ A) (hjs : j ∈ S) (hk : k ∈ B) (hks : k ∈ S) (hE : (S \ (A ∪ B)).Nonempty)
    (p : Bounded.Dist (Fin q)) :
    let ρ := bipartiteCutState H ⟨j,hjs⟩ A B h p
    let E := (observerPointerPOVM H hj).kronecker (observerPointerPOVM H hk)
    Bounded.mutualInfo2 (bornDist ρ E) = Bounded.shannonEntropy p ∧
      Bounded.shannonEntropy p = quantumMutualInfo ρ := by
  exact ⟨mutualInfo_localPointer H h hj hjs hk hks p,
    (quantumMutualInfo_bipartiteCutState_plateau H h ⟨j,mem_inter.mpr ⟨hjs,hj⟩⟩
      ⟨k,mem_inter.mpr ⟨hks,hk⟩⟩ hE p).symm⟩

/-- On the plateau the joint state is a mixture of matching local basis records. -/
theorem bipartiteCutState_eq_recordMixture (hS : S.Nonempty) (h : Disjoint A B)
    (hE : (S \ (A ∪ B)).Nonempty) (p : Bounded.Dist (Fin q)) :
    bipartiteCutState H hS A B h p = DensityOp.convexSum p (fun a =>
      (DensityOp.basisState (H.cut A a)).kronecker (DensityOp.basisState (H.cut B a))) := by
  rw [bipartiteCutState, partialTraceRight_broadcastState_eq_pointerMixture H hS hE]
  ext ⟨r,s⟩ ⟨t,u⟩
  simp only [DensityOp.reindex, submatrix_apply, pointerMixture, DensityOp.convexSum, Matrix.sum_apply,
    Matrix.smul_apply, DensityOp.kronecker, Matrix.kronecker_apply, DensityOp.basisState_mat_apply]
  apply sum_congr rfl
  intro a _
  have hi (z : CutIndex A H.dim × CutIndex B H.dim) :
      (splitCutEquiv H.dim h).symm z = H.cut (A ∪ B) a ↔ z = (H.cut A a, H.cut B a) :=
    (splitCutEquiv H.dim h).symm_apply_eq
  simp only [hi, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A computational readout on the first register only sees the diagonal blocks indexed by that register. -/
private theorem bornProb_ofFunction_kronecker_congr {m n α β : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] [Fintype β]
    (ρ σ : DensityOp (m × n)) (hblk : ∀ r u v, ρ.mat (r,u) (r,v) = σ.mat (r,u) (r,v))
    (f : m → α) (E : POVM n β) (a : α) (b : β) :
    bornProb ρ ((POVM.ofFunction f).kronecker E) (a,b) =
      bornProb σ ((POVM.ofFunction f).kronecker E) (a,b) := by
  unfold bornProb
  apply congrArg Complex.re
  simp only [Matrix.trace]
  apply sum_congr rfl
  rintro ⟨r,u⟩ _
  apply sum_congr rfl
  rintro ⟨t,v⟩ _
  by_cases he : t = r
  · subst t
    exact congrArg (fun z : ℂ => z * _) (hblk r u v)
  · simp [POVM.kronecker, POVM.ofFunction, Matrix.diagonal_apply_ne _ he]

/-- Conditioning on a local pointer label prepares its matching basis state on the fragment.
This holds even when the state on the two cuts retains coherence between distinct labels. -/
theorem bornDist_pointer_kronecker [NeZero q] {β : Type*} [Fintype β] (h : Disjoint A B)
    {j : J} (hj : j ∈ A) (hs : j ∈ S) (p : Bounded.Dist (Fin q)) (E : POVM (CutIndex B H.dim) β) :
    bornDist (bipartiteCutState H ⟨j,hs⟩ A B h p) ((observerPointerPOVM H hj).kronecker E) =
      ensembleOutcomeDist p (fun a => DensityOp.basisState (H.cut B a)) E := by
  let L := splitCutEquiv H.dim h
  let C := complCut (A ∪ B)
  let μ := DensityOp.convexSum p fun a =>
    (DensityOp.basisState (H.cut A a)).kronecker (DensityOp.basisState (H.cut B a))
  have hlabel {a : Fin q} {r : CutIndex A H.dim} (hr : H.cut A a = r) : a = readPointer H hj r := by
    rw [← hr, readPointer_cut H hj hs]
  have hpair (a : Fin q) r b c :
      H.pair (A ∪ B) a = (L.symm (r,b),c) ↔
        (H.cut A a = r ∧ H.cut B a = b) ∧ H.cut C a = c := by
    change (_, _) = (_, _) ↔ _
    rw [Prod.mk.injEq, Equiv.eq_symm_apply]
    exact and_congr_left fun _ => Iff.of_eq (Prod.mk.injEq ..)
  have hamp (r b c) :
      broadcastVec H (A ∪ B) p (L.symm (r,b),c) =
        let a := readPointer H hj r
        if (H.cut A a = r ∧ H.cut B a = b) ∧ H.cut C a = c then (Real.sqrt (p.pmf a) : ℂ) else 0 := by
    simp only [broadcastVec, recordAmplitude, hpair]
    apply sum_eq_single (readPointer H hj r)
    · intro a _ ha
      exact ite_eq_right fun z => ha (hlabel z.1.1)
    · simp
  have hblk (r u v) : (bipartiteCutState H ⟨j,hs⟩ A B h p).mat (r,u) (r,v) = μ.mat (r,u) (r,v) := by
    let a := readPointer H hj r
    change (∑ c, broadcastVec H (A ∪ B) p (L.symm (r,u),c) *
      star (broadcastVec H (A ∪ B) p (L.symm (r,v),c))) = _
    simp only [μ, DensityOp.convexSum, Matrix.sum_apply, Matrix.smul_apply, DensityOp.kronecker,
      Matrix.kronecker_apply, DensityOp.basisState_mat_apply, Complex.real_smul]
    rw [sum_eq_single (H.cut C a) (fun c _ hc => by simp [hamp, a, Ne.symm hc]) (by simp)]
    rw [sum_eq_single a]
    · simp only [hamp, show readPointer H hj r = a from rfl, and_true, eq_self, and_self]
      split_ifs <;> first
        | solve | simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg a)]
        | exfalso; grind only
    · intro t _ ht
      have hn : r ≠ H.cut A t := fun he => ht (hlabel he.symm)
      simp [hn]
    · simp
  apply Bounded.Dist.ext
  rintro ⟨a,b⟩
  change bornProb _ _ _ = p.pmf a * bornProb _ E b
  rw [observerPointerPOVM, bornProb_ofFunction_kronecker_congr _ μ hblk]
  simp [μ, bornProb_convexSum, bornProb_productState, bornProb_basisState_ofFunction,
    readPointer_cut H hj hs, ite_mul, mul_ite]

/-- Holevo's bound limits a pointer readout paired with any fragment POVM to the label entropy. -/
theorem mutualInfo_pointer_kronecker_le_shannonEntropy [NeZero q] {β : Type*} [Fintype β]
    (h : Disjoint A B) {j : J} (hj : j ∈ A) (hs : j ∈ S) (p : Bounded.Dist (Fin q))
    (E : POVM (CutIndex B H.dim) β) :
    Bounded.mutualInfo2 (bornDist (bipartiteCutState H ⟨j,hs⟩ A B h p)
      ((observerPointerPOVM H hj).kronecker E)) ≤ Bounded.shannonEntropy p := by
  rw [bornDist_pointer_kronecker H h hj hs p E]
  calc
    _ ≤ vonNeumannEntropy (pointerMixture H B p) := by
      simpa [pointerMixture, DensityOp.basisState] using holevo_bound p (fun a => DensityOp.basisState (H.cut B a)) E
    _ ≤ _ := vonNeumannEntropy_pointerMixture_le H p

/-- On the plateau the Holevo limit coincides with the quantum mutual information. -/
theorem mutualInfo_localPOVM_le_plateau [NeZero q] {β : Type*} [Fintype β]
    (h : Disjoint A B) {j : J} (hj : j ∈ A) (hs : j ∈ S)
    (hB : (S ∩ B).Nonempty) (hE : (S \ (A ∪ B)).Nonempty) (p : Bounded.Dist (Fin q))
    (E : POVM (CutIndex B H.dim) β) :
    Bounded.mutualInfo2 (bornDist (bipartiteCutState H ⟨j,hs⟩ A B h p)
      ((observerPointerPOVM H hj).kronecker E)) ≤
      quantumMutualInfo (bipartiteCutState H ⟨j,hs⟩ A B h p) := by
  rw [quantumMutualInfo_bipartiteCutState_plateau H h ⟨j,mem_inter.mpr ⟨hs,hj⟩⟩ hB hE]
  exact mutualInfo_pointer_kronecker_le_shannonEntropy H h hj hs p E

/-- At full capture every fragment POVM leaves at least the label entropy inaccessible
to a classical pointer readout. Measuring the fragment pointer attains this gap exactly. -/
theorem fullCapture_pointer_discord_gap [NeZero q] {β : Type*} [Fintype β]
    (h : Disjoint A B) {j k : J} (hj : j ∈ A) (hs : j ∈ S) (hk : k ∈ B) (hks : k ∈ S)
    (hFull : S ⊆ A ∪ B) (p : Bounded.Dist (Fin q)) (E : POVM (CutIndex B H.dim) β) :
    let ρ := bipartiteCutState H ⟨j,hs⟩ A B h p
    let EA := observerPointerPOVM H hj
    Bounded.shannonEntropy p ≤ quantumMutualInfo ρ - Bounded.mutualInfo2 (bornDist ρ (EA.kronecker E)) ∧
      quantumMutualInfo ρ - Bounded.mutualInfo2 (bornDist ρ (EA.kronecker (observerPointerPOVM H hk))) =
        Bounded.shannonEntropy p := by
  dsimp only
  rw [quantumMutualInfo_bipartiteCutState_fullCapture H h ⟨j,mem_inter.mpr ⟨hs,hj⟩⟩
    ⟨k,mem_inter.mpr ⟨hks,hk⟩⟩ hFull, mutualInfo_localPointer H h hj hs hk hks]
  constructor <;> linarith [mutualInfo_pointer_kronecker_le_shannonEntropy H h hj hs p E]


end

end SOA.Quantum

#print axioms SOA.Quantum.splitCutEquiv
#print axioms SOA.Quantum.bipartiteCutState
#print axioms SOA.Quantum.partialTraceRight_bipartiteCutState
#print axioms SOA.Quantum.partialTraceLeft_bipartiteCutState
#print axioms SOA.Quantum.vonNeumannEntropy_pointerMixture
#print axioms SOA.Quantum.vonNeumannEntropy_reduced_broadcastState
#print axioms SOA.Quantum.quantumMutualInfo_bipartiteCutState_of_disjoint
#print axioms SOA.Quantum.quantumMutualInfo_bipartiteCutState_plateau
#print axioms SOA.Quantum.quantumMutualInfo_bipartiteCutState_fullCapture
#print axioms SOA.Quantum.quantumMutualInfo_bipartiteCutState_fullCapture_eq_ite
#print axioms SOA.Quantum.mutualInfo_localPointer_plateau
#print axioms SOA.Quantum.bipartiteCutState_eq_recordMixture
#print axioms SOA.Quantum.mutualInfo_localPOVM_le_plateau
#print axioms SOA.Quantum.mutualInfo_cut
#print axioms SOA.Quantum.quantumMutualInfo_bipartiteCutState
#print axioms SOA.Quantum.mutualInfo_localPointer
#print axioms SOA.Quantum.bornDist_pointer_kronecker
#print axioms SOA.Quantum.mutualInfo_pointer_kronecker_le_shannonEntropy
#print axioms SOA.Quantum.fullCapture_pointer_discord_gap
