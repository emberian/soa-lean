import SOA.Quantum.SelfEvidence
import SOA.Quantum.SpectralGeometry
import SOA.Quantum.GaussianMeanWidth

set_option autoImplicit false

/-!
# Coherent broadcasts of a finite classical record

A record of alphabet size `q` occupies the first `q` levels of each recording site.
Spectators stay in their vacuum vector. The ambient local spaces may be larger than
these supports. Across any cut, the environment either distinguishes all pointer
values or occupies one fixed vector. These alternatives give the reduced state and
its purity.

For uniform weights the amplitudes are the normalized coefficients of the shared
record tensor. Its spectral price obeys convex-hull rigidity whenever a spectral
point realizes the Gaussian mean widths of the specified sites.
-/

namespace SOA.Quantum

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace PartyTensor

/-- Scaling `wire 0 1 2` over `ℂ` by `1 / √2` equals the shared Bell state vector `phiPlusVec`. -/
theorem wire_twoQubit_scaled_eq_phiPlusVec (p : Fin 2 × Fin 2) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (wire (K := ℂ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p) =
      phiPlusVec p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [wire_twoQubit_coeff, phiPlusVec, phiPlusVecReal]

/-- **Bridge to `SOA.Bell.phiPlus`**: contracting a real two-qubit observable `M : SOA.Bell.Op4`
against the normalized binary wire `(1/√2) wire 0 1 2` reproduces the maximally entangled Bell state
functional `SOA.Bell.phiPlus M`. -/
theorem wire_twoQubit_expectation_eq_phiPlus (M : SOA.Bell.Op4) :
    (1 / 2 : ℝ) *
      (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        (wire (K := ℝ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p) *
          M p q *
          (wire (K := ℝ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx q)) =
      SOA.Bell.phiPlus M := by
  simp only [wire_twoQubit_coeff, Fintype.sum_prod_type, Fin.sum_univ_two, SOA.Bell.phiPlus,
    LinearMap.coe_mk, AddHom.coe_mk]
  norm_num
  ring

end PartyTensor

section Amplitudes

variable {α n : Type*} [Fintype α] [Fintype n] [DecidableEq n]

/-- Place the square-root weights at the basis indices `e a`. -/
noncomputable def recordAmplitude (p : Bounded.Dist α) (e : α → n) (x : n) : ℂ :=
  ∑ a, if e a = x then (Real.sqrt (p.pmf a) : ℂ) else 0

omit [Fintype n] in
lemma recordAmplitude_image (p : Bounded.Dist α) {e : α → n} (he : Function.Injective e) (a : α) :
    recordAmplitude p e (e a) = Real.sqrt (p.pmf a) := by
  classical
  simp [recordAmplitude, he.eq_iff]

omit [Fintype n] in
lemma recordAmplitude_outside (p : Bounded.Dist α) {e : α → n} {x : n} (hx : x ∉ Set.range e) :
    recordAmplitude p e x = 0 := by
  simp [recordAmplitude, show ∀ a, e a ≠ x from fun a h => hx ⟨a,h⟩]

/-- The Born weights on the embedded basis integrate a test function against the pointer law. -/
lemma sum_recordAmplitude_normSq_mul (p : Bounded.Dist α) {e : α → n} (he : Function.Injective e)
    (g : n → ℝ) : ∑ x, Complex.normSq (recordAmplitude p e x) * g x = ∑ a, p.pmf a * g (e a) := by
  symm
  apply Fintype.sum_of_injective e he
  · intro x hx; simp [recordAmplitude_outside p hx]
  · intro a; simp [recordAmplitude_image p he, Complex.normSq_ofReal, Real.mul_self_sqrt (p.nonneg a)]

lemma recordAmplitude_norm (p : Bounded.Dist α) {e : α → n} (he : Function.Injective e) :
    ∑ x, Complex.normSq (recordAmplitude p e x) = 1 := by
  simpa [p.sum_eq_one] using sum_recordAmplitude_normSq_mul p he (fun _ => 1)

end Amplitudes

variable {J : Type*} [Fintype J] [DecidableEq J] {S I : Finset J} {q : ℕ}

/-- An ambient product space containing the record levels at sites of `S` and a vacuum elsewhere. -/
structure RecordSpace (S : Finset J) (q : ℕ) where
  dim : J → ℕ
  capacity : ∀ j, recordDim S q j ≤ dim j

namespace RecordSpace

def minimal (S : Finset J) (q : ℕ) : RecordSpace S q := ⟨recordDim S q, fun _ => le_rfl⟩

/-- On the recording sites it suffices to fit the alphabet, and on spectators to fit one level. -/
def ofDims (d : J → ℕ) (hs : ∀ j ∈ S, q ≤ d j) (hv : ∀ j ∉ S, 0 < d j) : RecordSpace S q :=
  ⟨d, fun j => by by_cases h : j ∈ S
                  · simpa [h] using hs j h
                  · simpa [h, Nat.succ_le_iff] using hv j h⟩

variable (H : RecordSpace S q)

def cut (I : Finset J) (a : Fin q) : CutIndex I H.dim :=
  fun j => (cutBasisIdx I S a j).castLE (H.capacity j)

def pair (I : Finset J) (a : Fin q) := (H.cut I a, H.cut (complCut I) a)

omit [Fintype J] in
theorem cut_injective (h : (S ∩ I).Nonempty) : Function.Injective (H.cut I) := by
  intro a b hab
  apply cutBasisIdx_injective h
  exact funext fun j => Fin.ext (congrArg (fun f => (f j).val) hab)

theorem pair_injective (hS : S.Nonempty) (I : Finset J) : Function.Injective (H.pair I) := by
  intro a b h
  obtain ⟨j, hj⟩ := hS
  by_cases hi : j ∈ I
  · exact H.cut_injective ⟨j, mem_inter.mpr ⟨hj, hi⟩⟩ (congrArg Prod.fst h)
  · exact H.cut_injective ⟨j, mem_inter.mpr ⟨hj, mem_compl.mpr hi⟩⟩ (congrArg Prod.snd h)

def vacuum (hs : S ⊆ I) : CutIndex (complCut I) H.dim := fun j =>
  ⟨0, by have hj : j.val ∉ S := fun hj => mem_compl.mp j.property (hs hj)
         simpa [hj, Nat.succ_le_iff] using H.capacity j⟩

lemma cut_eq_vacuum (hs : S ⊆ I) (a : Fin q) : H.cut (complCut I) a = H.vacuum hs := by
  funext j
  apply Fin.ext
  exact recordBasisIdx_val_of_notMem a (fun hj => mem_compl.mp j.property (hs hj))

end RecordSpace

variable (H : RecordSpace S q)

noncomputable def broadcastVec (I : Finset J) (p : Bounded.Dist (Fin q)) :=
  recordAmplitude p (H.pair I)

noncomputable def broadcastState (hS : S.Nonempty) (I : Finset J) (p : Bounded.Dist (Fin q)) :
    DensityOp (CutIndex I H.dim × CutIndex (complCut I) H.dim) :=
  DensityOp.pureState (broadcastVec H I p) (recordAmplitude_norm p (H.pair_injective hS I))

theorem purity_broadcastState (hS : S.Nonempty) (I : Finset J) (p : Bounded.Dist (Fin q)) :
    purity (broadcastState H hS I p) = 1 := purity_pureState _ _

noncomputable def pointerMixture (I : Finset J) (p : Bounded.Dist (Fin q)) :
    DensityOp (CutIndex I H.dim) :=
  DensityOp.convexSum p fun a => DensityOp.basisState (H.cut I a)

private theorem broadcastVec_env_image (hE : Function.Injective (H.cut (complCut I)))
    (p : Bounded.Dist (Fin q)) (r : CutIndex I H.dim) (a : Fin q) :
    broadcastVec H I p (r, H.cut (complCut I) a) =
      if H.cut I a = r then (Real.sqrt (p.pmf a) : ℂ) else 0 := by
  simp [broadcastVec, recordAmplitude, RecordSpace.pair, Prod.mk.injEq, hE.eq_iff, and_comm, ite_and]

/-- An environment copy distinguishes the pointer labels and removes exactly the cross terms. -/
theorem partialTraceRight_broadcastState_eq_pointerMixture (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    (p : Bounded.Dist (Fin q)) : (broadcastState H hS I p).partialTraceRight = pointerMixture H I p := by
  have he : Function.Injective (H.cut (complCut I)) := H.cut_injective (by simpa [sdiff_eq] using hEnv)
  ext r t
  change (∑ c, broadcastVec H I p (r,c) * star (broadcastVec H I p (t,c))) = _
  symm
  simp only [pointerMixture, DensityOp.convexSum, Matrix.sum_apply, Matrix.smul_apply,
    DensityOp.basisState_mat_apply, Complex.real_smul]
  apply Fintype.sum_of_injective _ he
  · intro c hc
    have hx : (r,c) ∉ Set.range (H.pair I) := fun ⟨a,ha⟩ => hc ⟨a,congrArg Prod.snd ha⟩
    simp [broadcastVec, recordAmplitude_outside p hx]
  · intro a
    rw [broadcastVec_env_image H he, broadcastVec_env_image H he]
    by_cases hr : r = H.cut I a <;> by_cases ht : t = H.cut I a <;>
      simp_all [eq_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg a)]

theorem broadcastState_partialTraceRight_offDiag_zero (hS : S.Nonempty) (hEnv : (S \ I).Nonempty)
    (p : Bounded.Dist (Fin q)) {r t : CutIndex I H.dim} (h : r ≠ t) :
    ((broadcastState H hS I p).partialTraceRight).mat r t = 0 := by
  rw [partialTraceRight_broadcastState_eq_pointerMixture H hS hEnv]
  simp only [pointerMixture, DensityOp.convexSum, Matrix.sum_apply, Matrix.smul_apply,
    DensityOp.basisState_mat_apply]
  exact sum_eq_zero fun a _ => by
    rw [ite_eq_right (fun ⟨hr,ht⟩ => h (hr.trans ht.symm)), smul_zero]

theorem purity_convexSum_basis {α n : Type*} [Fintype α] [Fintype n] [DecidableEq n]
    (p : Bounded.Dist α) {e : α → n} (he : Function.Injective e) :
    purity (DensityOp.convexSum p (fun a => DensityOp.basisState (e a))) = ∑ a, p.pmf a ^ 2 := by
  classical
  simp only [purity, DensityOp.convexSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, DensityOp.basisState_mul_basisState, he.eq_iff, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  refine sum_congr rfl fun a _ => ?_
  simp [apply_ite, pow_two]

theorem purity_partialTraceRight_broadcastState (hS : S.Nonempty) (hObs : (S ∩ I).Nonempty)
    (hEnv : (S \ I).Nonempty) (p : Bounded.Dist (Fin q)) :
    purity (broadcastState H hS I p).partialTraceRight = ∑ a, p.pmf a ^ 2 := by
  rw [partialTraceRight_broadcastState_eq_pointerMixture H hS hEnv]
  exact purity_convexSum_basis p (H.cut_injective hObs)

omit [Fintype J] in
private theorem observer_injective_of_subset (hS : S.Nonempty) (hs : S ⊆ I) :
    Function.Injective (H.cut I) := H.cut_injective (by rwa [inter_eq_left.mpr hs])

/-- The wavefunction factors through the environment vacuum when the cut retains every copy. -/
theorem broadcastVec_factor_of_subset (hs : S ⊆ I) (p : Bounded.Dist (Fin q))
    (r : CutIndex I H.dim) (c : CutIndex (complCut I) H.dim) :
    broadcastVec H I p (r,c) = if c = H.vacuum hs then recordAmplitude p (H.cut I) r else 0 := by
  by_cases hc : c = H.vacuum hs <;>
    simp [broadcastVec, recordAmplitude, RecordSpace.pair, H.cut_eq_vacuum hs, hc, eq_comm]

/-- With all copies retained the environment is in its vacuum, regardless of its dimension. -/
theorem broadcastState_factor_of_subset (hS : S.Nonempty) (hs : S ⊆ I) (p : Bounded.Dist (Fin q)) :
    broadcastState H hS I p =
      (DensityOp.pureState (recordAmplitude p (H.cut I))
        (recordAmplitude_norm p (observer_injective_of_subset H hS hs))).kronecker
          (DensityOp.basisState (H.vacuum hs)) := by
  ext ⟨r,c⟩ ⟨t,d⟩
  by_cases hc : c = H.vacuum hs <;> by_cases hd : d = H.vacuum hs <;>
    simp [broadcastState, DensityOp.pureState, DensityOp.kronecker, vecMulVec_apply, broadcastVec_factor_of_subset H hs, hc, hd]

theorem purity_partialTraceRight_broadcastState_eq_one_of_subset (hS : S.Nonempty) (hs : S ⊆ I)
    (p : Bounded.Dist (Fin q)) : purity (broadcastState H hS I p).partialTraceRight = 1 := by
  rw [broadcastState_factor_of_subset H hS hs, partialTraceRight_kronecker, purity_pureState]

theorem broadcastState_coherence_persists_of_subset (hS : S.Nonempty) (hs : S ⊆ I)
    (p : Bounded.Dist (Fin q)) (a b : Fin q) :
    (broadcastState H hS I p).partialTraceRight.mat (H.cut I a) (H.cut I b) =
      (Real.sqrt (p.pmf a) : ℂ) * Real.sqrt (p.pmf b) := by
  rw [broadcastState_factor_of_subset H hS hs, partialTraceRight_kronecker]
  simp [DensityOp.pureState, vecMulVec_apply, recordAmplitude_image p (observer_injective_of_subset H hS hs)]

/-- For distinct occupied labels, keeping every record copy is necessary and sufficient
for their coherence to survive the partial trace. -/
theorem broadcastState_coherence_iff_subset (hObs : (S ∩ I).Nonempty) (p : Bounded.Dist (Fin q))
    {a b : Fin q} (hab : a ≠ b) (ha : 0 < p.pmf a) (hb : 0 < p.pmf b) :
    (broadcastState H (hObs.mono inter_subset_left) I p).partialTraceRight.mat (H.cut I a) (H.cut I b) ≠ 0 ↔
      S ⊆ I := by
  by_cases hs : S ⊆ I
  · rw [broadcastState_coherence_persists_of_subset H _ hs]
    simp [hs, (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']
  · have he : (S \ I).Nonempty := Finset.sdiff_nonempty.mpr hs
    rw [broadcastState_partialTraceRight_offDiag_zero H _ he p ((H.cut_injective hObs).ne hab)]
    simp [hs]

/-- Decode the pointer at one site. Extra local levels carry zero broadcast probability. -/
def readPointer [NeZero q] {j : J} (hj : j ∈ I) (r : CutIndex I H.dim) : Fin q :=
  Fin.ofNat q (r ⟨j,hj⟩).val

omit [Fintype J] in
@[simp] theorem readPointer_cut [NeZero q] {j : J} (hj : j ∈ I) (hs : j ∈ S) (a : Fin q) :
    readPointer H hj (H.cut I a) = a := by
  apply Fin.ext
  simp [readPointer, RecordSpace.cut, cutBasisIdx, hs]

def observerPointerPOVM [NeZero q] {j : J} (hj : j ∈ I) : POVM (CutIndex I H.dim) (Fin q) :=
  POVM.ofFunction (readPointer H hj)

def jointPointerPOVM [NeZero q] {j k : J} (hj : j ∈ I) (hk : k ∈ I) :
    POVM (CutIndex I H.dim) (Fin q × Fin q) :=
  POVM.ofFunction fun r => (readPointer H hj r, readPointer H hk r)

omit [Fintype J] in
theorem observerPointerPOVM_isProjective [NeZero q] {j : J} (hj : j ∈ I) :
    (observerPointerPOVM H hj).IsProjective := POVM.ofFunction_isProjective _

omit [Fintype J] in
theorem jointPointerPOVM_isProjective [NeZero q] {j k : J} (hj : j ∈ I) (hk : k ∈ I) :
    (jointPointerPOVM H hj hk).IsProjective := POVM.ofFunction_isProjective _

omit [Fintype J] in
theorem bornProb_pointerMixture_observer [NeZero q] (p : Bounded.Dist (Fin q)) {j : J}
    (hj : j ∈ I) (hs : j ∈ S) (a : Fin q) :
    bornProb (pointerMixture H I p) (observerPointerPOVM H hj) a = p.pmf a := by
  simp [pointerMixture, observerPointerPOVM, bornProb_convexSum, bornProb_basisState_ofFunction,
    readPointer_cut H hj hs, mul_ite]

omit [Fintype J] in
theorem bornProb_pointerMixture_joint [NeZero q] (p : Bounded.Dist (Fin q)) {j k : J}
    (hj : j ∈ I) (hjs : j ∈ S) (hk : k ∈ I) (hks : k ∈ S) (a b : Fin q) :
    bornProb (pointerMixture H I p) (jointPointerPOVM H hj hk) (a,b) = if a = b then p.pmf a else 0 := by
  simp [pointerMixture, jointPointerPOVM, bornProb_convexSum, bornProb_basisState_ofFunction,
    readPointer_cut H hj hjs, readPointer_cut H hk hks, mul_ite, ite_and]

/-- Every classical readout of the observed coordinates has the pushforward pointer law,
including cuts whose reduced state is coherent. -/
theorem bornProb_broadcastState_ofFunction {α : Type*} [Fintype α] [DecidableEq α]
    (hS : S.Nonempty) (p : Bounded.Dist (Fin q)) (f : CutIndex I H.dim → α) (a : α) :
    bornProb (broadcastState H hS I p) ((POVM.ofFunction f).liftLeft _) a =
      ∑ b, p.pmf b * (if f (H.cut I b) = a then 1 else 0) := by
  rw [POVM.liftLeft_ofFunction]
  exact (bornProb_pureState_ofFunction (broadcastVec H I p) (recordAmplitude_norm p (H.pair_injective hS I))
    (f ∘ Prod.fst) a).trans (sum_recordAmplitude_normSq_mul p (H.pair_injective hS I)
      (fun x => if f x.1 = a then 1 else 0))

theorem bornProb_broadcastState_observer [NeZero q] (hS : S.Nonempty)
    (p : Bounded.Dist (Fin q)) {j : J} (hj : j ∈ I) (hs : j ∈ S) (a : Fin q) :
    bornProb (broadcastState H hS I p) ((observerPointerPOVM H hj).liftLeft _) a = p.pmf a := by
  rw [observerPointerPOVM, bornProb_broadcastState_ofFunction H hS p]
  simp [readPointer_cut H hj hs, mul_ite]

theorem bornProb_broadcastState_joint [NeZero q] (hS : S.Nonempty)
    (p : Bounded.Dist (Fin q)) {j k : J}
    (hj : j ∈ I) (hjs : j ∈ S) (hk : k ∈ I) (hks : k ∈ S) (a b : Fin q) :
    bornProb (broadcastState H hS I p) ((jointPointerPOVM H hj hk).liftLeft _) (a,b) =
      if a = b then p.pmf a else 0 := by
  rw [jointPointerPOVM, bornProb_broadcastState_ofFunction H hS p]
  simp [readPointer_cut H hj hjs, readPointer_cut H hk hks, mul_ite, ite_and]

/-- Fair weights on a nonempty record alphabet. -/
noncomputable def uniformPointer (q : ℕ) [NeZero q] : Bounded.Dist (Fin q) where
  pmf _ := 1 / q
  nonneg _ := by positivity
  sum_eq_one := by simp [NeZero.ne q]

theorem broadcastVec_uniform_eq_flatteningMatrix (S I : Finset J) (q : ℕ) [NeZero q]
    (r : RecordCut I S q) (c : RecordCut (complCut I) S q) :
    broadcastVec (.minimal S q) I (uniformPointer q) (r,c) =
      ((1 / Real.sqrt q : ℝ) : ℂ) * flatteningMatrix I (PartyTensor.sharedRecord S q) r c := by
  simp only [broadcastVec, recordAmplitude, uniformPointer, flatteningMatrix,
    sharedRecord_coeff_eq_sum_recordBasisIdx, mergeCutIndex_eq_recordBasisIdx_iff, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change (if (cutBasisIdx I S a, cutBasisIdx (complCut I) S a) = (r,c) then _ else _) = _
  by_cases hr : r = cutBasisIdx I S a <;> by_cases hc : c = cutBasisIdx (complCut I) S a <;>
    simp_all [eq_comm]

/-- The actual amplitude tensor of the uniform binary broadcast, read in cut coordinates. -/
noncomputable def broadcastTensor (S I : Finset J) : PartyTensor ℂ J where
  dim := recordDim S 2
  coeff x := broadcastVec (.minimal S 2) I (uniformPointer 2) ((cutEquiv I (recordDim S 2)).symm x)

/-- The density matrix is the outer product of the normalized tensor coefficients on the cut. -/
theorem broadcastState_uniform_mat (hS : S.Nonempty) (I : Finset J) :
    (broadcastState (.minimal S 2) hS I (uniformPointer 2)).mat =
      let ψ := fun x : RecordCut I S 2 × RecordCut (complCut I) S 2 =>
        (broadcastTensor S I).coeff (cutEquiv I (recordDim S 2) x)
      vecMulVec ψ (star ψ) := by
  simp only [broadcastTensor, Equiv.symm_apply_apply]
  rfl

theorem broadcastTensor_eq_scaled_sharedRecord (S I : Finset J) :
    broadcastTensor S I = PartyTensor.scale ((1 / Real.sqrt 2 : ℝ) : ℂ) (PartyTensor.sharedRecord S 2) := by
  apply congrArg (PartyTensor.mk (K := ℂ) (recordDim S 2))
  funext x
  let rc := (cutEquiv I (recordDim S 2)).symm x
  change broadcastVec (.minimal S 2) I (uniformPointer 2) (rc.1,rc.2) = _
  rw [broadcastVec_uniform_eq_flatteningMatrix, flatteningMatrix,
    show mergeCutIndex I rc.1 rc.2 = x from (cutEquiv I (recordDim S 2)).apply_symm_apply x]
  rfl

theorem price_broadcastTensor (F : SpectralPoint ℂ J) (hS : S.Nonempty) (I : Finset J) :
    price F (broadcastTensor S I) = recordPrice F S := by
  have : Nonempty J := hS.to_type
  rw [broadcastTensor_eq_scaled_sharedRecord, price_scale F (by norm_num)]
  rfl

/-- A spectral point realizes a site geometry when its binary record prices agree with the
Gaussian mean widths on the nonempty subsets. Its normalization fixes the full-set width. -/
def RealizesRecordGeometry {D : ℕ} (F : SpectralPoint ℂ J) (pos : J → EuclideanSpace ℝ (Fin D)) :=
  ∀ T : Finset J, ∀ hT : T.Nonempty, recordPrice F T = meanWidth (T.image pos) (hT.image pos)

theorem RealizesRecordGeometry.meanWidth_univ {D : ℕ} [Nonempty J] {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos) :
    meanWidth (univ.image pos) (univ_nonempty.image pos) = 1 :=
  (h univ univ_nonempty).symm.trans (recordPrice_univ F)

theorem recordPrice_insert_eq_iff_mem_convexHull {D : ℕ} {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos) (hI : I.Nonempty) (j : J) :
    recordPrice F (insert j I) = recordPrice F I ↔ pos j ∈ convexHull ℝ (pos '' (I : Set J)) := by
  rw [h _ (insert_nonempty j I), h I hI]
  simpa [image_insert] using meanWidth_insert_eq_iff_mem_convexHull (I.image pos) (hI.image pos) (pos j)

/-- Duplicating a binary broadcast has zero marginal spectral price exactly on the convex hull.
The tensors priced on both sides are reconstructed from the two physical wavefunctions at
the same, arbitrary, observer–environment cut. -/
theorem euclidean_quantum_darwinism_duplication {D : ℕ} {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos) (hI : I.Nonempty)
    (j : J) (C : Finset J) :
    price F (broadcastTensor (insert j I) C) = price F (broadcastTensor I C) ↔
      pos j ∈ convexHull ℝ (pos '' (I : Set J)) := by
  simpa only [price_broadcastTensor F (insert_nonempty j I), price_broadcastTensor F hI] using
    recordPrice_insert_eq_iff_mem_convexHull h hI j

/-- An observer outside the old convex hull strictly increases the price of the physical tensor. -/
theorem price_broadcastTensor_lt_insert_iff {D : ℕ} {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos) (hI : I.Nonempty)
    (j : J) (C : Finset J) :
    price F (broadcastTensor I C) < price F (broadcastTensor (insert j I) C) ↔
      pos j ∉ convexHull ℝ (pos '' (I : Set J)) := by
  rw [← euclidean_quantum_darwinism_duplication h hI j C,
    price_broadcastTensor F (insert_nonempty j I), price_broadcastTensor F hI]
  exact (recordPrice_mono F hI (subset_insert j I)).lt_iff_ne.trans ne_comm

theorem euclidean_quantum_darwinism_range {D : ℕ} {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos)
    {ι : Type*} [Fintype ι] [Nonempty ι] (sites : ι → J) (j : J) (C : Finset J) :
    price F (broadcastTensor (insert j (univ.image sites)) C) = price F (broadcastTensor (univ.image sites) C) ↔
      pos j ∈ convexHull ℝ (Set.range (pos ∘ sites)) := by
  simpa [Set.range_comp] using euclidean_quantum_darwinism_duplication h (univ_nonempty.image sites) j C

/-- A midpoint costs no extra broadcast price in a realizing geometry. For distinct
endpoints, realizing their interior midpoint requires a spectral point beyond a single
cut rank, whose binary wire prices take only the values zero and one. -/
theorem price_broadcastTensor_insert_of_midpoint {D : ℕ} {F : SpectralPoint ℂ J}
    {pos : J → EuclideanSpace ℝ (Fin D)} (h : RealizesRecordGeometry F pos)
    (a b j : J) (hm : pos j = midpoint ℝ (pos a) (pos b)) (C : Finset J) :
    price F (broadcastTensor (insert j {a,b}) C) = price F (broadcastTensor {a,b} C) := by
  apply (euclidean_quantum_darwinism_duplication h (by simp) j C).2
  rw [hm]
  apply (convex_convexHull ℝ _).midpoint_mem <;> apply subset_convexHull <;> simp

/-- The recorded substrate can remain coherent while a full qubit is traced out. -/
theorem coherence_with_qubit_environment :
    let S : Finset Bool := {false}
    let H : RecordSpace S 2 := .ofDims (fun _ => 2) (by simp) (by simp)
    let ρ := broadcastState H (singleton_nonempty false) S (uniformPointer 2)
    Fintype.card (CutIndex (complCut S) H.dim) = 2 ∧
      ρ.partialTraceRight.mat (H.cut S 0) (H.cut S 1) = 1/2 := by
  intro S H ρ
  constructor
  · change Fintype.card (∀ _ : (complCut S), Fin 2) = 2
    simp [Fintype.card_pi, S]
  · change (broadcastState H _ S (uniformPointer 2)).partialTraceRight.mat (H.cut S 0) (H.cut S 1) = _
    rw [broadcastState_coherence_persists_of_subset H _ (Subset.refl S)]
    change (↑(Real.sqrt (1/2)) : ℂ) * ↑(Real.sqrt (1/2)) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num

/-- The observer statistics after any unitary on the discarded environment. -/
theorem bornProb_broadcastState_joint_conjUnitary_env [NeZero q]
    (hS : S.Nonempty) (p : Bounded.Dist (Fin q))
    {j k : J} (hj : j ∈ I) (hjs : j ∈ S) (hk : k ∈ I) (hks : k ∈ S)
    {U : Matrix (CutIndex (complCut I) H.dim) (CutIndex (complCut I) H.dim) ℂ} (hu : U * Uᴴ = 1)
    (a b : Fin q) :
    bornProb ((broadcastState H hS I p).conjUnitary (1 ⊗ₖ U) (kronecker_one_left_unitary hu))
        ((jointPointerPOVM H hj hk).liftLeft _) (a,b) = if a = b then p.pmf a else 0 := by
  rw [bornProb_conjUnitary_env _ hu, bornProb_broadcastState_joint H hS p hj hjs hk hks]

theorem bornProb_broadcastState_disagreement_zero [NeZero q] (hS : S.Nonempty)
    (p : Bounded.Dist (Fin q)) {j k : J}
    (hj : j ∈ I) (hjs : j ∈ S) (hk : k ∈ I) (hks : k ∈ S) {a b : Fin q} (hab : a ≠ b) :
    bornProb (broadcastState H hS I p) ((jointPointerPOVM H hj hk).liftLeft _) (a,b) = 0 := by
  rw [bornProb_broadcastState_joint H hS p hj hjs hk hks, ite_eq_right hab]

/-- The classical mutual information of two pointer readouts is the entire pointer entropy,
including distributions with zero weights. -/
theorem mutualInfo_broadcastState_joint [NeZero q] (hS : S.Nonempty)
    (p : Bounded.Dist (Fin q)) {j k : J}
    (hj : j ∈ I) (hjs : j ∈ S) (hk : k ∈ I) (hks : k ∈ S) :
    Bounded.mutualInfo2 (bornDist (broadcastState H hS I p) ((jointPointerPOVM H hj hk).liftLeft _)) =
      Bounded.shannonEntropy p := by
  let D := bornDist (broadcastState H hS I p) ((jointPointerPOVM H hj hk).liftLeft _)
  have hd a b : D.pmf (a,b) = if a = b then p.pmf a else 0 :=
    bornProb_broadcastState_joint H hS p hj hjs hk hks a b
  have hl a : Bounded.fstMarginal D a = p.pmf a := by simp [Bounded.fstMarginal, hd]
  have hr b : Bounded.sndMarginal D b = p.pmf b := by simp [Bounded.sndMarginal, hd]
  change Bounded.mutualInfo2 D = _
  simp only [Bounded.mutualInfo2, Bounded.klDiv2, Bounded.shannonEntropy, Fintype.sum_prod_type,
    Bounded.Dist.prodMarginal_pmf, hl, hr, hd]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · by_cases hz : p.pmf a = 0
    · simp [hz]
    · simp [hz, Real.logb_inv]
  · intro b _ hb; simp [hb.symm]
  · simp

/-- A cut spectral point realizes the geometry with one site at each end of a unit segment
and arbitrary multiplicity at either end. -/
theorem flatteningSpectralPoint_realizes_segment {D : ℕ} (v : EuclideanSpace ℝ (Fin D))
    (hv : ‖v‖ = 1) (C : Finset J) (hc : C.Nonempty) (hcc : Cᶜ.Nonempty) :
    RealizesRecordGeometry (flatteningSpectralPoint C hc hcc) (fun j => if j ∈ C then 0 else v) := by
  intro T hT
  let pos (j : J) : EuclideanSpace ℝ (Fin D) := if j ∈ C then 0 else v
  have hsingle {w : EuclideanSpace ℝ (Fin D)} (hw : ∀ j ∈ T, pos j = w) :
      T.image pos = {w} := by
    ext x
    constructor
    · rintro hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; simpa using hw j hj
    · intro hx; obtain ⟨j,hj⟩ := hT; exact mem_image.mpr ⟨j,hj,(hw j hj).trans (mem_singleton.mp hx).symm⟩
  change Real.logb 2 (flatteningRank C (PartyTensor.sharedRecord (K := ℂ) T 2)) =
    meanWidth (T.image pos) _
  by_cases hin : (T ∩ C).Nonempty
  · by_cases hout : (T \ C).Nonempty
    · obtain ⟨a,ha⟩ := hin
      obtain ⟨b,hb⟩ := hout
      have hi : T.image pos = {0,v} := by
        ext x
        constructor
        · intro hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx
          by_cases hj : j ∈ C <;> simp [pos,hj]
        · intro hx
          rcases mem_insert.mp hx with rfl | hv'
          · exact mem_image.mpr ⟨a,(mem_inter.mp ha).1, by simp [pos,(mem_inter.mp ha).2]⟩
          · exact mem_image.mpr ⟨b,(mem_sdiff.mp hb).1, by simp [pos,(mem_sdiff.mp hb).2,mem_singleton.mp hv']⟩
      simp only [flatteningRank_sharedRecord_of_split ⟨a,ha⟩ ⟨b,hb⟩, Nat.cast_ofNat]
      simp [hi, meanWidth_pair, hv]
    · have hs : T ⊆ C := fun j hj => by_contra fun hn => hout ⟨j,mem_sdiff.mpr ⟨hj,hn⟩⟩
      simp [flatteningRank_sharedRecord_of_unsep hT (Or.inl hs) (by decide : 1 ≤ 2),
        hsingle (w := 0) (fun j hj => by simp [pos, hs hj])]
  · have hd : Disjoint C T := disjoint_left.mpr fun j hj ht => hin ⟨j, mem_inter.mpr ⟨ht,hj⟩⟩
    simp [flatteningRank_sharedRecord_of_unsep hT (Or.inr hd) (by decide : 1 ≤ 2),
      hsingle (w := v) (fun j hj => by simp [pos, show j ∉ C from fun hc' => disjoint_left.mp hd hc' hj])]

end SOA.Quantum

#print axioms SOA.Quantum.broadcastState_factor_of_subset
#print axioms SOA.Quantum.coherence_with_qubit_environment
#print axioms SOA.Quantum.mutualInfo_broadcastState_joint
#print axioms SOA.Quantum.euclidean_quantum_darwinism_duplication
#print axioms SOA.Quantum.flatteningSpectralPoint_realizes_segment
#print axioms SOA.Quantum.PartyTensor.wire_twoQubit_scaled_eq_phiPlusVec
#print axioms SOA.Quantum.PartyTensor.wire_twoQubit_expectation_eq_phiPlus
