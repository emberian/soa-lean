import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NoncommRing

/-!
# Field-Agnostic Matrix Rank Factorization and Structural Rank Identities

Full-rank rectangular skeleton factorization (`exists_rank_factorization`) over an arbitrary field
`K`, together with the three structural matrix-rank identities it immediately implies:

* `Matrix.exists_rank_factorization`: every rectangular matrix `A : Matrix m n K` of rank `r`
  factors as `A = V * C` through `Fin r` with left inverse `L * V = 1` and right inverse
  `C * R = 1`.
* `Matrix.rank_kronecker`: `(A ⊗ₖ B).rank = A.rank * B.rank`.
* `Matrix.rank_fromBlocks_zero`: `(fromBlocks A 0 0 B).rank = A.rank + B.rank`.
* `Matrix.rank_add_of_add_eq_one_mul_zero`: complementary orthogonal matrices `Q + P = 1`,
  `P * Q = 0`, `Q * P = 0` satisfy `P.rank + Q.rank = Fintype.card N`.
-/

namespace Matrix

open scoped Kronecker

variable {K : Type*} [Field K]

/-- **Full-rank skeleton factorization** over any field `K`: every rectangular matrix
`A : Matrix m n K` factors through `Fin r` (`r = A.rank`) as `A = V * C` where `V` is
left-invertible (`L * V = 1`) and `C` is right-invertible (`C * R = 1`). -/
theorem exists_rank_factorization {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    ∃ (r : ℕ) (_ : r = A.rank)
      (V : Matrix m (Fin r) K) (C : Matrix (Fin r) n K)
      (L : Matrix (Fin r) m K) (R : Matrix n (Fin r) K),
      A = V * C ∧ L * V = 1 ∧ C * R = 1 := by
  let W := LinearMap.range A.mulVecLin
  have hfin : Module.finrank K W = A.rank := rfl
  let b : Module.Basis (Fin A.rank) K W := (Module.finBasis K W).reindex (finCongr hfin)
  have hcol : ∀ j : n, A.col j ∈ W := fun j => ⟨Pi.single j 1, by simp⟩
  let V : Matrix m (Fin A.rank) K := fun i p => (b p).1 i
  let C : Matrix (Fin A.rank) n K := fun p j => b.repr ⟨A.col j, hcol j⟩ p
  have hVC : A = V * C := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := congrArg (fun w : W => w.1 i) (b.sum_repr ⟨A.col j, hcol j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hsum
    simpa [V, C, mul_comm] using hsum.symm
  have hC_rank : C.rank = Fintype.card (Fin A.rank) := by
    apply le_antisymm (Matrix.rank_le_card_height C)
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (V * C).rank := by rw [← hVC]
      _ ≤ C.rank := Matrix.rank_mul_le_right V C
  have hC_surj : Function.Surjective C.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hC_rank
  let R : Matrix n (Fin A.rank) K := fun j q => Classical.choose (hC_surj (Pi.single q 1)) j
  have hCR : C * R = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    have hq := congrFun (Classical.choose_spec (hC_surj (Pi.single q 1))) p
    simpa [Matrix.mulVec, dotProduct, R, Matrix.one_apply, Pi.single_apply, eq_comm] using hq
  have hVT_rank : Vᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    apply le_antisymm (Matrix.rank_le_card_width V)
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (V * C).rank := by rw [← hVC]
      _ ≤ V.rank := Matrix.rank_mul_le_left V C
  have hVT_surj : Function.Surjective Vᵀ.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hVT_rank
  let L : Matrix (Fin A.rank) m K := fun q i => Classical.choose (hVT_surj (Pi.single q 1)) i
  have hLV : L * V = 1 := by
    ext q p
    rw [Matrix.mul_apply]
    have hq := congrFun (Classical.choose_spec (hVT_surj (Pi.single q 1))) p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] at hq
    calc ∑ i : m, L q i * V i p
        = ∑ i : m, V i p * Classical.choose (hVT_surj (Pi.single q 1)) i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = if p = q then 1 else 0 := hq
      _ = (1 : Matrix (Fin A.rank) (Fin A.rank) K) q p := by
          simp [Matrix.one_apply, eq_comm]
  exact ⟨A.rank, rfl, V, C, L, R, hVC, hLV, hCR⟩

/-- Matrix rank is multiplicative under Kronecker tensor product over any field. -/
theorem rank_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨rA, hrA, VA, CA, LA, RA, hA, hLA, hCA⟩ := exists_rank_factorization A
  obtain ⟨rB, hrB, VB, CB, LB, RB, hB, hLB, hCB⟩ := exists_rank_factorization B
  rw [← hrA, ← hrB]
  apply le_antisymm
  · have hfac : A ⊗ₖ B = (VA ⊗ₖ VB) * (CA ⊗ₖ CB) := by
      rw [hA, hB, Matrix.mul_kronecker_mul]
    calc (A ⊗ₖ B).rank = ((VA ⊗ₖ VB) * (CA ⊗ₖ CB)).rank := by rw [hfac]
      _ ≤ (VA ⊗ₖ VB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin rA × Fin rB) := Matrix.rank_le_card_width _
      _ = rA * rB := by simp
  · have hid : (LA ⊗ₖ LB) * (A ⊗ₖ B) * (RA ⊗ₖ RB) =
        (1 : Matrix (Fin rA × Fin rB) (Fin rA × Fin rB) K) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hB]
      have h1 : LA * (VA * CA) * RA = 1 := by
        calc LA * (VA * CA) * RA = (LA * VA) * (CA * RA) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLA, hCA, mul_one]
      have h2 : LB * (VB * CB) * RB = 1 := by
        calc LB * (VB * CB) * RB = (LB * VB) * (CB * RB) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLB, hCB, mul_one]
      rw [h1, h2, Matrix.one_kronecker_one]
    calc rA * rB
        = Fintype.card (Fin rA × Fin rB) := by simp
      _ = (1 : Matrix (Fin rA × Fin rB) (Fin rA × Fin rB) K).rank :=
          Matrix.rank_one.symm
      _ = ((LA ⊗ₖ LB) * (A ⊗ₖ B) * (RA ⊗ₖ RB)).rank := by rw [hid]
      _ ≤ ((LA ⊗ₖ LB) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- Matrix rank is additive on block-diagonal matrices `fromBlocks A 0 0 B` over any field. -/
theorem rank_fromBlocks_zero {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  obtain ⟨rA, hrA, VA, CA, LA, RA, hA, hLA, hCA⟩ := exists_rank_factorization A
  obtain ⟨rB, hrB, VB, CB, LB, RB, hB, hLB, hCB⟩ := exists_rank_factorization B
  rw [← hrA, ← hrB]
  apply le_antisymm
  · have hfac : Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks VA 0 0 VB * Matrix.fromBlocks CA 0 0 CB := by
      rw [hA, hB, Matrix.fromBlocks_multiply]
      simp
    calc (Matrix.fromBlocks A 0 0 B).rank
        = (Matrix.fromBlocks VA 0 0 VB * Matrix.fromBlocks CA 0 0 CB).rank := by rw [hfac]
      _ ≤ (Matrix.fromBlocks VA 0 0 VB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin rA ⊕ Fin rB) := Matrix.rank_le_card_width _
      _ = rA + rB := by simp
  · have hid : Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks RA 0 0 RB =
        (1 : Matrix (Fin rA ⊕ Fin rB) (Fin rA ⊕ Fin rB) K) := by
      rw [hA, hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h1 : LA * (VA * CA) * RA = 1 := by
        calc LA * (VA * CA) * RA = (LA * VA) * (CA * RA) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLA, hCA, mul_one]
      have h2 : LB * (VB * CB) * RB = 1 := by
        calc LB * (VB * CB) * RB = (LB * VB) * (CB * RB) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLB, hCB, mul_one]
      simp [h1, h2, Matrix.fromBlocks_one]
    calc rA + rB
        = Fintype.card (Fin rA ⊕ Fin rB) := by simp
      _ = (1 : Matrix (Fin rA ⊕ Fin rB) (Fin rA ⊕ Fin rB) K).rank :=
          Matrix.rank_one.symm
      _ = (Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B *
            Matrix.fromBlocks RA 0 0 RB).rank := by rw [hid]
      _ ≤ (Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.fromBlocks A 0 0 B).rank := Matrix.rank_mul_le_right _ _

/-- Rank additivity for complementary orthogonal matrices over any field `K`:
`Q + P = 1`, `P * Q = 0`, `Q * P = 0` implies `P.rank + Q.rank = Fintype.card N`. -/
theorem rank_add_of_add_eq_one_mul_zero {N : Type*} [Fintype N] [DecidableEq N]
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

end Matrix

#print axioms Matrix.exists_rank_factorization
#print axioms Matrix.rank_kronecker
#print axioms Matrix.rank_fromBlocks_zero
#print axioms Matrix.rank_add_of_add_eq_one_mul_zero
