import SOA.LinearAlgebra.RankFactorization
import SOA.Quantum.Instrument
import SOA.Quantum.QubitGates
import SOA.Quantum.SpectralGeometry
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Fermionic Exterior-Algebra CAR Operators and Fock-Space Occupation Projectors

Canonical anticommutation relations (CAR) over `ℤ`, coordinate-free Euclidean exterior-algebra
occupation/vacancy projectors, concrete $2^d \times 2^d$ subset-basis Fock representations,
bipartite entanglement-cut ranks, and continuous directional projective `POVM`s obeying Malus's
law, following §3.2 of:

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026).

## Main Definitions and Theorems

1. **Integer Exterior-Algebra CAR Operators**:
   * `extWedge`, `extContract`: integer creation/annihilation matrices on `Finset (Fin Q)` obeying
     `extContract_eq_transpose_extWedge`, `extWedge_sq_zero`, `extContract_sq_zero`,
     `extContract_mul_extWedge_add` ($D_j L_i + L_i D_j = \delta_{ij} I$ over `ℤ`), and
     `extContract_mul_extWedge_add_ring` (over every ring, including characteristic `2`).
2. **Coordinate-Free `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` Projectors**:
   * `extAlgWedge`, `extAlgContract`, `extAlgOccProj`, `extAlgVacProj`,
     `extAlgContract_mul_extAlgWedge_add`.
   * Unconditional orthogonality (`extAlgOccProj_mul_extAlgVacProj`,
     `extAlgVacProj_mul_extAlgOccProj`) and unit-vector projector identities
     (`extAlgVacProj_add_extAlgOccProj`, `extAlgOccProj_mul_self`, `extAlgVacProj_mul_self`).
3. **Concrete $2^d \times 2^d$ Fock Realization, Intertwining, Trace, and Rank**:
   * `dirWedge`, `dualContract`, `dirContract`, `fockOccProj`, `fockVacProj`, `fockAlgHom`,
     `fockVecMap`, `fockVecMap_extAlgWedge`, `fockVecMap_extAlgContract`, `fockVecMap_surjective`.
   * Unconditional `@[simp]` lemmas (`fockOccProj_transpose`, `fockVacProj_transpose`,
     `fockOccProj_mul_fockVacProj`, `fockVacProj_mul_fockOccProj`) and unit-vector single-conclusion
     theorems (`fockVacProj_add_fockOccProj`, `fockOccProj_mul_self`, `fockVacProj_mul_self`,
     `trace_fockOccProj`, `trace_fockVacProj`, `rank_fockOccProj`, `rank_fockVacProj`,
     `rank_dirWedge`, `rank_dirContract`).
4. **Entanglement-Cut Rank, Projective Fock `POVM`s, and Malus's Law**:
   * `matrixPartyTensor`, `fockOccTensor`, `flatteningRank_fockOccTensor`, `price_fockOccTensor`.
   * `fockDirectionPOVM` (via `povmOfRealProjector`), `fockDirectionPOVM_isProjective`,
     `fockModeState`, `bornProb_fockModeState_true`, `bornProb_fockModeState_false`, and
     `continuous_fockOccExpectation`.
-/

namespace SOA.Quantum

open Matrix Finset
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ## Section 1: Exterior-Algebra Fermionic CAR Operators over `ℤ` -/

section ExteriorCAR

/-- Number of elements of `s : Finset (Fin Q)` strictly preceding `i` (the Koszul inversion count). -/
def koszulCount {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) : ℕ :=
  (s.filter (· < i)).card

/-- Integer Koszul sign `(-1) ^ (s.filter (· < i)).card`. -/
def koszulSign {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) : ℤ :=
  (-1 : ℤ) ^ koszulCount i s

/-- Left exterior multiplication operator $L_i$ on the ordered-subset basis `Finset (Fin Q)` of
$\bigwedge \mathbb{Z}^Q$. -/
def extWedge {Q : ℕ} (i : Fin Q) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) ℤ :=
  fun t s => if i ∉ s ∧ t = insert i s then koszulSign i s else 0

/-- Dual interior contraction operator $D_j$ on the ordered-subset basis `Finset (Fin Q)` of
$\bigwedge \mathbb{Z}^Q$. -/
def extContract {Q : ℕ} (j : Fin Q) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) ℤ :=
  fun t s => if j ∈ s ∧ t = s.erase j then koszulSign j t else 0

@[simp]
lemma koszulSign_mul_self {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) :
    koszulSign i s * koszulSign i s = 1 := by
  simp only [koszulSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma koszulCount_insert_of_lt {Q : ℕ} {i j : Fin Q} (hij : i < j)
    {r : Finset (Fin Q)} (hir : i ∉ r) :
    koszulCount j (insert i r) = koszulCount j r + 1 := by
  have hmem : i ∉ r.filter (· < j) := by simp [hir]
  simp [koszulCount, Finset.filter_insert, hij, Finset.card_insert_of_notMem hmem]

lemma koszulCount_insert_of_not_lt {Q : ℕ} {i j : Fin Q} (hij : ¬ i < j)
    (r : Finset (Fin Q)) :
    koszulCount j (insert i r) = koszulCount j r := by
  simp [koszulCount, Finset.filter_insert, hij]

/-- Interior contraction is the matrix transpose of left exterior multiplication in the subset basis. -/
theorem extContract_eq_transpose_extWedge {Q : ℕ} (j : Fin Q) :
    extContract j = (extWedge j)ᵀ := by
  ext t s
  simp only [extContract, extWedge, Matrix.transpose_apply]
  have hiff : (j ∈ s ∧ t = s.erase j) ↔ (j ∉ t ∧ s = insert j t) := by
    constructor
    · rintro ⟨hj, rfl⟩
      exact ⟨Finset.notMem_erase j s, (Finset.insert_erase hj).symm⟩
    · rintro ⟨hjt, rfl⟩
      exact ⟨Finset.mem_insert_self j t, (Finset.erase_insert hjt).symm⟩
  simp only [hiff]

/-- Nilpotency $L_i^2 = 0$ of exterior multiplication over `ℤ`. -/
theorem extWedge_sq_zero {Q : ℕ} (i : Fin Q) :
    extWedge i * extWedge i = 0 := by
  ext t s
  simp only [Matrix.mul_apply, extWedge, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h1 : i ∉ s ∧ u = insert i s
  · obtain ⟨_, rfl⟩ := h1
    simp
  · simp [h1]

/-- Nilpotency $D_j^2 = 0$ of interior contraction over `ℤ`. -/
theorem extContract_sq_zero {Q : ℕ} (j : Fin Q) :
    extContract j * extContract j = 0 := by
  rw [extContract_eq_transpose_extWedge, ← Matrix.transpose_mul, extWedge_sq_zero,
    Matrix.transpose_zero]

/-- **OpenAI §3.2 Eq. (3.2) — Canonical Anticommutation Relation over `ℤ`**:
$D_j L_i + L_i D_j = \delta_{ij} I$ holds over the integers on the subset basis `Finset (Fin Q)`,
and therefore holds over every commutative ring and field (including characteristic $2$). -/
theorem extContract_mul_extWedge_add {Q : ℕ} (i j : Fin Q) :
    extContract j * extWedge i + extWedge i * extContract j =
      if i = j then 1 else 0 := by
  ext t s
  have hDL : (extContract j * extWedge i) t s =
      if i ∉ s ∧ j ∈ insert i s ∧ t = (insert i s).erase j then
        koszulSign j t * koszulSign i s
      else 0 := by
    simp only [Matrix.mul_apply, extContract, extWedge]
    rw [Finset.sum_eq_single (insert i s)]
    · by_cases his : i ∉ s
      · by_cases hjt : j ∈ insert i s ∧ t = (insert i s).erase j
        · simp [his, hjt]
        · split_ifs <;> first | tauto | simp
      · simp [his]
    · intro u _ hu
      have h0 : (if i ∉ s ∧ u = insert i s then koszulSign i s else 0) = 0 := by
        split_ifs with h <;> [exact absurd h.2 hu; rfl]
      rw [h0, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hLD : (extWedge i * extContract j) t s =
      if j ∈ s ∧ i ∉ s.erase j ∧ t = insert i (s.erase j) then
        koszulSign i (s.erase j) * koszulSign j (s.erase j)
      else 0 := by
    simp only [Matrix.mul_apply, extContract, extWedge]
    rw [Finset.sum_eq_single (s.erase j)]
    · by_cases hjs : j ∈ s
      · by_cases hit : i ∉ s.erase j ∧ t = insert i (s.erase j)
        · simp [hjs, hit]
        · split_ifs <;> first | tauto | simp
      · simp [hjs]
    · intro u _ hu
      have h0 : (if j ∈ s ∧ u = s.erase j then koszulSign j u else 0) = 0 := by
        split_ifs with h <;> [exact absurd h.2 hu; rfl]
      rw [h0, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp only [Matrix.add_apply, hDL, hLD]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases his : i ∈ s
    · have h1 : ¬ (i ∉ s ∧ i ∈ insert i s ∧ t = (insert i s).erase i) := fun h => h.1 his
      have h2 : (i ∈ s ∧ i ∉ s.erase i ∧ t = insert i (s.erase i)) ↔ t = s := by
        simp [his, Finset.insert_erase his]
      simp only [h1, h2, ↓reduceIte, zero_add]
      split_ifs with hts
      · exact koszulSign_mul_self i (s.erase i)
      · rfl
    · have h1 : (i ∉ s ∧ i ∈ insert i s ∧ t = (insert i s).erase i) ↔ t = s := by
        simp [his, Finset.erase_insert his]
      have h2 : ¬ (i ∈ s ∧ i ∉ s.erase i ∧ t = insert i (s.erase i)) := fun h => his h.1
      simp only [h1, h2, ↓reduceIte, add_zero]
      split_ifs with hts
      · subst hts; exact koszulSign_mul_self i t
      · rfl
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    have herase : (insert i s).erase j = insert i (s.erase j) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxs⟩
      · rintro (rfl | ⟨hxj, hxs⟩)
        · exact ⟨hij, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxs⟩
    have hcond1 : (i ∉ s ∧ j ∈ insert i s ∧ t = (insert i s).erase j) ↔
        (i ∉ s ∧ j ∈ s ∧ t = insert i (s.erase j)) := by
      simp [Finset.mem_insert, Ne.symm hij, herase]
    have hcond2 : (j ∈ s ∧ i ∉ s.erase j ∧ t = insert i (s.erase j)) ↔
        (i ∉ s ∧ j ∈ s ∧ t = insert i (s.erase j)) := by
      simp [Finset.mem_erase, hij, and_left_comm]
    simp only [hcond1, hcond2]
    split_ifs with hc
    · obtain ⟨his, hjs, rfl⟩ := hc
      let r := s.erase j
      have hir : i ∉ r := by simp [r, Finset.mem_erase, his]
      have hs_eq : s = insert j r := (Finset.insert_erase hjs).symm
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hk1 : koszulCount j (insert i r) = koszulCount j r + 1 :=
          koszulCount_insert_of_lt hlt hir
        have hk2 : koszulCount i s = koszulCount i r := by
          rw [hs_eq]
          exact koszulCount_insert_of_not_lt (not_lt.mpr hlt.le) r
        change koszulSign j (insert i r) * koszulSign i s +
            koszulSign i r * koszulSign j r = 0
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
      · have hk1 : koszulCount j (insert i r) = koszulCount j r :=
          koszulCount_insert_of_not_lt (not_lt.mpr hgt.le) r
        have hk2 : koszulCount i s = koszulCount i r + 1 := by
          rw [hs_eq]
          have hjr : j ∉ r := Finset.notMem_erase j s
          exact koszulCount_insert_of_lt hgt hjr
        change koszulSign j (insert i r) * koszulSign i s +
            koszulSign i r * koszulSign j r = 0
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
    · rfl

/-- Scalar-extended CAR identity $D_j L_i + L_i D_j = \delta_{ij} I$ over any ring `R` (in
particular over `ZMod 2` / fields of characteristic $2$). -/
theorem extContract_mul_extWedge_add_ring (R : Type*) [Ring R] {Q : ℕ} (i j : Fin Q) :
    (extContract j).map (Int.castRingHom R) * (extWedge i).map (Int.castRingHom R) +
      (extWedge i).map (Int.castRingHom R) * (extContract j).map (Int.castRingHom R) =
      if i = j then 1 else 0 := by
  ext t s
  have h := congrFun (congrFun (extContract_mul_extWedge_add i j) t) s
  have hcast := congrArg (Int.castRingHom R) h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum,
    map_mul] at hcast ⊢
  rw [hcast]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Anticommutativity $L_i L_j + L_j L_i = 0$ of `extWedge` over `ℤ`. -/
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

end ExteriorCAR

/-! ## Section 2: Coordinate-Free `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin d))` Projectors -/

section CoordinateFreeExterior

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

@[simp]
theorem extAlgOccProj_mul_extAlgVacProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    extAlgOccProj u * extAlgVacProj u = 0 := by
  calc extAlgOccProj u * extAlgVacProj u
      = extAlgWedge u * (extAlgContract u * extAlgContract u) * extAlgWedge u := by
          simp [extAlgOccProj, extAlgVacProj, mul_assoc]
    _ = 0 := by rw [extAlgContract_sq_zero, mul_zero, zero_mul]

@[simp]
theorem extAlgVacProj_mul_extAlgOccProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    extAlgVacProj u * extAlgOccProj u = 0 := by
  calc extAlgVacProj u * extAlgOccProj u
      = extAlgContract u * (extAlgWedge u * extAlgWedge u) * extAlgContract u := by
          simp [extAlgOccProj, extAlgVacProj, mul_assoc]
    _ = 0 := by rw [extAlgWedge_sq_zero, mul_zero, zero_mul]

theorem extAlgVacProj_add_extAlgOccProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    extAlgVacProj u + extAlgOccProj u = 1 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  unfold extAlgVacProj extAlgOccProj
  rw [extAlgContract_mul_extAlgWedge_add, huu, one_smul]

theorem extAlgOccProj_mul_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    extAlgOccProj u * extAlgOccProj u = extAlgOccProj u := by
  calc extAlgOccProj u * extAlgOccProj u
      = extAlgOccProj u * (extAlgVacProj u + extAlgOccProj u) -
          extAlgOccProj u * extAlgVacProj u := by noncomm_ring
    _ = extAlgOccProj u := by
          rw [extAlgVacProj_add_extAlgOccProj hu, extAlgOccProj_mul_extAlgVacProj, mul_one,
            sub_zero]

theorem extAlgVacProj_mul_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    extAlgVacProj u * extAlgVacProj u = extAlgVacProj u := by
  calc extAlgVacProj u * extAlgVacProj u
      = (extAlgVacProj u + extAlgOccProj u) * extAlgVacProj u -
          extAlgOccProj u * extAlgVacProj u := by noncomm_ring
    _ = extAlgVacProj u := by
          rw [extAlgVacProj_add_extAlgOccProj hu, extAlgOccProj_mul_extAlgVacProj, one_mul,
            sub_zero]

end CoordinateFreeExterior

/-! ## Section 3: Concrete $2^d \times 2^d$ Subset-Basis Fock Realization, Trace, and Rank -/

section ConcreteFockSpace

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
      ⟪u, v⟫ • (1 : Matrix (Finset (Fin d)) (Finset (Fin d)) ℝ) :=
  dualContract_mul_dirWedge_add (innerSL ℝ u).toLinearMap v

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

/-- `fockVecMap` intertwines `extAlgOccProj u` with `fockOccProj u`. -/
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

/-- Existence of a Euclidean unit vector `‖u‖ = 1` forces positive ambient dimension `1 ≤ d`. -/
lemma one_le_dim_of_norm_eq_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, norm_zero] at hu
    norm_num at hu
  · exact hd

/-! #### Unconditional Fock Projector Identities (`@[simp]`) -/

@[simp]
theorem fockOccProj_transpose {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (fockOccProj u)ᵀ = fockOccProj u := by
  simp [fockOccProj, dirContract_eq_transpose_dirWedge, Matrix.transpose_mul]

@[simp]
theorem fockVacProj_transpose {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (fockVacProj u)ᵀ = fockVacProj u := by
  simp [fockVacProj, dirContract_eq_transpose_dirWedge, Matrix.transpose_mul]

@[simp]
theorem fockOccProj_mul_fockVacProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    fockOccProj u * fockVacProj u = 0 := by
  calc fockOccProj u * fockVacProj u
      = dirWedge u * (dirContract u * dirContract u) * dirWedge u := by
          simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
    _ = 0 := by rw [dirContract_sq_zero, Matrix.mul_zero, Matrix.zero_mul]

@[simp]
theorem fockVacProj_mul_fockOccProj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    fockVacProj u * fockOccProj u = 0 := by
  calc fockVacProj u * fockOccProj u
      = dirContract u * (dirWedge u * dirWedge u) * dirContract u := by
          simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
    _ = 0 := by rw [dirWedge_sq_zero, Matrix.mul_zero, Matrix.zero_mul]

/-! #### Unit-Vector Fock Projector, Trace, and Rank Theorems -/

theorem fockVacProj_add_fockOccProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    fockVacProj u + fockOccProj u = 1 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  unfold fockVacProj fockOccProj
  rw [dirContract_mul_dirWedge_add, huu, one_smul]

theorem fockOccProj_mul_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    fockOccProj u * fockOccProj u = fockOccProj u := by
  calc fockOccProj u * fockOccProj u
      = fockOccProj u * (fockVacProj u + fockOccProj u) -
          fockOccProj u * fockVacProj u := by noncomm_ring
    _ = fockOccProj u := by
          rw [fockVacProj_add_fockOccProj hu, fockOccProj_mul_fockVacProj, Matrix.mul_one,
            sub_zero]

theorem fockVacProj_mul_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    fockVacProj u * fockVacProj u = fockVacProj u := by
  calc fockVacProj u * fockVacProj u
      = (fockVacProj u + fockOccProj u) * fockVacProj u -
          fockOccProj u * fockVacProj u := by noncomm_ring
    _ = fockVacProj u := by
          rw [fockVacProj_add_fockOccProj hu, fockOccProj_mul_fockVacProj, Matrix.one_mul,
            sub_zero]

theorem trace_fockOccProj_eq {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    (fockOccProj u).trace = ‖u‖ ^ 2 * (2 : ℝ) ^ (d - 1) := by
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
  rw [hd_pow, ← hcomm] at hsum
  linarith

theorem trace_fockVacProj_eq {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    (fockVacProj u).trace = ‖u‖ ^ 2 * (2 : ℝ) ^ (d - 1) := by
  change (dirContract u * dirWedge u).trace = _
  rw [Matrix.trace_mul_comm]
  exact trace_fockOccProj_eq hd u

theorem trace_fockOccProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (fockOccProj u).trace = (2 : ℝ) ^ (d - 1) := by
  rw [trace_fockOccProj_eq (one_le_dim_of_norm_eq_one hu) u, hu, one_pow, one_mul]

theorem trace_fockVacProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (fockVacProj u).trace = (2 : ℝ) ^ (d - 1) := by
  rw [trace_fockVacProj_eq (one_le_dim_of_norm_eq_one hu) u, hu, one_pow, one_mul]

private lemma rank_fockOccProj_eq_rank_dirContract {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    (fockOccProj u).rank = (dirContract u).rank := by
  have hDP : dirContract u * fockOccProj u = dirContract u := by
    calc dirContract u * fockOccProj u
        = fockVacProj u * dirContract u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = (fockVacProj u + fockOccProj u) * dirContract u -
            dirWedge u * (dirContract u * dirContract u) := by
            simp [fockOccProj, add_mul, Matrix.mul_assoc]
      _ = dirContract u := by
            rw [fockVacProj_add_fockOccProj hu, Matrix.one_mul, dirContract_sq_zero,
              Matrix.mul_zero, sub_zero]
  exact le_antisymm (Matrix.rank_mul_le_right _ _)
    (by simpa [hDP] using Matrix.rank_mul_le_right (dirContract u) (fockOccProj u))

private lemma rank_fockVacProj_eq_rank_dirWedge {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    (fockVacProj u).rank = (dirWedge u).rank := by
  have hLQ : dirWedge u * fockVacProj u = dirWedge u := by
    calc dirWedge u * fockVacProj u
        = fockOccProj u * dirWedge u := by
            simp [fockOccProj, fockVacProj, Matrix.mul_assoc]
      _ = (fockVacProj u + fockOccProj u) * dirWedge u -
            dirContract u * (dirWedge u * dirWedge u) := by
            simp [fockVacProj, add_mul, Matrix.mul_assoc]
      _ = dirWedge u := by
            rw [fockVacProj_add_fockOccProj hu, Matrix.one_mul, dirWedge_sq_zero,
              Matrix.mul_zero, sub_zero]
  exact le_antisymm (Matrix.rank_mul_le_right _ _)
    (by simpa [hLQ] using Matrix.rank_mul_le_right (dirWedge u) (fockVacProj u))

theorem rank_fockOccProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (fockOccProj u).rank = 2 ^ (d - 1) := by
  have hd : 1 ≤ d := one_le_dim_of_norm_eq_one hu
  have hEq : (fockOccProj u).rank = (fockVacProj u).rank := by
    rw [rank_fockOccProj_eq_rank_dirContract hu, rank_fockVacProj_eq_rank_dirWedge hu,
      dirContract_eq_transpose_dirWedge, Matrix.rank_transpose]
  have hr_sum : (fockOccProj u).rank + (fockVacProj u).rank = 2 * 2 ^ (d - 1) := by
    rw [rank_add_of_add_eq_one_mul_zero (fockVacProj_add_fockOccProj hu)
      (fockOccProj_mul_fockVacProj u) (fockVacProj_mul_fockOccProj u),
      Fintype.card_finset, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  omega

theorem rank_fockVacProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (fockVacProj u).rank = 2 ^ (d - 1) := by
  rw [rank_fockVacProj_eq_rank_dirWedge hu, ← Matrix.rank_transpose,
    ← dirContract_eq_transpose_dirWedge, ← rank_fockOccProj_eq_rank_dirContract hu,
    rank_fockOccProj hu]

theorem rank_dirWedge {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (dirWedge u).rank = 2 ^ (d - 1) := by
  rw [← rank_fockVacProj_eq_rank_dirWedge hu, rank_fockVacProj hu]

theorem rank_dirContract {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (dirContract u).rank = 2 ^ (d - 1) := by
  rw [← rank_fockOccProj_eq_rank_dirContract hu, rank_fockOccProj hu]

end ConcreteFockSpace

/-! ## Section 4: Bridge to `PartyTensor` Entanglement-Cut Rank and Projective Quantum `POVM`s -/

section FockTensorAndPOVM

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

/-- Entanglement-cut rank of `fockOccTensor u` across `({0}, {1})` equals `2^(d - 1)`. -/
theorem flatteningRank_fockOccTensor {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    flatteningRank {(0 : Fin 2)} (fockOccTensor u) = (2 : ℝ) ^ (d - 1) := by
  rw [fockOccTensor, flatteningRank_matrixPartyTensor, Matrix.rank_reindex, rank_fockOccProj hu]
  push_cast
  rfl

/-- Logarithmic spectral price of `fockOccTensor u` across `({0}, {1})` equals `d - 1` ebits. -/
theorem price_fockOccTensor {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    price (flatteningSpectralPoint {(0 : Fin 2)} (by simp) ⟨1, by simp⟩) (fockOccTensor u) =
      ((d - 1 : ℕ) : ℝ) := by
  simp only [price, flatteningSpectralPoint, flatteningRank_fockOccTensor hu, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- **Projective Quantum `POVM` Along Euclidean Direction `u` (`fockDirectionPOVM`)**:
for any unit vector `‖u‖ = 1`, `true ↦ fockOccProj u` and `false ↦ fockVacProj u` (lifted to `ℂ`
via `povmOfRealProjector`) form a projective binary `POVM` on `Finset (Fin d)`. -/
noncomputable def fockDirectionPOVM {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    POVM (Finset (Fin d)) Bool :=
  povmOfRealProjector (fockOccProj u) (fockOccProj_transpose u) (fockOccProj_mul_self hu)

@[simp]
lemma fockDirectionPOVM_true {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    fockDirectionPOVM u hu true = (fockOccProj u).map Complex.ofRealHom := rfl

@[simp]
lemma fockDirectionPOVM_false {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    fockDirectionPOVM u hu false = (fockVacProj u).map Complex.ofRealHom := by
  rw [fockDirectionPOVM, povmOfRealProjector_false]
  congr 1
  exact (eq_sub_of_add_eq (fockVacProj_add_fockOccProj hu)).symm

theorem fockDirectionPOVM_isProjective {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    (fockDirectionPOVM u hu).IsProjective :=
  povmOfRealProjector_isProjective (fockOccProj u) (fockOccProj_transpose u)
    (fockOccProj_mul_self hu)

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
occupation probability `⟪u, v⟫^2`. -/
theorem bornProb_fockModeState_true {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    bornProb (fockModeState v hv) (fockDirectionPOVM u hu) true = ⟪u, v⟫ ^ 2 := by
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
    simp only [fockDirectionPOVM_true, dotProduct, mulVec, fockModeVec, Pi.star_apply,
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

/-- Complementary vacancy probability `1 - ⟪u, v⟫^2` for `fockDirectionPOVM u hu` on
`fockModeState v hv`. -/
theorem bornProb_fockModeState_false {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    bornProb (fockModeState v hv) (fockDirectionPOVM u hu) false = 1 - ⟪u, v⟫ ^ 2 := by
  have htot := sum_bornProb (fockModeState v hv) (fockDirectionPOVM u hu)
  rw [Fintype.sum_bool, bornProb_fockModeState_true hu hv] at htot
  linarith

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
    exact continuous_finsetSum _ fun i _ => (hcoord i).mul continuous_const
  have hD_entry : ∀ s t : Finset (Fin d),
      Continuous fun u : EuclideanSpace ℝ (Fin d) => dirContract u s t := by
    intro s t
    simp only [dirContract_eq_transpose_dirWedge, Matrix.transpose_apply]
    exact hL_entry t s
  have hP_entry : ∀ s t : Finset (Fin d),
      Continuous fun u : EuclideanSpace ℝ (Fin d) => fockOccProj u s t := by
    intro s t
    simp only [fockOccProj, Matrix.mul_apply]
    exact continuous_finsetSum _ fun r _ => (hL_entry s r).mul (hD_entry r t)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.re_sum]
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
  have hre : ∀ u : EuclideanSpace ℝ (Fin d),
      (ρ.mat s t * (fockOccProj u t s : ℂ)).re = (ρ.mat s t).re * fockOccProj u t s :=
    fun u => by simp [Complex.mul_re]
  simp_rw [hre]
  exact continuous_const.mul (hP_entry t s)

end FockTensorAndPOVM

end SOA.Quantum

#print axioms SOA.Quantum.extContract_mul_extWedge_add
#print axioms SOA.Quantum.extContract_mul_extWedge_add_ring
#print axioms SOA.Quantum.extAlgVacProj_add_extAlgOccProj
#print axioms SOA.Quantum.extAlgOccProj_mul_self
#print axioms SOA.Quantum.extAlgVacProj_mul_self
#print axioms SOA.Quantum.dirContract_mul_dirWedge_add
#print axioms SOA.Quantum.fockVecMap_extAlgContract
#print axioms SOA.Quantum.fockVecMap_surjective
#print axioms SOA.Quantum.fockVacProj_add_fockOccProj
#print axioms SOA.Quantum.fockOccProj_mul_self
#print axioms SOA.Quantum.fockVacProj_mul_self
#print axioms SOA.Quantum.trace_fockOccProj
#print axioms SOA.Quantum.trace_fockVacProj
#print axioms SOA.Quantum.rank_fockOccProj
#print axioms SOA.Quantum.rank_fockVacProj
#print axioms SOA.Quantum.rank_dirWedge
#print axioms SOA.Quantum.rank_dirContract
#print axioms SOA.Quantum.flatteningRank_fockOccTensor
#print axioms SOA.Quantum.price_fockOccTensor
#print axioms SOA.Quantum.fockDirectionPOVM_isProjective
#print axioms SOA.Quantum.bornProb_fockModeState_true
#print axioms SOA.Quantum.bornProb_fockModeState_false
#print axioms SOA.Quantum.continuous_fockOccExpectation
