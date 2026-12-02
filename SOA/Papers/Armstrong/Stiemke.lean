import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

/-!
# Stiemke's transposition theorem

For a linear subspace `V` of `ι → ℝ` (`ι` finite), exactly one of the following holds:

* there is a strictly positive vector `x` orthogonal to `V`;
* `V` contains a nonzero nonnegative vector.

This is Stiemke's theorem (1915) in subspace form; with `V` the row space of a matrix `A` it reads
"either `A x = 0` has a solution `x > 0`, or `yᵀ A ≥ 0, yᵀ A ≠ 0` has a solution". It is derived
here from Mathlib's geometric Farkas lemma `ProperCone.hyperplane_separation`, applied to `V` and
the convex hull of the unit vectors.

* E. Stiemke, *Über positive Lösungen homogener linearer Gleichungen*, Math. Ann. 76 (1915)
  340–342, doi:10.1007/BF01458147.
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley 1986, §7.8 (Stiemke's theorem
  among the variants of Farkas' lemma).
-/

open Finset

namespace SOA.Papers.Armstrong

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Stiemke's theorem.** A subspace `V` of `ι → ℝ` has a strictly positive orthogonal vector iff
it contains no nonzero nonnegative vector. -/
theorem exists_pos_orthogonal_iff (V : Submodule ℝ (ι → ℝ)) :
    (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ z ∈ V, ∑ i, x i * z i = 0) ↔
      ∀ z ∈ V, (∀ i, 0 ≤ z i) → z = 0 := by
  constructor
  · rintro ⟨x, hx, horth⟩ z hz hnn
    have h0 := horth z hz
    have : ∀ i ∈ univ, x i * z i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hx i).le (hnn i)).1 h0
    funext i
    simpa [(hx i).ne'] using this i (mem_univ i)
  · intro hV
    let C : ProperCone ℝ (ι → ℝ) :=
      { toSubmodule := V.restrictScalars NNReal
        isClosed' := V.isClosed_of_finiteDimensional }
    let K : Set (ι → ℝ) := convexHull ℝ (Set.range fun i => Pi.single i 1)
    have hKsub : K ⊆ {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        refine ⟨fun i => ?_, by simp⟩
        rcases eq_or_ne i j with rfl | h <;> simp [*]
      · rintro a ⟨ha, ha1⟩ b ⟨hb, hb1⟩ s t hs ht hst
        refine ⟨fun i => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have := ha i; have := hb i; positivity
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, ha1,
            hb1, mul_one, hst]
    have hdisj : Disjoint K (C : Set (ι → ℝ)) := by
      rw [Set.disjoint_left]
      intro z hzK hzC
      obtain ⟨hnn, h1⟩ := hKsub hzK
      have hz0 := hV z hzC hnn
      simp [hz0] at h1
    obtain ⟨f, hfC, hfK⟩ := C.hyperplane_separation (convex_convexHull ℝ _)
      ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)) hdisj
    have hf0 : ∀ z ∈ V, f z = 0 := fun z hz =>
      le_antisymm (by simpa using hfC (-z) (V.neg_mem hz)) (hfC z hz)
    refine ⟨fun i => -f (Pi.single i 1),
      fun i => neg_pos.2 (hfK _ (subset_convexHull ℝ _ ⟨i, rfl⟩)), fun z hz => ?_⟩
    have hexp : f z = ∑ i, z i * f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp only [map_sum, map_smul, smul_eq_mul]
    have := hf0 z hz
    rw [hexp] at this
    simp only [neg_mul, sum_neg_distrib, neg_eq_zero]
    rw [← this]
    exact sum_congr rfl fun i _ => mul_comm _ _

end SOA.Papers.Armstrong
