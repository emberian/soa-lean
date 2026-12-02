import SOA.LinearAlgebra.PerronFrobeniusStochastic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false

/-!
# The Perron–Frobenius theorem for primitive matrices

Let `A` be a primitive real matrix: entrywise nonnegative, with some power `A ^ k` entrywise
positive (`Matrix.IsPrimitive`). Then there is a real `r > 0` and strictly
positive vectors `v`, `w` with `A v = r v`, `wᵀ A = r wᵀ`, `wᵀ v = 1`, and

  `A ^ m / r ^ m → v wᵀ`   geometrically fast.

This file proves that statement (`Matrix.IsPrimitive.exists_perron`) and the usual spectral
consequences.

## Proof

1. *Existence of a positive eigenvector* (`Matrix.IsPrimitive.exists_pos_eigenvector`), by the
   Collatz–Wielandt maximisation: the function `y ↦ min_i (A y)_i / y_i` is continuous on the
   image `A ^ k (Δ)` of the simplex, which consists of strictly positive vectors; a maximiser
   `v` satisfies `A v ≥ r v`, and if the inequality were strict somewhere then `A ^ k v` would
   do strictly better.
2. *Convergence*. With `v > 0` and `A v = r v`, the matrix `P i j = A i j v j / (r v i)` is
   stochastic and primitive, and `P ^ m = D⁻¹ A ^ m D / r ^ m` with `D = diag v`. The ergodic
   theorem for primitive stochastic matrices (`SOA.LinearAlgebra.PerronFrobeniusStochastic`,
   Doeblin–Dobrushin contraction) gives `P ^ m → 1 πᵀ` geometrically; then `w = π / v`.
3. *Spectral consequences* follow from the convergence: if `A x = μ x` over `ℂ` with `x ≠ 0`,
   then `(μ / r) ^ m x → v (wᵀ x)`, so the powers of `μ / r` converge, which forces `|μ| < r` or
   `μ = r`; for `μ = r` it gives `x = (wᵀ x) v`.

This route (Collatz–Wielandt for existence, contraction for convergence) uses neither the Jordan
form nor Brouwer's fixed point theorem nor complex spectral theory, which textbook proofs of the
convergence statement commonly use (one or another of them).

## Main results

* `Matrix.IsPrimitive.exists_pos_eigenvector`: a positive eigenvector with a positive eigenvalue.
* `Matrix.IsPrimitive.exists_perron`: **the Perron–Frobenius theorem for primitive matrices**,
  with the geometric convergence `|(A ^ m) i j / r ^ m - v i * w j| ≤ C ρ ^ m`, `ρ < 1`.
* `Matrix.IsPrimitive.exists_isPerronTriple`, `Matrix.IsPerronTriple.tendsto_pow`: the same,
  packaged, with `A ^ m / r ^ m → vecMulVec v w`.
* `Matrix.IsPerronTriple.le_of_mulVec_le`, `Matrix.IsPerronTriple.le_of_le_mulVec` and their
  left versions: **subinvariance** (Collatz–Wielandt bounds); `eq_of_mulVec_eq`: every
  nonnegative eigenvector belongs to `r`, so the Perron root is unique.
* `Matrix.IsPerronTriple.norm_le`: every complex eigenvalue has modulus at most `r`.
* `Matrix.IsPrimitive.norm_lt`: **strict dominance**: every complex eigenvalue other than `r`
  has modulus less than `r`.
* `Matrix.IsPrimitive.eq_smul_of_mulVec_eq`: **geometric simplicity**: every eigenvector for `r`
  is a multiple of `v`.
* `Matrix.IsPrimitive.rootMultiplicity_charpoly`: **algebraic simplicity**: `r` is a simple root
  of the characteristic polynomial.
* `Matrix.IsPerronTriple.spectralRadius_eq`: `r` is the spectral radius of `A` (over `ℂ`).
* `Matrix.IsIrreducible.exists_isPerronTriple`: the eigen-part of the theorem for irreducible
  (possibly periodic) matrices, via the primitivity of `1 + A`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, revised printing of the 2nd edition,
  Springer Series in Statistics, Springer, New York, 2006, doi:10.1007/0-387-32792-4.
  The definition of primitivity is Mathlib's (`Matrix.IsPrimitive`, Seneta Definition 1.1, as
  cited there); the book itself was not available to this development.
* H.-O. Georgii, E. Baake, *Supercritical multitype branching processes: the ancestral types of
  typical individuals*, Adv. Appl. Probab. 35 (2003) 1090–1110, arXiv:math/0302049, §2 (the
  statement of Perron–Frobenius used for branching processes).
* The Collatz–Wielandt function is named after L. Collatz (Math. Z. 48, 1942) and H. Wielandt
  (Math. Z. 52, 1950); neither paper was read.
-/

open Finset Filter Topology

/-- Dividing each coordinate by the total cancels a common nonzero asymptotic scale. -/
theorem tendsto_proportions_of_scaled {T : Type*} [Fintype T] {z : ℕ → T → ℝ} {w : T → ℝ} {r c : ℝ}
    (hr : r ≠ 0) (hc : c ≠ 0) (hw : ∑ s, w s ≠ 0)
    (hz : ∀ s, Tendsto (fun n => z n s / r ^ n) atTop (𝓝 (c * w s))) (t : T) :
    Tendsto (fun n => z n t / ∑ s, z n s) atTop (𝓝 (w t / ∑ s, w s)) := by
  have hden := tendsto_finsetSum univ fun s _ => hz s
  rw [← mul_sum] at hden
  have hdiv := (hz t).div hden (mul_ne_zero hc hw)
  rw [mul_div_mul_left _ _ hc] at hdiv
  exact hdiv.congr fun n => by
    simp only [Pi.div_apply, ← sum_div]
    exact div_div_div_cancel_right₀ (pow_ne_zero n hr) _ _

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-! ### Existence of a positive eigenvector -/

section Existence

/-- The Collatz–Wielandt function `y ↦ min_i (A y)_i / y_i`. -/
noncomputable def collatzWielandt [Nonempty n] (A : Matrix n n ℝ) (y : n → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => (A *ᵥ y) i / y i

omit [DecidableEq n] in
theorem mulVec_pos_of_pos {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {x : n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) (i : n) : 0 < (B *ᵥ x) i := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact sum_pos' (fun l _ => mul_nonneg (hB i l).le (hx0 l))
    ⟨j, mem_univ j, mul_pos (hB i j) (lt_of_le_of_ne (hx0 j) (Ne.symm hj))⟩

omit [DecidableEq n] in
theorem mulVec_nonneg {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {x : n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (i : n) : 0 ≤ (B *ᵥ x) i :=
  sum_nonneg fun l _ => mul_nonneg (hB i l) (hx0 l)

theorem pow_mulVec_eq_of_mulVec_eq {R : Type*} [CommSemiring R] {B : Matrix n n R} {v : n → R}
    {r : R} (h : B *ᵥ v = r • v) (m : ℕ) :
    B ^ m *ᵥ v = r ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

theorem vecMul_pow_eq_of_vecMul_eq {R : Type*} [CommSemiring R] {B : Matrix n n R} {w : n → R}
    {r : R} (h : w ᵥ* B = r • w) (m : ℕ) :
    w ᵥ* B ^ m = r ^ m • w := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]

open Convexity in
/-- **Existence of a Perron eigenvector**, by maximising the Collatz–Wielandt function over the
image of the standard simplex `StdSimplex ℝ n` under a positive power of `A`. -/
theorem IsPrimitive.exists_pos_eigenvector [Nonempty n] (hA : A.IsPrimitive) :
    ∃ r > (0 : ℝ), ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  obtain ⟨k, hk, hpos⟩ := hA.exists_pos_pow
  set B := A ^ k
  have hAB : A * B = B * A := (Commute.self_pow A k).eq
  have hBS : ∀ (x : StdSimplex ℝ n) (i : n), 0 < (B *ᵥ x.weights) i := fun x i =>
    mulVec_pos_of_pos hpos x.weights_nonneg
      (fun h => by simpa [h] using x.total_of_fintype) i
  set g : StdSimplex ℝ n → ℝ := fun x => collatzWielandt A (B *ᵥ x.weights)
  have hw_cont : Continuous (fun x : StdSimplex ℝ n => (x.weights : n → ℝ)) :=
    continuous_pi fun i => StdSimplex.continuous_weights_apply ℝ i
  have hg : Continuous g := by
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    refine Continuous.div ?_ ?_ fun x => (hBS x i).ne'
    · exact (continuous_apply i).comp
        (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec hw_cont))
    · exact (continuous_apply i).comp (continuous_const.matrix_mulVec hw_cont)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Nonempty (StdSimplex ℝ n) := ⟨StdSimplex.single i₀⟩
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  set v := B *ᵥ (x.weights : n → ℝ)
  set R := collatzWielandt A v
  have hv : ∀ i, 0 < v i := hBS x
  -- `R v ≤ A v`
  have hRv : ∀ i, R * v i ≤ (A *ᵥ v) i := fun i =>
    (le_div_iff₀ (hv i)).1 (inf'_le (fun i => (A *ᵥ v) i / v i) (mem_univ i))
  -- homogeneity of the Collatz–Wielandt function
  have hhom : ∀ (c : ℝ) (y : n → ℝ), 0 < c →
      collatzWielandt A (c • y) = collatzWielandt A y := fun c y hc => by
    unfold collatzWielandt
    congr 1
    funext i
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hc.ne']
  -- maximality, transported to all positive vectors
  have hle : ∀ y : n → ℝ, (∀ i, 0 < y i) → collatzWielandt A (B *ᵥ y) ≤ R := fun y hy => by
    have hs : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) univ_nonempty
    let yS : StdSimplex ℝ n :=
      { weights := Finsupp.equivFunOnFinite.symm ((∑ i, y i)⁻¹ • y)
        nonneg := fun i => by
          simpa using mul_nonneg (inv_nonneg.2 hs.le) (hy i).le
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp [← mul_sum, inv_mul_cancel₀ hs.ne'] }
    have hyS_coe : (yS.weights : n → ℝ) = (∑ i, y i)⁻¹ • y := by ext i; simp [yS]
    have : B *ᵥ y = (∑ i, y i) • (B *ᵥ (yS.weights : n → ℝ)) := by
      rw [hyS_coe, mulVec_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [this, hhom _ _ hs]
    exact hmax (Set.mem_univ yS)
  have hR0 : 0 ≤ R := le_inf' _ _ fun i _ =>
    div_nonneg (mulVec_nonneg hA.nonneg (fun j => (hv j).le) i) (hv i).le
  -- `A v = R v`
  have heig : A *ᵥ v = R • v := by
    by_contra hne
    set z := A *ᵥ v - R • v
    have hz0 : ∀ i, 0 ≤ z i := fun i => by simp [z, hRv i]
    have hz : z ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    have hBz : ∀ i, 0 < (B *ᵥ z) i := mulVec_pos_of_pos hpos hz0 hz
    have hBv : ∀ i, 0 < (B *ᵥ v) i := fun i =>
      mulVec_pos_of_pos hpos (fun j => (hv j).le) (fun h => by simpa [h] using hv i₀) i
    have hcomm : A *ᵥ (B *ᵥ v) - R • (B *ᵥ v) = B *ᵥ z := by
      simp only [z, mulVec_sub, mulVec_smul, mulVec_mulVec, hAB]
    have hlt : R < collatzWielandt A (B *ᵥ v) := (lt_inf'_iff _).2 fun i _ => by
      rw [lt_div_iff₀ (hBv i)]
      have := congrFun hcomm i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith [hBz i]
    exact absurd (hle v hv) (not_le.2 hlt)
  refine ⟨R, ?_, v, hv, heig⟩
  rcases hR0.lt_or_eq with h | h
  · exact h
  · exfalso
    have := congrFun (pow_mulVec_eq_of_mulVec_eq heig k) i₀
    rw [← h, zero_pow hk.ne', zero_smul] at this
    exact (mulVec_pos_of_pos hpos (fun j => (hv j).le)
      (fun h' => by simpa [h'] using hv i₀) i₀).ne' this

end Existence

/-! ### Convergence -/

section Convergence

/-- The stochastic matrix `D⁻¹ A D / r` attached to a positive eigenvector `v`, `D = diag v`. -/
noncomputable def doob (A : Matrix n n ℝ) (r : ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  of fun i j => A i j * v j / (r * v i)

theorem doob_pow_apply {r : ℝ} {v : n → ℝ} (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (m : ℕ) (i j : n) :
    (doob A r v ^ m) i j = (A ^ m) i j * v j / (r ^ m * v i) := by
  induction m generalizing j with
  | zero =>
    by_cases h : i = j
    · subst h; simp [hv i]
    · simp [h]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply, sum_mul, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [ih, doob, of_apply]
    field_simp [hv l, hv i, hr]
    ring

theorem doob_mem_rowStochastic (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} {v : n → ℝ} (hr : 0 < r)
    (hv : ∀ i, 0 < v i) (h : A *ᵥ v = r • v) : doob A r v ∈ rowStochastic ℝ n := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
  · exact div_nonneg (mul_nonneg (hA i j) (hv j).le) (mul_pos hr (hv i)).le
  · have := congrFun h i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [doob, of_apply, ← sum_div, this]
    exact div_self (mul_pos hr (hv i)).ne'

/-- **The Perron–Frobenius theorem for primitive matrices.** A primitive real matrix has a
positive eigenvalue `r` with strictly positive right and left eigenvectors `v`, `w`, normalised
by `wᵀ v = 1`, and `A ^ m / r ^ m` converges to `v wᵀ` geometrically fast. -/
theorem IsPrimitive.exists_perron [Nonempty n] (hA : A.IsPrimitive) :
    ∃ r > (0 : ℝ), ∃ v w : n → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ A *ᵥ v = r • v ∧
      w ᵥ* A = r • w ∧ w ⬝ᵥ v = 1 ∧
      ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m i j, |(A ^ m) i j / r ^ m - v i * w j| ≤ C * ρ ^ m := by
  obtain ⟨r, hr, v, hv, heig⟩ := hA.exists_pos_eigenvector
  set P := doob A r v
  have hv0 : ∀ i, v i ≠ 0 := fun i => (hv i).ne'
  have hPm := doob_pow_apply (A := A) hr.ne' hv0
  have hPs := doob_mem_rowStochastic hA.nonneg hr hv heig
  have hPp : P.IsPrimitive := by
    obtain ⟨k, hk, hpos⟩ := hA.exists_pos_pow
    refine ⟨fun i j => nonneg_of_mem_rowStochastic hPs, k, hk, fun i j => ?_⟩
    rw [hPm]
    exact div_pos (mul_pos (hpos i j) (hv j)) (mul_pos (pow_pos hr k) (hv i))
  obtain ⟨π, hπ, hsum, hstat, C, ρ, hρ0, hρ1, hest⟩ :=
    hPp.exists_stationary_of_mem_rowStochastic hPs
  set w : n → ℝ := fun j => π j / v j
  -- the ratio of the largest to the smallest coordinate of `v`
  set K := univ.sup' univ_nonempty v / univ.inf' univ_nonempty v
  have hK : ∀ i j, v i / v j ≤ K := fun i j =>
    div_le_div₀ ((hv i).le.trans (le_sup' v (mem_univ i))) (le_sup' v (mem_univ i))
      ((lt_inf'_iff _).2 fun j _ => hv j) (inf'_le v (mem_univ j))
  refine ⟨r, hr, v, w, hv, fun j => div_pos (hπ j) (hv j), heig, ?_, ?_, K * C, ρ, hρ0, hρ1,
    fun m i j => ?_⟩
  · funext j
    have := congrFun hstat j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, P, doob, of_apply] at this ⊢
    calc ∑ x, w x * A x j = ∑ x, r / v j * (π x * (A x j * v j / (r * v x))) :=
          sum_congr rfl fun x _ => by
            simp only [w]
            field_simp [hv0 x, hv0 j, hr.ne']
      _ = r * w j := by rw [← mul_sum, this]; simp only [w]; ring
  · simp only [dotProduct, w]
    rw [← hsum]
    exact sum_congr rfl fun j _ => div_mul_cancel₀ _ (hv0 j)
  · have h1 : (A ^ m) i j / r ^ m - v i * w j = v i / v j * ((P ^ m) i j - π j) := by
      simp only [w]
      rw [hPm]
      field_simp [hv0 i, hv0 j, pow_ne_zero m hr.ne']
    have h2 := hest m i j
    rw [h1, abs_mul, abs_of_pos (div_pos (hv i) (hv j)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (div_pos (hv i) (hv j)).le).trans
      (mul_le_mul_of_nonneg_right (hK i j) ((abs_nonneg _).trans h2))

end Convergence

/-! ### Perron triples -/

section Triple

omit [DecidableEq n]

/-- A **Perron triple** `(r, v, w)` of a real square matrix: a positive eigenvalue `r` with
strictly positive right and left eigenvectors `v`, `w`, normalised by `wᵀ v = 1`. -/
structure IsPerronTriple (A : Matrix n n ℝ) (r : ℝ) (v w : n → ℝ) : Prop where
  pos : 0 < r
  right_pos : ∀ i, 0 < v i
  left_pos : ∀ i, 0 < w i
  mulVec_eq : A *ᵥ v = r • v
  vecMul_eq : w ᵥ* A = r • w
  dotProduct_eq : w ⬝ᵥ v = 1

variable {r : ℝ} {v w : n → ℝ}

/-- A primitive matrix has a Perron triple, with geometric convergence of `A ^ m / r ^ m`. -/
theorem IsPrimitive.exists_isPerronTriple [DecidableEq n] [Nonempty n] (hA : A.IsPrimitive) :
    ∃ r v w, A.IsPerronTriple r v w ∧ ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m i j, |(A ^ m) i j / r ^ m - v i * w j| ≤ C * ρ ^ m := by
  obtain ⟨r, hr, v, w, hv, hw, h1, h2, h3, rest⟩ := hA.exists_perron
  exact ⟨r, v, w, ⟨hr, hv, hw, h1, h2, h3⟩, rest⟩

theorem dotProduct_pos_of_pos {w x : n → ℝ} (hw : ∀ i, 0 < w i) (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) : 0 < w ⬝ᵥ x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact sum_pos' (fun l _ => mul_nonneg (hw l).le (hx0 l))
    ⟨j, mem_univ j, mul_pos (hw j) (lt_of_le_of_ne (hx0 j) (Ne.symm hj))⟩

namespace IsPerronTriple

theorem right_ne_zero (h : A.IsPerronTriple r v w) : v ≠ 0 := fun h0 => by
  have := h.dotProduct_eq; rw [h0, dotProduct_zero] at this; exact zero_ne_one this

theorem left_ne_zero (h : A.IsPerronTriple r v w) : w ≠ 0 := fun h0 => by
  have := h.dotProduct_eq; rw [h0, zero_dotProduct] at this; exact zero_ne_one this

theorem transpose (h : A.IsPerronTriple r v w) : Aᵀ.IsPerronTriple r w v :=
  ⟨h.pos, h.left_pos, h.right_pos, by rw [mulVec_transpose, h.vecMul_eq],
    by rw [vecMul_transpose, h.mulVec_eq], by rw [dotProduct_comm, h.dotProduct_eq]⟩

/-- **Subinvariance, lower bound.** If `s x ≤ A x` for a nonnegative `x ≠ 0`, then `s ≤ r`. -/
theorem le_of_le_mulVec (h : A.IsPerronTriple r v w) {x : n → ℝ} {s : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) (hs : ∀ i, s * x i ≤ (A *ᵥ x) i) : s ≤ r := by
  have hpos := dotProduct_pos_of_pos h.left_pos hx0 hx
  have h1 : w ⬝ᵥ (A *ᵥ x) = r * (w ⬝ᵥ x) := by
    rw [dotProduct_mulVec, h.vecMul_eq, smul_dotProduct, smul_eq_mul]
  have h2 : s * (w ⬝ᵥ x) ≤ w ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct, dotProduct, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hs i) (h.left_pos i).le
  rw [h1] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- **Subinvariance, upper bound.** If `A x ≤ s x` for a nonnegative `x ≠ 0`, then `r ≤ s`. -/
theorem le_of_mulVec_le (h : A.IsPerronTriple r v w) {x : n → ℝ} {s : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) (hs : ∀ i, (A *ᵥ x) i ≤ s * x i) : r ≤ s := by
  have hpos := dotProduct_pos_of_pos h.left_pos hx0 hx
  have h1 : w ⬝ᵥ (A *ᵥ x) = r * (w ⬝ᵥ x) := by
    rw [dotProduct_mulVec, h.vecMul_eq, smul_dotProduct, smul_eq_mul]
  have h2 : w ⬝ᵥ (A *ᵥ x) ≤ s * (w ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hs i) (h.left_pos i).le
  rw [h1] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- Subinvariance for row vectors, lower bound. -/
theorem le_of_le_vecMul (h : A.IsPerronTriple r v w) {x : n → ℝ} {s : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) (hs : ∀ i, s * x i ≤ (x ᵥ* A) i) : s ≤ r :=
  h.transpose.le_of_le_mulVec hx0 hx fun i => by rw [mulVec_transpose]; exact hs i

/-- Subinvariance for row vectors, upper bound. -/
theorem le_of_vecMul_le (h : A.IsPerronTriple r v w) {x : n → ℝ} {s : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) (hs : ∀ i, (x ᵥ* A) i ≤ s * x i) : r ≤ s :=
  h.transpose.le_of_mulVec_le hx0 hx fun i => by rw [mulVec_transpose]; exact hs i

/-- **Every nonnegative eigenvector belongs to the Perron root.** -/
theorem eq_of_mulVec_eq (h : A.IsPerronTriple r v w) {x : n → ℝ} {μ : ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) (hμ : A *ᵥ x = μ • x) : μ = r :=
  le_antisymm (h.le_of_le_mulVec hx0 hx fun i => by simp [hμ])
    (h.le_of_mulVec_le hx0 hx fun i => by simp [hμ])

/-- **The Perron root is unique**: two Perron triples have the same root. -/
theorem eq_root {r' : ℝ} {v' w' : n → ℝ} (h : A.IsPerronTriple r v w)
    (h' : A.IsPerronTriple r' v' w') : r' = r :=
  h.eq_of_mulVec_eq (fun i => (h'.right_pos i).le) h'.right_ne_zero h'.mulVec_eq

/-- The Perron root dominates every diagonal entry. -/
theorem diag_le [DecidableEq n] (h : A.IsPerronTriple r v w) (hA : ∀ i j, 0 ≤ A i j) (i : n) : A i i ≤ r := by
  refine h.le_of_le_mulVec (x := Pi.single i 1) (fun j => ?_) (fun h0 => ?_) fun j => ?_
  · by_cases hj : j = i <;> simp [hj]
  · simpa using congrFun h0 i
  · by_cases hj : j = i
    · subst hj; simp [mulVec, dotProduct, Pi.single_apply]
    · simp [Pi.single_apply, hj, mulVec, dotProduct, hA j i]

/-- The Perron root lies between the smallest and the largest row sum. -/
theorem le_sum_row (h : A.IsPerronTriple r v w) [Nonempty n] :
    univ.inf' univ_nonempty (fun i => ∑ j, A i j) ≤ r ∧
      r ≤ univ.sup' univ_nonempty (fun i => ∑ j, A i j) := by
  have h1 : (1 : n → ℝ) ≠ 0 := fun h0 => by
    obtain ⟨i⟩ := ‹Nonempty n›; simpa using congrFun h0 i
  refine ⟨h.le_of_le_mulVec (fun _ => zero_le_one) h1 fun i => ?_,
    h.le_of_mulVec_le (fun _ => zero_le_one) h1 fun i => ?_⟩
  · simp only [mulVec, dotProduct, mul_one]
    exact inf'_le (fun i => ∑ j, A i j) (mem_univ i)
  · simp only [mulVec, dotProduct, mul_one]
    exact le_sup' (fun i => ∑ j, A i j) (mem_univ i)

/-- The right Perron vector is an eigenvector of `Matrix.toLin' A` in Mathlib's `Module.End`
sense. -/
theorem hasEigenvector_right [DecidableEq n] (h : A.IsPerronTriple r v w) :
    Module.End.HasEigenvector (toLin' A) r v := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, toLin'_apply]
  exact ⟨h.mulVec_eq, h.right_ne_zero⟩

/-- The left Perron vector is an eigenvector of `Matrix.toLin' Aᵀ` in Mathlib's `Module.End`
sense. -/
theorem hasEigenvector_left [DecidableEq n] (h : A.IsPerronTriple r v w) :
    Module.End.HasEigenvector (toLin' Aᵀ) r w :=
  h.transpose.hasEigenvector_right

/-- The Perron root is an eigenvalue of `Matrix.toLin' A` (`Module.End.HasEigenvalue`). -/
theorem hasEigenvalue [DecidableEq n] (h : A.IsPerronTriple r v w) :
    Module.End.HasEigenvalue (toLin' A) r :=
  Module.End.hasEigenvalue_of_hasEigenvector h.hasEigenvector_right

/-- **Every complex eigenvalue of a nonnegative matrix has modulus at most its Perron root.** -/
theorem norm_le (h : A.IsPerronTriple r v w) (hA : ∀ i j, 0 ≤ A i j) {μ : ℂ} {x : n → ℂ}
    (hx : x ≠ 0) (hμ : A.map (↑) *ᵥ x = μ • x) : ‖μ‖ ≤ r := by
  refine h.le_of_le_mulVec (x := fun i => ‖x i‖) (fun i => norm_nonneg _) (fun h0 => hx ?_)
    fun i => ?_
  · funext i; simpa using congrFun h0 i
  · have := congrFun hμ i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at this
    calc ‖μ‖ * ‖x i‖ = ‖∑ j, (A i j : ℂ) * x j‖ := by rw [this, norm_mul]
      _ ≤ ∑ j, ‖(A i j : ℂ) * x j‖ := norm_sum_le _ _
      _ = (A *ᵥ fun i => ‖x i‖) i := by
        simp only [mulVec, dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hA _ _)]

/-- Every real eigenvalue (`Module.End.HasEigenvalue (toLin' A)`) of a nonnegative matrix has
absolute value at most its Perron root. -/
theorem abs_le_of_hasEigenvalue [DecidableEq n] (h : A.IsPerronTriple r v w)
    (hA : ∀ i j, 0 ≤ A i j) {μ : ℝ} (hμ : Module.End.HasEigenvalue (toLin' A) μ) : |μ| ≤ r := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have heig : A *ᵥ x = μ • x := by simpa [toLin'_apply] using hx.apply_eq_smul
  refine h.le_of_le_mulVec (x := fun i => |x i|) (fun i => abs_nonneg _) (fun h0 => hx.2 ?_)
    fun i => ?_
  · funext i; simpa using congrFun h0 i
  · have := congrFun heig i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    calc |μ| * |x i| = |∑ j, A i j * x j| := by rw [this, abs_mul]
      _ ≤ ∑ j, |A i j * x j| := abs_sum_le_sum_abs _ _
      _ = (A *ᵥ fun i => |x i|) i := by
        simp only [mulVec, dotProduct, abs_mul, abs_of_nonneg (hA _ _)]

/-- Every complex eigenvalue (`Module.End.HasEigenvalue`) of a nonnegative matrix has modulus at
most its Perron root. -/
theorem norm_le_of_hasEigenvalue [DecidableEq n] (h : A.IsPerronTriple r v w)
    (hA : ∀ i j, 0 ≤ A i j) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toLin' (A.map ((↑) : ℝ → ℂ))) μ) : ‖μ‖ ≤ r := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact h.norm_le hA hx.2 (by simpa [toLin'_apply] using hx.apply_eq_smul)

/-- The rank-one Perron projector `vecMulVec v w` is idempotent when `w ⬝ᵥ v = 1`. -/
theorem vecMulVec_mul_self (h : A.IsPerronTriple r v w) :
    vecMulVec v w * vecMulVec v w = vecMulVec v w := by
  ext i j
  have hvw : ∑ k, w k * v k = 1 := h.dotProduct_eq
  calc (vecMulVec v w * vecMulVec v w) i j
      = ∑ k, v i * w k * (v k * w j) := by simp [Matrix.mul_apply, vecMulVec_apply]
    _ = v i * (∑ k, w k * v k) * w j := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = (vecMulVec v w) i j := by rw [hvw, mul_one, vecMulVec_apply]

theorem mul_vecMulVec (h : A.IsPerronTriple r v w) :
    A * vecMulVec v w = r • vecMulVec v w := by
  ext i j
  have hi := congrFun h.mulVec_eq i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  calc (A * vecMulVec v w) i j = ∑ k, A i k * (v k * w j) := by
        simp [Matrix.mul_apply, vecMulVec_apply]
    _ = (∑ k, A i k * v k) * w j := by rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    _ = (r • vecMulVec v w) i j := by rw [hi]; simp [vecMulVec_apply, mul_assoc]

theorem vecMulVec_mul (h : A.IsPerronTriple r v w) :
    vecMulVec v w * A = r • vecMulVec v w := by
  ext i j
  have hj := congrFun h.vecMul_eq j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
  calc (vecMulVec v w * A) i j = ∑ k, v i * w k * A k j := by
        simp [Matrix.mul_apply, vecMulVec_apply]
    _ = v i * ∑ k, w k * A k j := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = (r • vecMulVec v w) i j := by rw [hj]; simp [vecMulVec_apply]; ring

/-- **Exact Perron spectral deflation**: for `m ≥ 1`, `(A - r • v wᵀ) ^ m = A ^ m - r ^ m • v wᵀ`.
-/
theorem sub_vecMulVec_pow [DecidableEq n] (h : A.IsPerronTriple r v w) {m : ℕ} (hm : 0 < m) :
    (A - r • vecMulVec v w) ^ m = A ^ m - r ^ m • vecMulVec v w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  have hAP : ∀ m : ℕ, A ^ m * vecMulVec v w = r ^ m • vecMulVec v w := fun m => by
    induction m with
    | zero => simp
    | succ l ihl =>
      rw [pow_succ', Matrix.mul_assoc, ihl, Matrix.mul_smul, h.mul_vecMulVec, smul_smul,
        ← pow_succ]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have ht1 : A ^ (k + 1) * A = A ^ (k + 2) := by rw [← pow_succ]
    have ht2 : A ^ (k + 1) * (r • vecMulVec v w) = r ^ (k + 2) • vecMulVec v w := by
      rw [Matrix.mul_smul, hAP (k + 1), smul_smul]; congr 1; ring
    have ht3 : (r ^ (k + 1) • vecMulVec v w) * A = r ^ (k + 2) • vecMulVec v w := by
      rw [Matrix.smul_mul, h.vecMulVec_mul, smul_smul, ← pow_succ]
    have ht4 : (r ^ (k + 1) • vecMulVec v w) * (r • vecMulVec v w) =
        r ^ (k + 2) • vecMulVec v w := by
      rw [Matrix.smul_mul, Matrix.mul_smul, h.vecMulVec_mul_self, smul_smul, ← pow_succ]
    calc (A ^ (k + 1) - r ^ (k + 1) • vecMulVec v w) * (A - r • vecMulVec v w)
        = A ^ (k + 1) * A - (r ^ (k + 1) • vecMulVec v w) * A -
            (A ^ (k + 1) * (r • vecMulVec v w) -
              (r ^ (k + 1) • vecMulVec v w) * (r • vecMulVec v w)) := by
          rw [mul_sub, sub_mul, sub_mul]
      _ = A ^ (k + 2) - r ^ (k + 2) • vecMulVec v w := by
          rw [ht1, ht2, ht3, ht4, sub_self, sub_zero]

end IsPerronTriple

end Triple

/-! ### Simplicity and strict dominance for primitive matrices -/

section Primitive

variable {r : ℝ} {v w : n → ℝ}

/-- If `A ^ m / r ^ m → v wᵀ`, every eigenvector for `r` is `(wᵀ x) v`. -/
theorem eq_smul_of_tendsto (hr : r ≠ 0)
    (hlim : Tendsto (fun m : ℕ => (r ^ m)⁻¹ • A ^ m) atTop (𝓝 (vecMulVec v w)))
    {x : n → ℝ} (hx : A *ᵥ x = r • x) : x = (w ⬝ᵥ x) • v := by
  have hfix : ∀ m : ℕ, ((r ^ m)⁻¹ • A ^ m) *ᵥ x = x := fun m => by
    rw [smul_mulVec, pow_mulVec_eq_of_mulVec_eq hx, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hr), one_smul]
  have hc := ((continuous_id.matrix_mulVec
    (continuous_const : Continuous fun _ : Matrix n n ℝ => x)).tendsto _).comp hlim
  have hc' : Tendsto (fun _ : ℕ => x) atTop (𝓝 (vecMulVec v w *ᵥ x)) :=
    hc.congr fun m => hfix m
  calc x = vecMulVec v w *ᵥ x := tendsto_nhds_unique tendsto_const_nhds hc'
    _ = (w ⬝ᵥ x) • v := by
      funext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
      exact sum_congr rfl fun j _ => by ring

/-- If `A ^ m / r ^ m → v wᵀ`, every left eigenvector for `r` is `(yᵀ v) w`. -/
theorem eq_smul_of_tendsto_left (hr : r ≠ 0)
    (hlim : Tendsto (fun m : ℕ => (r ^ m)⁻¹ • A ^ m) atTop (𝓝 (vecMulVec v w)))
    {y : n → ℝ} (hy : y ᵥ* A = r • y) : y = (y ⬝ᵥ v) • w := by
  have hfix : ∀ m : ℕ, y ᵥ* ((r ^ m)⁻¹ • A ^ m) = y := fun m => by
    rw [vecMul_smul, vecMul_pow_eq_of_vecMul_eq hy, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hr), one_smul]
  have hc := (((continuous_const : Continuous fun _ : Matrix n n ℝ => y).matrix_vecMul
    continuous_id).tendsto _).comp hlim
  have hc' : Tendsto (fun _ : ℕ => y) atTop (𝓝 (y ᵥ* vecMulVec v w)) :=
    hc.congr fun m => hfix m
  have hy' := tendsto_nhds_unique tendsto_const_nhds hc'
  rwa [vecMul_vecMulVec] at hy'

/-- **The Perron–Frobenius convergence theorem**, for any Perron triple of a primitive matrix:
`A ^ m / r ^ m → v wᵀ`. -/
theorem IsPrimitive.tendsto_pow [Nonempty n] (hA : A.IsPrimitive) (h : A.IsPerronTriple r v w) :
    Tendsto (fun m : ℕ => (r ^ m)⁻¹ • A ^ m) atTop (𝓝 (vecMulVec v w)) := by
  obtain ⟨r₀, v₀, w₀, h₀, C, ρ, hρ0, hρ1, hest⟩ := hA.exists_isPerronTriple
  have hlim₀ : Tendsto (fun m : ℕ => (r₀ ^ m)⁻¹ • A ^ m) atTop (𝓝 (vecMulVec v₀ w₀)) :=
    tendsto_of_abs_sub_le_geometric hρ0 hρ1 fun m i j => by
      simpa [vecMulVec_apply, inv_mul_eq_div] using hest m i j
  have hr : r = r₀ := h₀.eq_root h
  subst hr
  have hv := eq_smul_of_tendsto h₀.pos.ne' hlim₀ h.mulVec_eq
  have hw := eq_smul_of_tendsto_left h₀.pos.ne' hlim₀ h.vecMul_eq
  have h1 : (w ⬝ᵥ v₀) * (w₀ ⬝ᵥ v) = 1 := by
    have := h.dotProduct_eq
    rw [hv, hw, smul_dotProduct, dotProduct_smul, h₀.dotProduct_eq] at this
    simpa [mul_comm] using this
  have : vecMulVec v w = vecMulVec v₀ w₀ := by
    rw [hv, hw, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, h1, one_smul]
  rwa [this]

/-- A scaled row-vector orbit converges to the left Perron vector with amplitude
given by its pairing with the right Perron vector. -/
theorem IsPrimitive.tendsto_smul_vecMul_pow [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) (x : n → ℝ) :
    Tendsto (fun k : ℕ => (r ^ k)⁻¹ • (x ᵥ* A ^ k)) atTop (𝓝 ((x ⬝ᵥ v) • w)) := by
  simpa only [Function.comp_def, id, vecMul_vecMulVec, vecMul_smul] using
    (((continuous_const : Continuous fun _ : Matrix n n ℝ => x).matrix_vecMul continuous_id).tendsto _).comp
      (hA.tendsto_pow h)

/-- **Geometric simplicity**: every eigenvector of a primitive matrix for its Perron root is a
multiple of the Perron vector. -/
theorem IsPrimitive.eq_smul_of_mulVec_eq [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) {x : n → ℝ} (hx : A *ᵥ x = r • x) : x = (w ⬝ᵥ x) • v :=
  eq_smul_of_tendsto h.pos.ne' (hA.tendsto_pow h) hx

/-- Convergent powers of a complex number: `z ^ m` converges only if `‖z‖ < 1` or `z = 1`. -/
theorem _root_.Complex.norm_lt_one_or_eq_one_of_tendsto_pow {z L : ℂ}
    (h : Tendsto (fun m : ℕ => z ^ m) atTop (𝓝 L)) : ‖z‖ < 1 ∨ z = 1 := by
  have h1 : Tendsto (fun m : ℕ => z ^ (m + 1)) atTop (𝓝 L) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => z ^ (m + 1)) atTop (𝓝 (z * L)) := by
    simp only [pow_succ']; exact h.const_mul z
  have hL : z * L = L := tendsto_nhds_unique h2 h1
  by_cases hz : z = 1
  · exact Or.inr hz
  left
  have hL0 : L = 0 := by
    have : (z - 1) * L = 0 := by rw [sub_mul, hL, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz)
  subst hL0
  by_contra hge
  push Not at hge
  have hn : Tendsto (fun m : ℕ => ‖z‖ ^ m) atTop (𝓝 0) := by
    simpa [norm_pow] using h.norm
  have := ge_of_tendsto' hn fun m => one_le_pow₀ hge
  norm_num at this

theorem map_pow_ofReal (A : Matrix n n ℝ) (m : ℕ) :
    (A ^ m).map ((↑) : ℝ → ℂ) = (A.map (↑)) ^ m := by
  induction m with
  | zero => exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := Complex.ofRealHom)

/-- **Strict dominance**: every complex eigenvalue of a primitive matrix other than its Perron
root has modulus strictly smaller than the Perron root. -/
theorem IsPrimitive.norm_lt [Nonempty n] (hA : A.IsPrimitive) (h : A.IsPerronTriple r v w)
    {μ : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hμ : A.map (↑) *ᵥ x = μ • x) (hne : μ ≠ r) :
    ‖μ‖ < r := by
  have hlim := hA.tendsto_pow h
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  -- transport the convergence to `ℂ` and apply it to `x`
  set Φ : Matrix n n ℝ → n → ℂ := fun M => M.map (↑) *ᵥ x
  have hΦ : Continuous Φ :=
    (continuous_id.matrix_map Complex.continuous_ofReal).matrix_mulVec continuous_const
  have hval : ∀ m : ℕ, Φ ((r ^ m)⁻¹ • A ^ m) = (μ / r) ^ m • x := fun m => by
    have : ((r ^ m)⁻¹ • A ^ m).map ((↑) : ℝ → ℂ) = ((r : ℂ) ^ m)⁻¹ • (A.map (↑)) ^ m := by
      rw [← map_pow_ofReal]; ext i j; simp
    simp only [Φ, this, smul_mulVec]
    rw [pow_mulVec_eq_of_mulVec_eq hμ, smul_smul, div_pow, div_eq_inv_mul]
  have hc := (hΦ.tendsto _).comp hlim
  simp only [Function.comp_def, hval] at hc
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hh; push Not at hh; exact hx (funext hh)
  have hci : Tendsto (fun m : ℕ => (μ / r) ^ m) atTop (𝓝 (Φ (vecMulVec v w) i / x i)) := by
    have := ((continuous_apply i).tendsto _).comp hc
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at this
    simpa [mul_div_cancel_right₀ _ hi] using this.div_const (x i)
  rcases Complex.norm_lt_one_or_eq_one_of_tendsto_pow hci with h1 | h1
  · rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, div_lt_one h.pos] at h1
  · exact absurd ((div_eq_one_iff_eq hr0).1 h1) hne

/-- **Strict dominance via `Module.End.HasEigenvalue`**: every complex eigenvalue of a primitive
matrix other than `r` has modulus strictly less than `r`. -/
theorem IsPrimitive.norm_lt_of_hasEigenvalue [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (toLin' (A.map ((↑) : ℝ → ℂ))) μ) (hne : μ ≠ r) :
    ‖μ‖ < r := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact hA.norm_lt h hx.2 (by simpa [toLin'_apply] using hx.apply_eq_smul) hne

/-- **Geometric simplicity as an eigenspace equality**: the `r`-eigenspace of `toLin' A` is
one-dimensional, spanned by `v`. -/
theorem IsPrimitive.eigenspace_eq_span [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) :
    Module.End.eigenspace (toLin' A) r = Submodule.span ℝ {v} := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton, toLin'_apply]
  refine ⟨fun hx => ⟨w ⬝ᵥ x, (hA.eq_smul_of_mulVec_eq h hx).symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [mulVec_smul, h.mulVec_eq, smul_comm]

/-- **Spectral contraction of the deflated matrix `A - r • v wᵀ`**: for a primitive matrix `A`,
the powers of `A - r • vecMulVec v w` grow strictly slower than `r ^ m`, bounded entrywise by
`C * θ ^ m` with `0 ≤ θ < r`. -/
theorem IsPrimitive.exists_sub_vecMulVec_pow_le [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) :
    ∃ C θ : ℝ, 0 ≤ θ ∧ θ < r ∧
      ∀ m i j, |((A - r • vecMulVec v w) ^ m) i j| ≤ C * θ ^ m := by
  obtain ⟨r₀, v₀, w₀, h₀, C₀, ρ, hρ0, hρ1, hest⟩ := hA.exists_isPerronTriple
  have hr : r = r₀ := h₀.eq_root h
  subst hr
  have hlim₀ : Tendsto (fun m : ℕ => (r ^ m)⁻¹ • A ^ m) atTop (𝓝 (vecMulVec v₀ w₀)) :=
    tendsto_of_abs_sub_le_geometric hρ0 hρ1 fun m i j => by
      simpa [vecMulVec_apply, inv_mul_eq_div] using hest m i j
  have hv := eq_smul_of_tendsto h₀.pos.ne' hlim₀ h.mulVec_eq
  have hw := eq_smul_of_tendsto_left h₀.pos.ne' hlim₀ h.vecMul_eq
  have h1 : (w ⬝ᵥ v₀) * (w₀ ⬝ᵥ v) = 1 := by
    have := h.dotProduct_eq
    rw [hv, hw, smul_dotProduct, dotProduct_smul, h₀.dotProduct_eq] at this
    simpa [mul_comm] using this
  have hP : vecMulVec v w = vecMulVec v₀ w₀ := by
    rw [hv, hw, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, h1, one_smul]
  refine ⟨max 1 C₀, ρ * r, mul_nonneg hρ0 h.pos.le, ?_, fun m i j => ?_⟩
  · calc ρ * r < 1 * r := mul_lt_mul_of_pos_right hρ1 h.pos
      _ = r := one_mul r
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [pow_zero, mul_one, Matrix.one_apply]
      split_ifs <;> simp
    · rw [h.sub_vecMulVec_pow (Nat.pos_of_ne_zero hm), hP, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, vecMulVec_apply]
      have hrm : 0 < r ^ m := pow_pos h.pos m
      have hest' := mul_le_mul_of_nonneg_right (hest m i j) hrm.le
      have hlhs : |(A ^ m) i j / r ^ m - v₀ i * w₀ j| * r ^ m =
          |(A ^ m) i j - r ^ m * (v₀ i * w₀ j)| := by
        calc |(A ^ m) i j / r ^ m - v₀ i * w₀ j| * r ^ m
            = |(A ^ m) i j / r ^ m - v₀ i * w₀ j| * |r ^ m| := by rw [abs_of_pos hrm]
          _ = |((A ^ m) i j / r ^ m - v₀ i * w₀ j) * r ^ m| := (abs_mul _ _).symm
          _ = |(A ^ m) i j - r ^ m * (v₀ i * w₀ j)| := by
              congr 1; rw [sub_mul, div_mul_cancel₀ _ hrm.ne']; ring
      rw [hlhs] at hest'
      calc |(A ^ m) i j - r ^ m * (v₀ i * w₀ j)|
          ≤ C₀ * ρ ^ m * r ^ m := hest'
        _ = C₀ * (ρ * r) ^ m := by rw [mul_pow, mul_assoc]
        _ ≤ max 1 C₀ * (ρ * r) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (mul_nonneg hρ0 h.pos.le) _)

theorem mem_spectrum_iff_exists_mulVec {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ ∃ x ≠ 0, M *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

omit [DecidableEq n] in
theorem IsPerronTriple.mulVec_ofReal (h : A.IsPerronTriple r v w) :
    A.map (↑) *ᵥ (fun i => (v i : ℂ)) = (r : ℂ) • fun i => (v i : ℂ) := by
  funext i
  have := congrArg (fun t : ℝ => (t : ℂ)) (congrFun h.mulVec_eq i)
  simpa [mulVec, dotProduct] using this

/-- **The Perron root is the spectral radius** (over `ℂ`) of a nonnegative matrix. -/
theorem IsPerronTriple.spectralRadius_eq (h : A.IsPerronTriple r v w) (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal r := by
  unfold spectralRadius
  rw [quasispectrum_eq_spectrum_union_zero]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rcases hμ with hμ | hμ
    · obtain ⟨x, hx, hxμ⟩ := mem_spectrum_iff_exists_mulVec.1 hμ
      rw [← eNorm_eq_nnNorm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h.norm_le hA hx hxμ)
    · rw [Set.mem_singleton_iff.1 hμ]; simp
  · have hmem : (r : ℂ) ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)) ∪ {0} :=
      Or.inl (mem_spectrum_iff_exists_mulVec.2 ⟨_, fun h0 => h.right_ne_zero
        (funext fun i => by simpa using congrFun h0 i), h.mulVec_ofReal⟩)
    refine le_iSup₂_of_le (r : ℂ) hmem ?_
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h.pos.le]

/-- **Algebraic simplicity from geometric simplicity**: if every eigenvector for `r` is a multiple
of `v`, then `r` is a simple root of the characteristic polynomial. -/
theorem IsPerronTriple.rootMultiplicity_charpoly_eq_one (h : A.IsPerronTriple r v w)
    (hsimple : ∀ x : n → ℝ, A *ᵥ x = r • x → x = (w ⬝ᵥ x) • v) :
    A.charpoly.rootMultiplicity r = 1 := by
  rw [← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq (toLin' A) r]
  have hv0 : v ≠ 0 := h.right_ne_zero
  have key : Module.End.maxGenEigenspace (toLin' A) r = Submodule.span ℝ {v} := by
    ext x
    rw [Module.End.mem_maxGenEigenspace, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      induction k generalizing x with
      | zero => exact ⟨0, by simpa using hk.symm⟩
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp] at hk
        obtain ⟨c, hc⟩ := ih _ hk
        have hc' : A *ᵥ x - r • x = c • v := by simpa [toLin'_apply] using hc.symm
        have hc0 : c = 0 := by
          have := congrArg (w ⬝ᵥ ·) hc'
          simp only [dotProduct_sub, dotProduct_mulVec, h.vecMul_eq, smul_dotProduct,
            dotProduct_smul, h.dotProduct_eq, sub_self, smul_eq_mul, mul_one] at this
          exact this.symm
        rw [hc0, zero_smul, sub_eq_zero] at hc'
        exact ⟨w ⬝ᵥ x, (hsimple x hc').symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨1, by simp [toLin'_apply, h.mulVec_eq]⟩
  rw [key, finrank_span_singleton hv0]

/-- **Algebraic simplicity**: the Perron root of a primitive matrix is a simple root of its
characteristic polynomial. -/
theorem IsPrimitive.rootMultiplicity_charpoly [Nonempty n] (hA : A.IsPrimitive)
    (h : A.IsPerronTriple r v w) : A.charpoly.rootMultiplicity r = 1 :=
  h.rootMultiplicity_charpoly_eq_one fun _ hx => hA.eq_smul_of_mulVec_eq h hx

end Primitive

/-! ### Irreducible matrices -/

section Irreducible

variable {r : ℝ} {v w : n → ℝ}

omit [Fintype n] in
theorem one_add_nonneg (hA : ∀ i j, 0 ≤ A i j) (i j : n) : 0 ≤ (1 + A) i j := by
  rw [Matrix.add_apply, Matrix.one_apply]
  exact add_nonneg (by split_ifs <;> norm_num) (hA i j)

/-- `(1 + A) ^ K` dominates `A ^ m` entrywise for `m ≤ K`, when `A ≥ 0`. -/
theorem pow_apply_le_one_add_pow (hA : ∀ i j, 0 ≤ A i j) {m K : ℕ} (hmK : m ≤ K) (i j : n) :
    (A ^ m) i j ≤ ((1 + A) ^ K) i j := by
  induction K generalizing m i j with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ K ih =>
    have hnn : ∀ i j, 0 ≤ ((1 + A) ^ K) i j := pow_apply_nonneg (one_add_nonneg hA) K
    have hsplit : ((1 + A) ^ (K + 1)) i j = ((1 + A) ^ K) i j + ((1 + A) ^ K * A) i j := by
      rw [pow_succ, mul_add, mul_one, Matrix.add_apply]
    have hprod : ∑ l, (A ^ K) i l * A l j ≤ ((1 + A) ^ K * A) i j := by
      rw [Matrix.mul_apply]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih le_rfl i l) (hA l j)
    have hprod0 : 0 ≤ ((1 + A) ^ K * A) i j :=
      sum_nonneg fun l _ => mul_nonneg (hnn i l) (hA l j)
    rw [hsplit]
    rcases Nat.lt_or_ge m (K + 1) with h | h
    · linarith [ih (Nat.lt_succ_iff.1 h) i j]
    · obtain rfl : m = K + 1 := by omega
      rw [pow_succ, Matrix.mul_apply]
      linarith [hnn i j]

/-- **An irreducible matrix plus the identity is primitive.** -/
theorem IsIrreducible.isPrimitive_one_add (hA : A.IsIrreducible) : (1 + A).IsPrimitive := by
  have hpos := (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA
  choose k hk hkpos using hpos
  set K := univ.sup fun p : n × n => k p.1 p.2
  refine ⟨one_add_nonneg hA.nonneg, K + 1, Nat.succ_pos _, fun i j => ?_⟩
  have hle : k i j ≤ K + 1 :=
    (le_sup (f := fun p : n × n => k p.1 p.2) (mem_univ (i, j))).trans (Nat.le_succ _)
  exact (hkpos i j).trans_le (pow_apply_le_one_add_pow hA.nonneg hle i j)

theorem IsPerronTriple.one_add (h : A.IsPerronTriple r v w) :
    (1 + A).IsPerronTriple (1 + r) v w :=
  ⟨by linarith [h.pos], h.right_pos, h.left_pos,
    by rw [add_mulVec, one_mulVec, h.mulVec_eq, add_smul, one_smul],
    by rw [vecMul_add, vecMul_one, h.vecMul_eq, add_smul, one_smul], h.dotProduct_eq⟩

/-- **The Perron–Frobenius theorem for irreducible matrices** (eigen-part): an irreducible
nonnegative matrix has a Perron triple. (The powers need not converge: the matrix may be
periodic.) -/
theorem IsIrreducible.exists_isPerronTriple [Nonempty n] (hA : A.IsIrreducible) :
    ∃ r v w, A.IsPerronTriple r v w := by
  obtain ⟨R, v, w, h, -⟩ := hA.isPrimitive_one_add.exists_isPerronTriple
  have hv : A *ᵥ v = (R - 1) • v := by
    have := h.mulVec_eq
    rw [add_mulVec, one_mulVec] at this
    rw [sub_smul, one_smul, ← this, add_sub_cancel_left]
  have hw : w ᵥ* A = (R - 1) • w := by
    have := h.vecMul_eq
    rw [vecMul_add, vecMul_one] at this
    rw [sub_smul, one_smul, ← this, add_sub_cancel_left]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hR0 : 0 ≤ R - 1 := by
    have := congrFun hv i₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_left (this ▸ mulVec_nonneg hA.nonneg (fun j => (h.right_pos j).le)
      i₀) (h.right_pos i₀)
  obtain ⟨k, hk, hkpos⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA i₀ i₀
  have hRk : 0 < (R - 1) ^ k * v i₀ := by
    have := congrFun (pow_mulVec_eq_of_mulVec_eq hv k) i₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    calc 0 < (A ^ k) i₀ i₀ * v i₀ := mul_pos hkpos (h.right_pos i₀)
      _ ≤ (A ^ k *ᵥ v) i₀ := single_le_sum (f := fun j => (A ^ k) i₀ j * v j)
          (fun j _ => mul_nonneg (pow_apply_nonneg hA.nonneg k i₀ j) (h.right_pos j).le)
          (mem_univ i₀)
  have hR : 0 < R - 1 := by
    rcases hR0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow hk.ne', zero_mul] at hRk; exact absurd hRk (lt_irrefl 0)
  exact ⟨R - 1, v, w, ⟨hR, h.right_pos, h.left_pos, hv, hw, h.dotProduct_eq⟩⟩

/-- **Geometric simplicity** of the Perron root of an irreducible matrix. -/
theorem IsIrreducible.eq_smul_of_mulVec_eq [Nonempty n] (hA : A.IsIrreducible)
    (h : A.IsPerronTriple r v w) {x : n → ℝ} (hx : A *ᵥ x = r • x) : x = (w ⬝ᵥ x) • v :=
  hA.isPrimitive_one_add.eq_smul_of_mulVec_eq h.one_add
    (by rw [add_mulVec, one_mulVec, hx, add_smul, one_smul])

/-- **Algebraic simplicity** of the Perron root of an irreducible matrix. -/
theorem IsIrreducible.rootMultiplicity_charpoly [Nonempty n] (hA : A.IsIrreducible)
    (h : A.IsPerronTriple r v w) : A.charpoly.rootMultiplicity r = 1 :=
  h.rootMultiplicity_charpoly_eq_one fun _ hx => hA.eq_smul_of_mulVec_eq h hx

end Irreducible

/-! ### Examples -/

namespace PerronFrobeniusExample

/-- **Non-vacuity**: the Fibonacci matrix is primitive (its square is positive). -/
theorem fib_isPrimitive : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsPrimitive :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, 2, two_pos, fun i j => by
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The swap matrix: irreducible, periodic. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap_sq : swap ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap, sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_pow_even (q : ℕ) : swap ^ (2 * q) = 1 := by rw [pow_mul, swap_sq, one_pow]

theorem swap_pow_odd (q : ℕ) : swap ^ (2 * q + 1) = swap := by
  rw [pow_succ, swap_pow_even, one_mul]

theorem swap_isIrreducible : swap.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos fun i j => by fin_cases i <;> fin_cases j <;> simp [swap]]
  intro i j
  by_cases h : i = j
  · exact ⟨2, two_pos, by rw [swap_sq, h]; simp⟩
  · exact ⟨1, one_pos, by fin_cases i <;> fin_cases j <;> simp [swap] at h ⊢⟩

theorem swap_isPerronTriple : swap.IsPerronTriple 1 ![1, 1] ![1 / 2, 1 / 2] := by
  refine ⟨one_pos, fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [swap, vecMul, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- **Negative test for strict dominance**: the irreducible swap matrix has the eigenvalue `-1`,
of the same modulus as its Perron root `1`. So `IsPrimitive.norm_lt` fails for irreducible
matrices. -/
theorem swap_eigenvalue_neg_one :
    swap.map ((↑) : ℝ → ℂ) *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1] ∧ ‖(-1 : ℂ)‖ = 1 := by
  refine ⟨?_, by simp⟩
  ext i; fin_cases i <;> simp [swap, mulVec, dotProduct, Fin.sum_univ_two]

theorem swap_not_isPrimitive : ¬ swap.IsPrimitive := by
  rintro ⟨-, k, -, hk⟩
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
  · have := hk 0 1; rw [swap_pow_even] at this; simp at this
  · have := hk 0 0; rw [swap_pow_odd] at this; simp [swap] at this

/-- **Negative test for convergence**: the powers of the swap matrix do not converge. -/
theorem swap_not_tendsto (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ Tendsto (fun m : ℕ => swap ^ m) atTop (𝓝 L) := by
  intro h
  have h00 : Tendsto (fun m : ℕ => (swap ^ m) 0 0) atTop (𝓝 (L 0 0)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h 0) 0
  have he : Tendsto (fun q : ℕ => (swap ^ (2 * q)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp (tendsto_atTop_mono (fun q => by simp only [id]; omega) tendsto_id)
  have ho : Tendsto (fun q : ℕ => (swap ^ (2 * q + 1)) 0 0) atTop (𝓝 (L 0 0)) :=
    h00.comp (tendsto_atTop_mono (fun q => by simp only [id]; omega) tendsto_id)
  simp only [swap_pow_even, swap_pow_odd] at he ho
  have h1 := tendsto_nhds_unique tendsto_const_nhds he
  have h2 := tendsto_nhds_unique tendsto_const_nhds ho
  simp [swap] at h1 h2
  linarith

end PerronFrobeniusExample

end Matrix

#print axioms Matrix.IsPrimitive.exists_perron
#print axioms Matrix.IsPrimitive.tendsto_pow
#print axioms Matrix.IsPerronTriple.hasEigenvalue
#print axioms Matrix.IsPrimitive.norm_lt_of_hasEigenvalue
#print axioms Matrix.IsPrimitive.eigenspace_eq_span
#print axioms Matrix.IsPrimitive.rootMultiplicity_charpoly
#print axioms Matrix.IsPrimitive.exists_sub_vecMulVec_pow_le
#print axioms Matrix.IsIrreducible.exists_isPerronTriple
