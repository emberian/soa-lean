import Mathlib

/-!
# The cubic learning loop of *The Autodidactic Universe* leaves the Lie algebra `so(N)`

Section 3.2 of *The Autodidactic Universe* describes a recurrent network with three layers
`(aₙ, bₙ, cₙ)` and three weight matrices `(Aₙ, Bₙ, Cₙ)`: "these form or generate a group, which
we will take to be SO(N). We choose to represent them by their Lie algebra generators
`Lⁱₙ = (Aₙ, Bₙ, Cₙ)`, which are antisymmetric matrices. At each time n we carry out the following
update rules:

  `Aₙ₊₁ = [Bₙ, Cₙ] + bₙᵀ aₙ` and cyclic,   (79)
  `bₙ₊₁ = e^{Aₙ} ∘ aₙ` and cyclic."        (80)

The term `bₙᵀ aₙ` is either the outer product `bₙ aₙᵀ` (a matrix, as Eq. (79) needs to type
check against `Aₙ₊₁`) or the scalar `bₙ · aₙ` times the identity. We check whether the update
keeps the weights antisymmetric, as "represent them by their Lie algebra generators" requires.

## Main results

* `transpose_commutator_of_skew`: the commutator of antisymmetric matrices is antisymmetric
  (the `[Bₙ, Cₙ]` part of Eq. (79) is fine).
* `loopUpdate_skew_iff`: with the outer-product reading, `Aₙ₊₁` is antisymmetric **iff**
  `bₙ = 0` or `aₙ = 0`.
* `loopUpdateScalar_skew_iff`: with the scalar reading, `Aₙ₊₁` is antisymmetric iff
  `bₙ · aₙ = 0`.

So under either reading, Eq. (79) takes the weights out of `so(N)` for generic layer states.
(Consequently `e^{Aₙ₊₁}` in Eq. (80) need not be a rotation; that consequence is not formalised
here.) The term `bₙᵀ aₙ` is read as the outer product because the paper writes `v_aᵀ h_b` for an
outer product in Eq. (17), and as a scalar because it writes `bᵀ e^{A} a` for a scalar in
Eq. (82); the orientation `aₙ bₙᵀ` gives the same criterion. The update rule as printed does not
implement the stated SO(N) architecture; some antisymmetrisation (e.g. `bₙ aₙᵀ - aₙ bₙᵀ`) is
needed.

## Fidelity

* **Source claim** (quoted above): weights are antisymmetric generators, updated by Eq. (79).
* **Proved**: Eq. (79) preserves antisymmetry exactly in the degenerate cases above.
* **Non-vacuity / negative test**: `loopUpdate_skew_iff` has both directions; the degenerate
  case `a = 0` does stay in `so(N)` (so the claim is not refuted by a typing accident), and any
  nonzero `a, b` leave it.
* This finding was not among the claims relayed to us; it was found while checking Eqs. (79)–(82).

## Bibliography

* S. Alexander, W. J. Cunningham, J. Lanier, L. Smolin, S. Stanojevic, M. W. Toomey,
  D. Wecker, *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §3.2, Eqs. (77)–(83).
-/

open Matrix

namespace SOA.Papers.Autodidactic

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [CharZero K]

omit [DecidableEq n] [CharZero K] in
/-- The commutator of antisymmetric matrices is antisymmetric. -/
theorem transpose_commutator_of_skew {B C : Matrix n n K} (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    (B * C - C * B)ᵀ = -(B * C - C * B) := by
  rw [transpose_sub, transpose_mul, transpose_mul, hB, hC]
  simp only [neg_mul_neg]
  abel

/-- The update `Aₙ₊₁ = [Bₙ, Cₙ] + bₙ aₙᵀ` of Eq. (79), outer-product reading. -/
def loopUpdate (B C : Matrix n n K) (a b : n → K) : Matrix n n K :=
  B * C - C * B + vecMulVec b a

/-- The update `Aₙ₊₁ = [Bₙ, Cₙ] + (bₙ · aₙ) I` of Eq. (79), scalar reading. -/
def loopUpdateScalar (B C : Matrix n n K) (a b : n → K) : Matrix n n K :=
  B * C - C * B + (b ⬝ᵥ a) • (1 : Matrix n n K)

omit [Fintype n] [DecidableEq n] in
/-- A rank-one matrix `b aᵀ` is antisymmetric only if it is zero. -/
theorem vecMulVec_skew_iff (a b : n → K) :
    (vecMulVec b a)ᵀ = -vecMulVec b a ↔ b = 0 ∨ a = 0 := by
  constructor
  · intro h
    have hij : ∀ i j, a i * b j = -(b i * a j) := fun i j => by
      have := congrFun (congrFun h i) j
      simp only [vecMulVec_apply, transpose_apply, Matrix.neg_apply] at this
      linear_combination this
    by_contra hne
    push Not at hne
    obtain ⟨hb, ha⟩ := hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have hdiag : a j = 0 := by
      have h2 : (2 : K) * (a j * b j) = 0 := by linear_combination hij j j
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h two_ne_zero
      · exact (mul_eq_zero.1 h).resolve_right hj
    have : a i * b j = 0 := by rw [hij i j, hdiag, mul_zero, neg_zero]
    exact hi ((mul_eq_zero.1 this).resolve_right hj)
  · rintro (rfl | rfl) <;> ext i j <;> simp

omit [DecidableEq n] in
/-- **Eq. (79) leaves `so(N)`** (outer-product reading): for antisymmetric `Bₙ, Cₙ`, the update
`Aₙ₊₁` is antisymmetric if and only if `bₙ = 0` or `aₙ = 0`. -/
theorem loopUpdate_skew_iff {B C : Matrix n n K} (hB : Bᵀ = -B) (hC : Cᵀ = -C) (a b : n → K) :
    (loopUpdate B C a b)ᵀ = -loopUpdate B C a b ↔ b = 0 ∨ a = 0 := by
  rw [← vecMulVec_skew_iff, loopUpdate, transpose_add, transpose_commutator_of_skew hB hC, neg_add]
  exact add_right_inj _

/-- **Eq. (79) leaves `so(N)`** (scalar reading): for antisymmetric `Bₙ, Cₙ` and `N ≥ 1`, the
update `Aₙ₊₁` is antisymmetric if and only if `bₙ · aₙ = 0`. -/
theorem loopUpdateScalar_skew_iff [Nonempty n] {B C : Matrix n n K} (hB : Bᵀ = -B)
    (hC : Cᵀ = -C) (a b : n → K) :
    (loopUpdateScalar B C a b)ᵀ = -loopUpdateScalar B C a b ↔ b ⬝ᵥ a = 0 := by
  rw [loopUpdateScalar, transpose_add, transpose_commutator_of_skew hB hC, neg_add,
    add_right_inj, transpose_smul, transpose_one]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have := congrFun (congrFun h i) i
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.neg_apply] at this
    have h2 : (2 : K) * (b ⬝ᵥ a) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · intro h; simp [h]

end SOA.Papers.Autodidactic
