import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The learning dynamics of *The Autodidactic Universe*: a conserved leaf, not a funnel onto the
orthogonal group; and a cubic loop that leaves `so(N)`

## Part I: the continuous RBM flow (§2.3.1)

Section 2.3.1 of Alexander, Cunningham, Lanier, Smolin et al. writes a continuous-variable
restricted Boltzmann machine as a flow of a visible vector `v` and a weight matrix `W`
(biases set to zero, Eqs. (16)–(17)):

  `v̇ = (Wᵀ W - I) v`,  `Ẇ = -(α/2) (v̇ hᵀ + v ḣᵀ) = -(α/2) d/dt (v hᵀ)`,  with `h = W v`,

and claims (after Eq. (19)): "starting with a general W and v, we get a trajectory through the
space of possible 'laws' that settles down when it runs into an orthogonal W. As these are
unitary, we have a system that converges to a real version of quantum mechanics."

We model the flow on a real Hilbert space `E` (the paper's `ℝᴺ`), with `Wᵀ` the adjoint and
`v hᵀ` the rank-one operator `x ↦ ⟪h, x⟫ v` (Mathlib's `rankOne`), and `β = α/2`.

* `IsRBMFlow`: a trajectory satisfying Eqs. (16) and (17), the latter in the product-rule form
  the paper writes, `Ẇ = -β (v̇ hᵀ + v ḣᵀ)` with `ḣ = Ẇ v + W v̇`.
* `IsRBMFlow.leafInvariant_eq`: **Eq. (17) is a total time derivative**, so the operator
  `C = W + β · v (W v)ᵀ` is conserved: the flow is confined to the leaves of an operator-valued
  invariant (`N²` conservation laws on an `N + N²`-dimensional phase space).
* `IsRBMFlow.tendsto_of_norm_lt_one`: if `β ≥ 0` and `‖C‖ < 1`, every trajectory has
  `‖v t‖ ≤ exp (-(1 - ‖C‖²) t) ‖v 0‖` and `W t → C`, an operator at distance `≥ 1 - ‖C‖` from
  every isometry.
* `exists_isRBMFlow`: **existence.** In finite dimension, for `β ≥ 0` and every initial datum
  with `‖C‖ ≤ 1`, a trajectory exists on `[0, ∞)`. On a leaf the flow is an ODE in `v` alone,
  `v̇ = leafField β C v` (`leafW`, `leafF` solve the leaf equation for `W` and `W v`); dissipation
  `⟪v, v̇⟫ ≤ (‖C‖² - 1) ‖v‖²` (`inner_leafField_le`) keeps `‖v‖ ≤ ‖v₀‖`, so cutting the field off
  outside a ball changes nothing and Picard–Lindelöf applies on every `[-(n+1), n+1]`
  (`exists_forall_hasDerivAt_of_lipschitzWith`, glued by `ODE_solution_unique_of_mem_Icc`).
* `exists_isRBMFlow_tendsto_not_isometry`: **the convergence claim fails on a nonempty open set,
  unconditionally**: from every point of the open set `‖C‖ < 1`
  (`isOpen_leafInvariant_norm_lt_one`, containing every `(v, 0)`) a trajectory exists, and it
  converges to a non-orthogonal `W`.
* `isRBMFlow_const_of_isometry` (Eq. (18) is right: orthogonal `W` are fixed points) and
  `isRBMFlow_const_zero` (but so is every `(0, W)`); `isRBMFlow_decay`: an explicit trajectory.

## Part II: the cubic learning loop (§3.2)

Section 3.2 describes a recurrent network with layers `(aₙ, bₙ, cₙ)` and weights
`(Aₙ, Bₙ, Cₙ)`: "these form or generate a group, which we will take to be SO(N). We choose to
represent them by their Lie algebra generators `Lⁱₙ = (Aₙ, Bₙ, Cₙ)`, which are antisymmetric
matrices. At each time n we carry out the following update rules:
`Aₙ₊₁ = [Bₙ, Cₙ] + bₙᵀ aₙ` and cyclic, (79) `bₙ₊₁ = e^{Aₙ} ∘ aₙ` and cyclic." (80)

* `loopUpdate_skew_iff`: reading `bₙᵀ aₙ` as the outer product `bₙ aₙᵀ`, `Aₙ₊₁` is antisymmetric
  **iff** `bₙ = 0` or `aₙ = 0`; `loopUpdateScalar_skew_iff`: reading it as the scalar `bₙ · aₙ`
  (times `I`), iff `bₙ · aₙ = 0`. Under either reading Eq. (79) leaves `so(N)` for generic layer
  states. Both readings are the paper's own notation (outer product `v_aᵀ h_b` in Eq. (17),
  scalar `bᵀ e^{A} a` in Eq. (82)); `aₙ bₙᵀ` gives the same criterion. The `[Bₙ, Cₙ]` part is
  fine (`transpose_commutator_of_skew`); the printed rule needs an antisymmetrised source term
  (e.g. `bₙ aₙᵀ - aₙ bₙᵀ`) to implement the stated SO(N) architecture. That `e^{Aₙ₊₁}` then fails
  to be a rotation is not formalised.

## Fidelity

* **Verdict on the claim relayed to us** ("Eq. 17 is a total time derivative, making the
  dynamics a conserved foliation rather than a funnel onto O(N), so the convergence claim fails
  as written"): the paper writes Eq. (17) as `-(α/2) d/dt (v_aᵀ h_b)`, an outer product, and the
  conservation law is `IsRBMFlow.leafInvariant_eq`. The failure of the convergence claim is now a
  theorem with no assumed trajectories: `exists_isRBMFlow_tendsto_not_isometry`. "Rather than a
  funnel" is wrong in detail: inside a leaf with `‖C‖ < 1` the flow *is* a funnel (exponential
  contraction of `v`), onto the single point `(0, C)`, and `C` is not orthogonal.
* **Assumed**: `β ≥ 0` (the learning rate `α` is positive); finite dimension for existence
  (the paper's `ℝᴺ`; used to get Lipschitz bounds on balls from smoothness). Existence for
  `‖C‖ > 1` is not proved (it holds, since `‖v‖` grows at most exponentially, but is not needed).
* **Index convention**: the paper's indices are not consistent (`h_b = W_ba v_a` in Eq. (8), the
  update `v_a h_b` in Eq. (17)); we read Eq. (17) literally as `Ẇ = -β d/dt (v hᵀ)`. Under the
  transposed reading the invariant is `W + β (W v) vᵀ`, whose value at `v` is `(1 + β‖v‖²) W v`,
  so the decay and the non-orthogonal limit go through; that variant is not formalised.
* **Negative tests**: `isRBMFlow_const_of_isometry` (Eq. (18) is true, so the failure is in the
  convergence claim); `loopUpdate_skew_iff` has both directions (`a = 0` does stay in `so(N)`).
* **Non-vacuity**: `isRBMFlow_decay` meets every hypothesis of `tendsto_of_norm_lt_one` with
  `C = 0`; `exists_isRBMFlow` applies at every point of the open set.

## Bibliography

* S. Alexander, W. J. Cunningham, J. Lanier, L. Smolin, S. Stanojevic, M. W. Toomey,
  D. Wecker, *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §2.3.1 (Eqs. (7)–(32)),
  §3.2 (Eqs. (77)–(83)).
-/

open Filter Topology Set InnerProductSpace ContinuousLinearMap Metric
open scoped NNReal

namespace SOA.Papers.Autodidactic

/-! ## Global solutions of bounded Lipschitz autonomous ODEs -/

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- An autonomous ODE with a globally Lipschitz, bounded vector field has a solution through
every point, defined on all of `ℝ` (Picard–Lindelöf on `[-(n+1), n+1]` for every `n`, glued by
uniqueness). -/
theorem exists_forall_hasDerivAt_of_lipschitzWith [CompleteSpace E] {h : E → E} {K M : ℝ≥0}
    (hl : LipschitzWith K h) (hb : ∀ x, ‖h x‖ ≤ M) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (h (x t)) t := by
  have hmem : ∀ n : ℕ, (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun n =>
    ⟨by linarith, by linarith⟩
  have hPL : ∀ n : ℕ, IsPicardLindelof (fun _ => h) (⟨0, hmem n⟩ : Icc (-((n : ℝ) + 1)) (n + 1))
      x₀ (M * (n + 1)) 0 M K := fun n =>
    { lipschitzOnWith := fun _ _ => hl.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hb x
      mul_max_le := by
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
          NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self, le_refl] }
  choose α hα0 hα using fun n => (hPL n).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hderiv : ∀ n : ℕ, ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1),
      HasDerivAt (α n) (h (α n t)) t := fun n t ht =>
    (hα n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont : ∀ n : ℕ, ContinuousOn (α n) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :=
    fun n t ht => (hα n t ht).continuousWithinAt
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => h) (s := fun _ => univ) (K := K)
      (fun _ _ => hl.lipschitzOnWith) (t₀ := 0) ⟨by linarith, by linarith⟩ (hcont n)
      (fun t ht => hderiv n t ht) (fun _ _ => trivial)
      ((hcont m).mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun t ht => hderiv m t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun _ _ => trivial)
      (by rw [hα0, hα0])
  set x : ℝ → E := fun t => α ⌈|t|⌉₊ t
  have hself : ∀ s : ℝ, s ∈ Icc (-((⌈|s|⌉₊ : ℝ) + 1)) ((⌈|s|⌉₊ : ℝ) + 1) := fun s => by
    have h1 := Nat.le_ceil |s|
    constructor <;> linarith [neg_abs_le s, le_abs_self s]
  have key : ∀ n : ℕ, ∀ s ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), x s = α n s := by
    intro n s hs
    rcases le_total n ⌈|s|⌉₊ with h1 | h1
    · exact (hagree n _ h1 hs).symm
    · exact hagree _ n h1 (hself s)
  refine ⟨x, by rw [key 0 0 (hmem 0), hα0], fun t => ?_⟩
  set N := ⌈|t|⌉₊
  have htN : t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1) := by
    have h1 := Nat.le_ceil |t|
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  have heq : x =ᶠ[𝓝 t] α N := by
    filter_upwards [Ioo_mem_nhds htN.1 htN.2] with s hs using key N s (Ioo_subset_Icc_self hs)
  rw [key N t (Ioo_subset_Icc_self htN)]
  exact (hderiv N t htN).congr_of_eventuallyEq heq

/-! ### A Lipschitz cut-off -/

/-- The cut-off `1` on `‖x‖ ≤ R`, `0` on `‖x‖ ≥ 2R`, linear in `‖x‖` in between. -/
noncomputable def cutoff (R : ℝ) (x : E) : ℝ := max 0 (min 1 (2 - ‖x‖ / R))

omit [NormedSpace ℝ E] in
theorem cutoff_nonneg (R : ℝ) (x : E) : 0 ≤ cutoff R x := le_max_left _ _

omit [NormedSpace ℝ E] in
theorem cutoff_le_one (R : ℝ) (x : E) : cutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [NormedSpace ℝ E] in
theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  have : 1 ≤ 2 - ‖x‖ / R := by
    have : ‖x‖ / R ≤ 1 := (div_le_one hR).2 hx
    linarith
  simp [cutoff, min_eq_left this]

omit [NormedSpace ℝ E] in
theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  have : 2 - ‖x‖ / R ≤ 0 := by
    have : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).2 (by linarith)
    linarith
  simp [cutoff, (min_le_right _ _).trans this]

omit [NormedSpace ℝ E] in
theorem abs_cutoff_sub_le {R : ℝ} (hR : 0 < R) (x y : E) :
    |cutoff R x - cutoff R y| ≤ ‖x - y‖ / R := by
  unfold cutoff
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm 1, min_comm 1]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le ?_ (by positivity)
  rw [show 2 - ‖x‖ / R - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R by ring, abs_div, abs_of_pos hR]
  gcongr
  rw [abs_sub_comm]
  exact abs_norm_sub_norm_le x y

/-- Cutting a field that is Lipschitz and bounded on `closedBall 0 (2R)` off outside that ball
gives a globally Lipschitz, bounded field. -/
theorem lipschitzWith_cutoff_smul {g : E → E} {R : ℝ} (hR : 0 < R) {Kg : ℝ≥0} {M : ℝ}
    (hM : 0 ≤ M) (hg : LipschitzOnWith Kg g (closedBall 0 (2 * R)))
    (hgb : ∀ x ∈ closedBall (0 : E) (2 * R), ‖g x‖ ≤ M) :
    LipschitzWith (Kg + ⟨M / R, by positivity⟩) (fun x => cutoff R x • g x) ∧
      ∀ x, ‖cutoff R x • g x‖ ≤ M := by
  have hbound : ∀ x, ‖cutoff R x • g x‖ ≤ M := by
    intro x
    by_cases hx : x ∈ closedBall (0 : E) (2 * R)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg R x)]
      calc cutoff R x * ‖g x‖ ≤ 1 * M :=
            mul_le_mul (cutoff_le_one R x) (hgb x hx) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [cutoff_eq_zero hR hx.le, zero_smul, norm_zero]; exact hM
  -- the cross term, when one point is outside the ball
  have hout : ∀ x y : E, x ∈ closedBall (0 : E) (2 * R) → y ∉ closedBall (0 : E) (2 * R) →
      ‖cutoff R x • g x - cutoff R y • g y‖ ≤ (Kg + M / R) * ‖x - y‖ := by
    intro x y hx hy
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    rw [cutoff_eq_zero hR hy.le, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
    have hc := abs_cutoff_sub_le hR x y
    rw [cutoff_eq_zero hR hy.le, sub_zero] at hc
    calc |cutoff R x| * ‖g x‖ ≤ (‖x - y‖ / R) * M :=
          mul_le_mul hc (hgb x hx) (norm_nonneg _) (by positivity)
      _ = M / R * ‖x - y‖ := by ring
      _ ≤ (Kg + M / R) * ‖x - y‖ := by
          gcongr; exact le_add_of_nonneg_left Kg.2
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, hbound⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx : x ∈ closedBall (0 : E) (2 * R) <;> by_cases hy : y ∈ closedBall (0 : E) (2 * R)
  · have hgxy : ‖g x - g y‖ ≤ Kg * ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hg.dist_le_mul x hx y hy
    have hsplit : cutoff R x • g x - cutoff R y • g y =
        cutoff R x • (g x - g y) + (cutoff R x - cutoff R y) • g y := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg R x)]
    have h1 : cutoff R x * ‖g x - g y‖ ≤ Kg * ‖x - y‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one R x)).trans hgxy
    have h2 : |cutoff R x - cutoff R y| * ‖g y‖ ≤ ‖x - y‖ / R * M :=
      mul_le_mul (abs_cutoff_sub_le hR x y) (hgb y hy) (norm_nonneg _) (by positivity)
    calc cutoff R x * ‖g x - g y‖ + |cutoff R x - cutoff R y| * ‖g y‖
        ≤ Kg * ‖x - y‖ + ‖x - y‖ / R * M := add_le_add h1 h2
      _ = (Kg + M / R) * ‖x - y‖ := by ring
  · exact hout x y hx hy
  · rw [norm_sub_rev, norm_sub_rev x]; exact hout y x hy hx
  · rw [mem_closedBall, dist_zero_right, not_le] at hx hy
    rw [cutoff_eq_zero hR hx.le, cutoff_eq_zero hR hy.le, zero_smul, zero_smul, sub_zero,
      norm_zero]
    positivity


end ODE

/-! ## Part I. The RBM flow -/

section RBM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

/-- A trajectory of the paper's continuous RBM learning flow with biases zero, Eqs. (16)–(17):
`v̇ = (Wᵀ W - I) v` and `Ẇ = -β (v̇ hᵀ + v ḣᵀ)` with `h = W v`, `ḣ = Ẇ v + W v̇`, and
`v hᵀ = rankOne ℝ v h`. `β` is the paper's `α / 2`. -/
structure IsRBMFlow (β : ℝ) (v : ℝ → E) (W : ℝ → E →L[ℝ] E) (v' : ℝ → E)
    (W' : ℝ → E →L[ℝ] E) : Prop where
  hasDerivAt_v : ∀ t, 0 ≤ t → HasDerivAt v (v' t) t
  hasDerivAt_W : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t
  eq16 : ∀ t, 0 ≤ t → v' t = adjoint (W t) (W t (v t)) - v t
  eq17 : ∀ t, 0 ≤ t →
    W' t = -β • (rankOne ℝ (v' t) (W t (v t)) + rankOne ℝ (v t) (W' t (v t) + W t (v' t)))

/-- The conserved operator `C = W + β · v (W v)ᵀ` (Eq. (17) integrated). -/
noncomputable def leafInvariant (β : ℝ) (v : E) (W : E →L[ℝ] E) : E →L[ℝ] E :=
  W + β • rankOne ℝ v (W v)

omit [CompleteSpace E] in
theorem leafInvariant_zero_right (β : ℝ) (v : E) : leafInvariant β v 0 = 0 := by
  simp [leafInvariant]

omit [CompleteSpace E] in
theorem inner_leafInvariant_apply (β : ℝ) (v : E) (W : E →L[ℝ] E) (x y : E) :
    inner ℝ y (leafInvariant β v W x) = inner ℝ y (W x) + β * (inner ℝ (W v) x * inner ℝ y v) := by
  simp [leafInvariant, inner_add_right, inner_smul_right]

namespace IsRBMFlow

variable {β : ℝ} {v : ℝ → E} {W : ℝ → E →L[ℝ] E} {v' : ℝ → E} {W' : ℝ → E →L[ℝ] E}

theorem continuousOn_v (hf : IsRBMFlow β v W v' W') : ContinuousOn v (Ici 0) :=
  fun t ht => (hf.hasDerivAt_v t ht).continuousAt.continuousWithinAt

/-- **Eq. (17) is a total time derivative.** The operator `W + β · v (W v)ᵀ` is constant along
every trajectory. -/
theorem leafInvariant_eq (hf : IsRBMFlow β v W v' W') {t : ℝ} (ht : 0 ≤ t) :
    leafInvariant β (v t) (W t) = leafInvariant β (v 0) (W 0) := by
  ext x
  refine ext_inner_left ℝ fun y => ?_
  set f : ℝ → ℝ := fun s => inner ℝ y (leafInvariant β (v s) (W s) x) with hfdef
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt f 0 s := by
    intro s hs
    have hW := hf.hasDerivAt_W s hs
    have hv := hf.hasDerivAt_v s hs
    have hWx : HasDerivAt (fun r => W r x) (W' s x) s := by
      simpa using hW.clm_apply (hasDerivAt_const s x)
    have hF : HasDerivAt (fun r => W r (v r)) (W' s (v s) + W s (v' s)) s := hW.clm_apply hv
    have h1 : HasDerivAt (fun r => inner ℝ y (W r x)) (inner ℝ y (W' s x)) s :=
      (hasDerivAt_const s y).inner ℝ hWx |>.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r => inner ℝ (W r (v r)) x)
        (inner ℝ (W' s (v s) + W s (v' s)) x) s :=
      hF.inner ℝ (hasDerivAt_const s x) |>.congr_deriv (by simp)
    have h3 : HasDerivAt (fun r => inner ℝ y (v r)) (inner ℝ y (v' s)) s :=
      (hasDerivAt_const s y).inner ℝ hv |>.congr_deriv (by simp)
    have h := h1.add ((h2.mul h3).const_mul β)
    have hfeq : f = fun r => inner ℝ y (W r x) +
        β * (inner ℝ (W r (v r)) x * inner ℝ y (v r)) := by
      funext r; exact inner_leafInvariant_apply β (v r) (W r) x y
    rw [hfeq]
    convert h using 1
    have e17 := congrArg (fun A : E →L[ℝ] E => inner ℝ y (A x)) (hf.eq17 s hs)
    simp only [smul_apply, add_apply, rankOne_apply,
      inner_smul_right, inner_add_right, inner_add_left] at e17
    simp only [inner_add_left]
    rw [e17]; ring
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hderiv s hs.1).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simpa [hfdef] using this

end IsRBMFlow

omit [CompleteSpace E] in
/-- `‖W v‖ ≤ ‖C v‖` for the conserved operator `C = W + β · v (W v)ᵀ`, when `β ≥ 0`. -/
theorem norm_apply_le_norm_leafInvariant_apply {β : ℝ} (hβ : 0 ≤ β) (v : E) (W : E →L[ℝ] E) :
    ‖W v‖ ≤ ‖leafInvariant β v W v‖ := by
  set F := W v
  set s := inner ℝ F v
  have hC : leafInvariant β v W v = F + (β * s) • v := by
    simp [leafInvariant, F, s, smul_smul, real_inner_comm]
  have key : ‖F‖ ^ 2 ≤ ‖leafInvariant β v W v‖ ^ 2 := by
    rw [hC, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : 0 ≤ 2 * (β * s * s) + (β * s) ^ 2 * ‖v‖ ^ 2 := by
      have : 0 ≤ β * s * s := by rw [mul_assoc]; exact mul_nonneg hβ (mul_self_nonneg s)
      positivity
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

omit [CompleteSpace E] in
/-- An operator of norm `< 1` is at distance at least `1 - ‖C‖` from every isometry. -/
theorem one_sub_norm_le_norm_sub_isometry [Nontrivial E] (C U : E →L[ℝ] E)
    (hU : ∀ x, ‖U x‖ = ‖x‖) : 1 - ‖C‖ ≤ ‖C - U‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖x‖ - ‖C‖ * ‖x‖ ≤ ‖C - U‖ * ‖x‖ := by
    have hUx : ‖U x‖ - ‖C x‖ ≤ ‖(C - U) x‖ := by
      rw [sub_apply, norm_sub_rev]
      exact norm_sub_norm_le _ _
    rw [hU] at hUx
    linarith [C.le_opNorm x, (C - U).le_opNorm x]
  nlinarith

namespace IsRBMFlow

variable {β : ℝ} {v : ℝ → E} {W : ℝ → E →L[ℝ] E} {v' : ℝ → E} {W' : ℝ → E →L[ℝ] E}

/-- `d/dt ‖v‖² = 2 (‖W v‖² - ‖v‖²)` along the flow (Eq. (16)). -/
theorem hasDerivAt_norm_sq (hf : IsRBMFlow β v W v' W') {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * (‖W t (v t)‖ ^ 2 - ‖v t‖ ^ 2)) t := by
  have h := (hf.hasDerivAt_v t ht).norm_sq
  convert h using 1
  rw [hf.eq16 t ht, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **The convergence claim fails on an open set.** If `β ≥ 0` and the conserved operator
`C = W + β · v (W v)ᵀ` has norm `< 1`, then `v` decays exponentially and `W t → C`, an operator
at distance at least `1 - ‖C‖ > 0` from every isometry (orthogonal matrix). -/
theorem tendsto_of_norm_lt_one [Nontrivial E] (hf : IsRBMFlow β v W v' W') (hβ : 0 ≤ β)
    (hC : ‖leafInvariant β (v 0) (W 0)‖ < 1) :
    (∀ t, 0 ≤ t → ‖v t‖ ≤ Real.exp (-(1 - ‖leafInvariant β (v 0) (W 0)‖ ^ 2) * t) * ‖v 0‖) ∧
      Tendsto W atTop (𝓝 (leafInvariant β (v 0) (W 0))) ∧
      ∀ U : E →L[ℝ] E, (∀ x, ‖U x‖ = ‖x‖) → 1 - ‖leafInvariant β (v 0) (W 0)‖ ≤
        ‖leafInvariant β (v 0) (W 0) - U‖ := by
  set C := leafInvariant β (v 0) (W 0) with hCdef
  set c := ‖C‖
  set k := 1 - c ^ 2 with hk
  have hc0 : 0 ≤ c := norm_nonneg _
  have hkpos : 0 < k := by nlinarith
  -- `‖W t (v t)‖ ≤ c ‖v t‖`
  have hFle : ∀ t, 0 ≤ t → ‖W t (v t)‖ ≤ c * ‖v t‖ := by
    intro t ht
    calc ‖W t (v t)‖ ≤ ‖leafInvariant β (v t) (W t) (v t)‖ :=
          norm_apply_le_norm_leafInvariant_apply hβ _ _
      _ = ‖C (v t)‖ := by rw [hf.leafInvariant_eq ht]
      _ ≤ c * ‖v t‖ := C.le_opNorm _
  -- Grönwall: `exp (2 k t) ‖v t‖²` is antitone on `[0, ∞)`.
  set g : ℝ → ℝ := fun s => Real.exp (2 * k * s) * ‖v s‖ ^ 2 with hgdef
  have hg' : ∀ t, 0 ≤ t → HasDerivAt g (Real.exp (2 * k * t) *
      (2 * k * ‖v t‖ ^ 2 + 2 * (‖W t (v t)‖ ^ 2 - ‖v t‖ ^ 2))) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (2 * k * s)) (Real.exp (2 * k * t) * (2 * k)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * k)).exp
    convert he.mul (hf.hasDerivAt_norm_sq ht) using 1
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hg' t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hg' t (le_of_lt ht)).deriv]
      have hF := hFle t (le_of_lt ht)
      have hsq : ‖W t (v t)‖ ^ 2 ≤ c ^ 2 * ‖v t‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
      have : 2 * k * ‖v t‖ ^ 2 + 2 * (‖W t (v t)‖ ^ 2 - ‖v t‖ ^ 2) ≤ 0 := by
        rw [hk]; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this
  have hsq : ∀ t, 0 ≤ t → ‖v t‖ ^ 2 ≤ Real.exp (-(2 * k) * t) * ‖v 0‖ ^ 2 := by
    intro t ht
    have h := hanti (mem_Ici.2 le_rfl) ht ht
    simp only [hgdef, mul_zero, Real.exp_zero, one_mul] at h
    have he : Real.exp (-(2 * k) * t) * Real.exp (2 * k * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖v t‖ ^ 2 = Real.exp (-(2 * k) * t) * (Real.exp (2 * k * t) * ‖v t‖ ^ 2) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (-(2 * k) * t) * ‖v 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hdecay : ∀ t, 0 ≤ t → ‖v t‖ ≤ Real.exp (-k * t) * ‖v 0‖ := by
    intro t ht
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    convert hsq t ht using 3
    push_cast; ring
  refine ⟨hdecay, ?_, fun U hU => one_sub_norm_le_norm_sub_isometry C U hU⟩
  -- `‖W t - C‖ = β ‖v t‖ ‖W t (v t)‖ ≤ β c e^{-2kt} ‖v 0‖²`
  have hdist : ∀ t, 0 ≤ t → ‖W t - C‖ ≤ β * c * ‖v 0‖ ^ 2 * Real.exp (-(2 * k) * t) := by
    intro t ht
    have hWC : W t - C = -(β • rankOne ℝ (v t) (W t (v t))) := by
      rw [hCdef, ← hf.leafInvariant_eq ht, leafInvariant]; abel
    rw [hWC, norm_neg, norm_smul, norm_rankOne, Real.norm_eq_abs, abs_of_nonneg hβ]
    calc β * (‖v t‖ * ‖W t (v t)‖) ≤ β * (‖v t‖ * (c * ‖v t‖)) := by
          gcongr; exact hFle t ht
      _ = β * c * ‖v t‖ ^ 2 := by ring
      _ ≤ β * c * (Real.exp (-(2 * k) * t) * ‖v 0‖ ^ 2) := by
          gcongr; exact hsq t ht
      _ = β * c * ‖v 0‖ ^ 2 * Real.exp (-(2 * k) * t) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t => β * c * ‖v 0‖ ^ 2 * Real.exp (-(2 * k) * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (-(2 * k) * t)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using this.const_mul (β * c * ‖v 0‖ ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop 0] with t ht using hdist t ht

end IsRBMFlow

omit [CompleteSpace E] in
/-- The initial conditions with `‖W + β · v (W v)ᵀ‖ < 1` form an open set. -/
theorem isOpen_leafInvariant_norm_lt_one (β : ℝ) :
    IsOpen {p : E × (E →L[ℝ] E) | ‖leafInvariant β p.1 p.2‖ < 1} := by
  refine isOpen_lt (Continuous.norm ?_) continuous_const
  unfold leafInvariant
  refine continuous_snd.add (Continuous.const_smul ?_ β)
  have h : (fun p : E × (E →L[ℝ] E) => rankOne ℝ p.1 (p.2 p.1)) =
      fun p => smulRightL ℝ E E (innerSL ℝ (p.2 p.1)) p.1 := by
    funext p; ext x; simp [rankOne_apply]
  rw [h]
  exact (smulRightL ℝ E E).continuous₂.comp
    (((innerSL ℝ).continuous.comp (continuous_snd.clm_apply continuous_fst)).prodMk continuous_fst)

/-- **Non-vacuity.** `W ≡ 0`, `v t = e^{-t} v₀` solves Eqs. (16)–(17) for every `β`, and
converges to the non-orthogonal law `W = 0`. -/
theorem isRBMFlow_decay (β : ℝ) (v₀ : E) :
    IsRBMFlow β (fun t => Real.exp (-t) • v₀) (fun _ => 0) (fun t => -(Real.exp (-t) • v₀))
      (fun _ => 0) where
  hasDerivAt_v t _ := by
    have h := ((hasDerivAt_neg t).exp).smul_const v₀
    convert h using 1
    simp [neg_smul]
  hasDerivAt_W t _ := hasDerivAt_const t 0
  eq16 t _ := by simp
  eq17 t _ := by simp

/-- **The paper's Eq. (18) holds**: an isometry `U` (orthogonal matrix), with any `v₀`, is a
fixed point of the flow. -/
theorem isRBMFlow_const_of_isometry (β : ℝ) (v₀ : E) (U : E →L[ℝ] E)
    (hU : adjoint U ∘L U = ContinuousLinearMap.id ℝ E) :
    IsRBMFlow β (fun _ => v₀) (fun _ => U) (fun _ => 0) (fun _ => 0) where
  hasDerivAt_v t _ := hasDerivAt_const t v₀
  hasDerivAt_W t _ := hasDerivAt_const t U
  eq16 t _ := by
    have := congrArg (fun A : E →L[ℝ] E => A v₀) hU
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp [this]
  eq17 t _ := by simp

/-- **But fixed points are not only orthogonal**: `(0, W)` is a fixed point for every `W`. -/
theorem isRBMFlow_const_zero (β : ℝ) (W₀ : E →L[ℝ] E) :
    IsRBMFlow β (fun _ => (0 : E)) (fun _ => W₀) (fun _ => 0) (fun _ => 0) where
  hasDerivAt_v t _ := hasDerivAt_const t 0
  hasDerivAt_W t _ := hasDerivAt_const t W₀
  eq16 t _ := by simp
  eq17 t _ := by simp

omit [CompleteSpace E] in
/-- The explicit decaying trajectory meets every hypothesis of `tendsto_of_norm_lt_one`. -/
theorem leafInvariant_decay (β : ℝ) (v₀ : E) :
    leafInvariant β ((fun t => Real.exp (-t) • v₀) 0) ((fun _ => (0 : E →L[ℝ] E)) 0) = 0 :=
  leafInvariant_zero_right β _


/-! ### The flow restricted to a leaf -/

/-- `rankOne` as a continuous bilinear map (over `ℝ` the second argument is linear). -/
noncomputable def rankOneBil : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w => rankOne ℝ u w)
      (fun u u' w => by simp) (fun c u w => by simp) (fun u w w' => by simp)
      (fun c u w => by ext z; simp [smul_smul]))
    1 (fun u w => by simp)

omit [CompleteSpace E] in
@[simp] theorem rankOneBil_apply (u w : E) : rankOneBil u w = rankOne ℝ u w := rfl

variable (β : ℝ) (C : E →L[ℝ] E)

/-- On the leaf `W + β v (W v)ᵀ = C`, the vector `W v` as a function of `v` (solving
`F + β ⟪F, v⟫ v = C v`). -/
noncomputable def leafF (v : E) : E := C v - (β * inner ℝ (C v) v / (1 + β * ‖v‖ ^ 2)) • v

/-- On the leaf `W + β v (W v)ᵀ = C`, the weight matrix as a function of `v`. -/
noncomputable def leafW (v : E) : E →L[ℝ] E := C - β • rankOne ℝ v (leafF β C v)

/-- Eq. (16) on the leaf: `v̇ = Wᵀ W v - v` with `W = leafW β C v`. -/
noncomputable def leafField (v : E) : E :=
  adjoint C (leafF β C v) - (β * inner ℝ v (leafF β C v)) • leafF β C v - v

variable {β}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem one_add_mul_norm_sq_pos (hβ : 0 ≤ β) (v : E) : 0 < 1 + β * ‖v‖ ^ 2 := by positivity

omit [CompleteSpace E] in
theorem inner_leafF_self (hβ : 0 ≤ β) (v : E) :
    inner ℝ (leafF β C v) v = inner ℝ (C v) v / (1 + β * ‖v‖ ^ 2) := by
  have hd := one_add_mul_norm_sq_pos hβ v
  rw [leafF, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp
  ring

omit [CompleteSpace E] in
theorem leafW_apply_self (hβ : 0 ≤ β) (v : E) : leafW β C v v = leafF β C v := by
  have hd := one_add_mul_norm_sq_pos hβ v
  rw [leafW, sub_apply, smul_apply, rankOne_apply, inner_leafF_self C hβ, smul_smul, leafF]
  congr 2
  ring

omit [CompleteSpace E] in
theorem leafInvariant_leafW (hβ : 0 ≤ β) (v : E) : leafInvariant β v (leafW β C v) = C := by
  rw [leafInvariant, leafW_apply_self C hβ, leafW, sub_add_cancel]

omit [CompleteSpace E] in
/-- The leaf through `(v₀, W₀)` passes through `(v₀, W₀)`. -/
theorem leafW_leafInvariant (hβ : 0 ≤ β) (v₀ : E) (W₀ : E →L[ℝ] E) :
    leafW β (leafInvariant β v₀ W₀) v₀ = W₀ := by
  have hd := one_add_mul_norm_sq_pos hβ v₀
  have hF : leafF β (leafInvariant β v₀ W₀) v₀ = W₀ v₀ := by
    have hC : leafInvariant β v₀ W₀ v₀ = W₀ v₀ + (β * inner ℝ (W₀ v₀) v₀) • v₀ := by
      simp [leafInvariant, smul_smul]
    rw [leafF, hC, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    have : β * (inner ℝ (W₀ v₀) v₀ + β * inner ℝ (W₀ v₀) v₀ * ‖v₀‖ ^ 2) / (1 + β * ‖v₀‖ ^ 2) =
        β * inner ℝ (W₀ v₀) v₀ := by field_simp
    rw [this, add_sub_cancel_right]
  rw [leafW, hF, leafInvariant, add_sub_cancel_right]

theorem adjoint_leafW_apply (v y : E) :
    adjoint (leafW β C v) y = adjoint C y - (β * inner ℝ v y) • leafF β C v := by
  refine ext_inner_left ℝ fun z => ?_
  rw [adjoint_inner_right, leafW, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_sub_right, adjoint_inner_right, inner_smul_right]
  simp only [conj_trivial]
  rw [real_inner_comm (leafF β C v) z]
  ring

theorem leafField_eq (hβ : 0 ≤ β) (v : E) :
    leafField β C v = adjoint (leafW β C v) (leafW β C v v) - v := by
  rw [leafW_apply_self C hβ, adjoint_leafW_apply, leafField]

/-- **Dissipation on the leaf**: `⟪v, v̇⟫ = ‖W v‖² - ‖v‖² ≤ (‖C‖² - 1) ‖v‖²`. -/
theorem inner_leafField_le (hβ : 0 ≤ β) (v : E) :
    inner ℝ v (leafField β C v) ≤ (‖C‖ ^ 2 - 1) * ‖v‖ ^ 2 := by
  rw [leafField_eq C hβ, inner_sub_right, adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have h1 : ‖leafW β C v v‖ ≤ ‖C‖ * ‖v‖ := by
    calc ‖leafW β C v v‖ ≤ ‖leafInvariant β v (leafW β C v) v‖ :=
          norm_apply_le_norm_leafInvariant_apply hβ _ _
      _ = ‖C v‖ := by rw [leafInvariant_leafW C hβ]
      _ ≤ ‖C‖ * ‖v‖ := C.le_opNorm v
  have h2 : ‖leafW β C v v‖ ^ 2 ≤ (‖C‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

omit [CompleteSpace E] in
theorem contDiff_leafF (hβ : 0 ≤ β) {n : WithTop ℕ∞} : ContDiff ℝ n (leafF β C) := by
  have hden : ContDiff ℝ n (fun v : E => 1 + β * ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hnum : ContDiff ℝ n (fun v : E => β * inner ℝ (C v) v) :=
    contDiff_const.mul (C.contDiff.inner ℝ contDiff_id)
  exact C.contDiff.sub ((hnum.div hden fun v => (one_add_mul_norm_sq_pos hβ v).ne').smul
    contDiff_id)

theorem contDiff_leafField (hβ : 0 ≤ β) {n : WithTop ℕ∞} :
    ContDiff ℝ n (leafField β C) := by
  have hF := contDiff_leafF C hβ (n := n)
  exact (((adjoint C).contDiff.comp hF).sub ((contDiff_const.mul
    (contDiff_id.inner ℝ hF)).smul hF)).sub contDiff_id


/-! ### Existence of trajectories -/

/-- **Existence of trajectories of the RBM flow (Eqs. (16)–(17)).** In finite dimension, for
`β ≥ 0` and every initial datum `(v₀, W₀)` whose conserved operator has `‖C‖ ≤ 1`, there is a
trajectory on `[0, ∞)` starting at `(v₀, W₀)`. On the leaf `W + β v (W v)ᵀ = C` the flow is the
ODE `v̇ = leafField β C v` in `v` alone; dissipation (`inner_leafField_le`) keeps `‖v‖ ≤ ‖v₀‖`,
so a cut-off of the field outside a ball changes nothing and Picard–Lindelöf applies globally. -/
theorem exists_isRBMFlow [FiniteDimensional ℝ E] (hβ : 0 ≤ β) (v₀ : E) (W₀ : E →L[ℝ] E)
    (hC : ‖leafInvariant β v₀ W₀‖ ≤ 1) :
    ∃ (v : ℝ → E) (W : ℝ → E →L[ℝ] E) (v' : ℝ → E) (W' : ℝ → E →L[ℝ] E),
      IsRBMFlow β v W v' W' ∧ v 0 = v₀ ∧ W 0 = W₀ := by
  set C := leafInvariant β v₀ W₀ with hCdef
  set g := leafField β C with hgdef
  set R := ‖v₀‖ + 1
  have hR : 0 < R := by positivity
  have hg : ContDiff ℝ 1 g := contDiff_leafField C hβ
  obtain ⟨Kg, hKg⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) (2 * R)) (isCompact_closedBall 0 (2 * R))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨hlip, hbd⟩ := lipschitzWith_cutoff_smul hR (le_max_right M 0) hKg
    (fun x hx => (hM x hx).trans (le_max_left M 0))
  obtain ⟨x, hx0, hx⟩ := exists_forall_hasDerivAt_of_lipschitzWith hlip
    (M := ⟨max M 0, le_max_right M 0⟩) hbd v₀
  -- dissipation: `‖x t‖` does not increase on `[0, ∞)`
  have hdiss : ∀ y : E, inner ℝ y (cutoff R y • g y) ≤ 0 := by
    intro y
    rw [inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg R y) ?_
    refine (inner_leafField_le C hβ y).trans ?_
    have : ‖C‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg C]
    nlinarith [sq_nonneg ‖y‖]
  have hanti : AntitoneOn (fun t => ‖x t‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hx t).continuousAt.norm.pow 2 |>.continuousWithinAt)
      (fun t _ => ((hx t).norm_sq).differentiableAt.differentiableWithinAt) (fun t _ => ?_)
    rw [((hx t).norm_sq).deriv]
    linarith [hdiss (x t)]
  have hle : ∀ t, 0 ≤ t → ‖x t‖ ≤ ‖v₀‖ := by
    intro t ht
    have h := hanti (mem_Ici.2 le_rfl) ht ht
    simp only [hx0] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hcut : ∀ t, 0 ≤ t → cutoff R (x t) = 1 := fun t ht =>
    cutoff_eq_one hR ((hle t ht).trans (by linarith))
  have hv : ∀ t, 0 ≤ t → HasDerivAt x (g (x t)) t := fun t ht => by
    simpa [hcut t ht] using hx t
  -- the weights along the leaf
  have hFd : ∀ t, 0 ≤ t → HasDerivAt (fun s => leafF β C (x s))
      (fderiv ℝ (leafF β C) (x t) (g (x t))) t := fun t ht =>
    (((contDiff_leafF C hβ (n := 1)).differentiable one_ne_zero) (x t)).hasFDerivAt.comp_hasDerivAt
      t (hv t ht)
  set W : ℝ → E →L[ℝ] E := fun t => leafW β C (x t) with hWdef
  set W' : ℝ → E →L[ℝ] E := fun t => -β • (rankOne ℝ (g (x t)) (leafF β C (x t)) +
    rankOne ℝ (x t) (fderiv ℝ (leafF β C) (x t) (g (x t)))) with hW'def
  have hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t := by
    intro t ht
    have hB := rankOneBil.hasDerivAt_of_bilinear (fun _ => hv t ht) (fun _ => hFd t ht)
    have := (hasDerivAt_const t C).sub (hB.const_smul β)
    convert this using 1
    · funext s; simp [hWdef, leafW]
    · simp only [hW'def, rankOneBil_apply, zero_sub, neg_smul, smul_add]
      abel
  have hWx : ∀ s, W s (x s) = leafF β C (x s) := fun s => leafW_apply_self C hβ (x s)
  refine ⟨x, W, fun t => g (x t), W', ⟨hv, hW, fun t _ => ?_, fun t ht => ?_⟩, hx0, ?_⟩
  · simp only [hgdef, hWdef]
    rw [leafField_eq C hβ]
  · have h1 : HasDerivAt (fun s => W s (x s)) (W' t (x t) + W t (g (x t))) t :=
      (hW t ht).clm_apply (hv t ht)
    have h2 : W' t (x t) + W t (g (x t)) = fderiv ℝ (leafF β C) (x t) (g (x t)) :=
      h1.unique (by simpa only [hWx] using hFd t ht)
    rw [h2, hWx]
  · simp only [hWdef, hx0, hCdef]
    exact leafW_leafInvariant hβ v₀ W₀

/-- **The convergence claim fails on a nonempty open set, unconditionally.** In finite dimension
`N ≥ 1` with `β ≥ 0`: for every initial datum in the open set `‖W + β v (W v)ᵀ‖ < 1` (which
contains every `(v, 0)`) a trajectory exists, and it converges to the conserved operator `C`,
which is not an isometry. (Every trajectory from such a datum converges to `C`, at distance at
least `1 - ‖C‖` from every isometry: `IsRBMFlow.tendsto_of_norm_lt_one`. Uniqueness of the
trajectory is not stated. Existence alone needs only `‖C‖ ≤ 1`: `exists_isRBMFlow`.) -/
theorem exists_isRBMFlow_tendsto_not_isometry [FiniteDimensional ℝ E] [Nontrivial E]
    (hβ : 0 ≤ β) (v₀ : E) (W₀ : E →L[ℝ] E) (hC : ‖leafInvariant β v₀ W₀‖ < 1) :
    ∃ (v : ℝ → E) (W : ℝ → E →L[ℝ] E) (v' : ℝ → E) (W' : ℝ → E →L[ℝ] E),
      IsRBMFlow β v W v' W' ∧ v 0 = v₀ ∧ W 0 = W₀ ∧
      Tendsto W atTop (𝓝 (leafInvariant β v₀ W₀)) ∧
      ∀ U : E →L[ℝ] E, (∀ x, ‖U x‖ = ‖x‖) →
        0 < ‖leafInvariant β v₀ W₀ - U‖ := by
  obtain ⟨v, W, v', W', hf, hv0, hW0⟩ := exists_isRBMFlow hβ v₀ W₀ hC.le
  have h := hf.tendsto_of_norm_lt_one hβ (by rwa [hv0, hW0])
  rw [hv0, hW0] at h
  exact ⟨v, W, v', W', hf, hv0, hW0, h.2.1, fun U hU => by linarith [h.2.2 U hU]⟩

end RBM

/-! ## Part II. The cubic learning loop -/

section CubicLoop

open Matrix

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

end CubicLoop

end SOA.Papers.Autodidactic
