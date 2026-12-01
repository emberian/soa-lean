import Mathlib

/-!
# The continuous RBM learning flow of *The Autodidactic Universe*: a conserved leaf, not a funnel
onto the orthogonal group

Section 2.3.1 of Alexander, Cunningham, Lanier, Smolin et al. writes a continuous-variable
restricted Boltzmann machine as a flow of a visible vector `v` and a weight matrix `W`
(biases set to zero, Eqs. (16)–(17)):

  `v̇ = (Wᵀ W - I) v`,  `Ẇ = -(α/2) (v̇ hᵀ + v ḣᵀ) = -(α/2) d/dt (v hᵀ)`,  with `h = W v`,

and claims (after Eq. (19)): "starting with a general W and v, we get a trajectory through the
space of possible 'laws' that settles down when it runs into an orthogonal W. As these are
unitary, we have a system that converges to a real version of quantum mechanics."

We model the flow on an arbitrary real Hilbert space `E` (the paper's `ℝᴺ`), with `Wᵀ` the
adjoint and `v hᵀ` the rank-one operator `x ↦ ⟪h, x⟫ v` (Mathlib's `rankOne`), and `β = α/2`.

## Main results

* `IsRBMFlow`: a trajectory satisfying the paper's Eqs. (16) and (17), the latter in the
  product-rule form the paper writes, `Ẇ = -β (v̇ hᵀ + v ḣᵀ)` with `ḣ = Ẇ v + W v̇`.
* `IsRBMFlow.leafInvariant_eq`: **Eq. (17) is a total derivative**, so the operator
  `C = W + β · v (W v)ᵀ` is conserved along every trajectory. The flow is confined to the level
  sets of an operator-valued invariant (`N²` scalar conservation laws on an `N + N²`-dimensional
  phase space).
* `IsRBMFlow.tendsto_of_norm_lt_one`: if `β ≥ 0` and `‖C‖ < 1`, then `‖v t‖` decays
  exponentially, `‖v t‖ ≤ exp (-(1 - ‖C‖²) t) ‖v 0‖`, and `W t → C`. The limit is not
  orthogonal: every isometry `U` has `‖C - U‖ ≥ 1 - ‖C‖ > 0`.
* `isOpen_leafInvariant_norm_lt_one`: these initial conditions form an open set; it contains
  every `(v, 0)` (`leafInvariant_zero_right`). (The theorem above is about every solution from
  such a point; existence is exhibited only from the points `(v₀, 0)`, see Fidelity.)
* `isRBMFlow_decay`: the explicit trajectory `W ≡ 0`, `v t = e^{-t} v₀` (for any `v₀ ≠ 0` in any
  dimension) solves the paper's equations and converges to the non-orthogonal law `W = 0`.
* `isRBMFlow_const_of_isometry` (the paper's Eq. (18) is right: orthogonal `W` are fixed
  points) and `isRBMFlow_const_zero` (but so is every `(0, W)`, orthogonal or not).

## Fidelity

* **Source claims** (quoted above): trajectories from a general initial condition settle on an
  orthogonal `W`.
* **Verdict on the claim relayed to us** ("Eq. 17 is a total time derivative, making the
  dynamics a conserved foliation rather than a funnel onto O(N), so the convergence claim fails
  as written"): the first half holds, and the paper itself writes Eq. (17) as
  `-(α/2) d/dt (v_aᵀ h_b)`, an outer product (free indices `a b`), not the scalar `vᵀh`;
  we prove the resulting conservation law. The conclusion holds in this form: *every* solution
  starting in the nonempty open set `‖C‖ < 1` converges to a non-orthogonal `W`, and solutions
  are exhibited for the initial conditions `(v₀, 0)` (`isRBMFlow_decay`). That a solution exists
  from every point of the open set is not formalised: for `β ≥ 0` Eq. (17) can be solved for `Ẇ`
  (the map `X ↦ X + β v (X v)ᵀ` is injective) and the bounds of `tendsto_of_norm_lt_one` rule out
  blow-up, so in finite dimension this is Picard–Lindelöf, but it is not proved here.
  The phrase "rather than a funnel" is wrong in
  detail: inside a leaf with `‖C‖ < 1` the flow *is* a funnel (exponential contraction of `v`),
  but its sink is the single point `(0, C)`, and `C` is not orthogonal.
* **Assumed**: `β ≥ 0` (the paper's learning rate `α` is positive) and a solution defined and
  differentiable on `[0, ∞)`; `isRBMFlow_decay` shows such solutions exist, in every dimension.
  We do not need the paper's biases (set to zero in Eqs. (16)–(19), as here).
* **Index convention**: the paper's indices are not consistent (`h_b = W_ba v_a` in Eq. (8), the
  update `v_a h_b` in Eq. (17)); we read Eq. (17) literally as `Ẇ = -β d/dt (v hᵀ)` with
  `h = W v`. Under the transposed reading `Ẇ = -β d/dt (h vᵀ)` the same argument gives the
  invariant `W + β (W v) vᵀ`, whose value at `v` is `(1 + β‖v‖²) W v`, so the decay and the
  non-orthogonal limit go through unchanged; that variant is not formalised.
* **Negative test** (`isRBMFlow_const_of_isometry`): the paper's Eq. (18) is a true statement,
  so the failure is in the convergence claim, not in the identification of orthogonal fixed
  points.
* **Non-vacuity**: `isRBMFlow_decay` satisfies every hypothesis of `tendsto_of_norm_lt_one`
  with `C = 0`; `isOpen_leafInvariant_norm_lt_one` shows the bad initial conditions are open.

## Bibliography

* S. Alexander, W. J. Cunningham, J. Lanier, L. Smolin, S. Stanojevic, M. W. Toomey,
  D. Wecker, *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §2.3.1, Eqs. (7)–(32).
-/

open Filter Topology Set InnerProductSpace ContinuousLinearMap

namespace SOA.Papers.Autodidactic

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

end SOA.Papers.Autodidactic
