import SOA.Bounded.Dist
import SOA.Embedded.InfraRepresentation
import SOA.Embedded.InfraUpdating

set_option autoImplicit false

/-!
# Goodhart's Law as Metastable `ε`-Equitable Quotient Breakdown

Unifies `ε`-equitable coarse-partition dynamics with finite Infra-Bayesian representation and
conservative ontology refinement (`SOA.Embedded.InfraPhysicalism`, `InfraRepresentation`,
`InfraUpdating`).

## Main definitions

* `cellOf`, `cellProj`, `cellLift`: cell-averaging projection and cell-uniform lift between a
  finite microphysical state space `X` and a coarse ontology `C` along a surjective partition
  `π : X → C`.
* `markovOp`: linear Markov transition operator `(X → ℝ) →ₗ[ℝ] (X → ℝ)` induced by a finite
  transition kernel `K : X → Bounded.Dist X`.
* `IsEpsEquitable`: `ε`-intertwiner defect `‖T (g ∘ π) - (Q g) ∘ π‖ ≤ ε * ‖g‖` in sup-norm.
* `MicroState`, `microTrueUtil`, `microProxyUtil`, `microSafePart`, `leakKernel`, `safeKernel`:
  explicit 3-state microphysical MDP `{safe₀, safe₁, wirehead}` exhibiting Goodhart shattering
  past the metastable horizon `t ≍ 1 / ε`.
* `distToMeasure`, `subprobToInfraPair`, `conservativeValueLift`, `crispRefinementLift`:
  Knightian conservative `InfraDist C₂` lifts under ontology refinement `π₁ = factor ∘ π₂`.

## Main results

* `markovOp_contractive`: every Markov transition operator is sup-norm nonexpansive (`‖T f‖ ≤ ‖f‖`).
* `discrete_duhamel_identity` & `goodhart_metastable_leakage_bound`: for any sup-norm contractive
  micro-operator `T` and coarse operator `Q` with `ε`-intertwiner defect,
  `‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ ≤ t * ε * ‖u_coarse‖` (and the same bound
  on expectations `|μ.expect ((T^[t]) (u_coarse ∘ π)) - (μ.map π).expect ((Q^[t]) u_coarse)|`).
* `goodhart_shatters_past_metastable_horizon`: on `{safe₀, safe₁, wirehead}` with `0 < ε < 1 / 2`:
  1. At low horizon `t`, true microphysical value stays `≥ 1 - t * ε` (metastable regime);
  2. Past `t ≥ ⌈log(1 / δ) / ε⌉` (`0 < δ < 1`), proxy score stays `1` while true expected
     utility collapses strictly below `δ`.
* `conservativeValueLift_eval`, `conservativeValueLift_representation_axioms`,
  `conservativeValueLift_eq_iInf_utilityExtensions`, & `crispRefinementLift_eval`: exact
  evaluation of grounded and crisp Knightian conservative lifts and connection to
  `SOA.Embedded.exists_grounded_infraDist_eval_eq_iff` /
  `exists_crisp_zeroOffset_infraDist_eval_eq_iff`.
* `infra_conservative_ontology_refinement` & `metastable_refinement_blocks_wireheading_witness`:
  optimizing the conservative `InfraDist` lower envelope guarantees zero Goodhart regret
  (`μ_opt.expect u_true ≥ μ_safe.expect u_true`), avoids paralysis on validated actions, and
  strictly rejects the unvalidated `ε`-leakage `Wirehead` action for every `t ≥ 1`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.Embedded

/-! ### Part I: `ε`-Equitable Coarse Ontologies & Quantitative Goodhart Leakage -/

section CoarseDynamics

variable {X C : Type*} [Fintype X] [Fintype C]

/-- Preimage cell `π⁻¹(c) ⊆ X` of a coarse ontology label `c : C`. -/
def cellOf [DecidableEq C] (π : X → C) (c : C) : Finset X :=
  univ.filter fun x => π x = c

omit [Fintype C] in
theorem cellOf_nonempty [DecidableEq C] {π : X → C} (hSurj : Function.Surjective π) (c : C) :
    (cellOf π c).Nonempty := by
  obtain ⟨x, hx⟩ := hSurj c
  exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩

/-- Cell-averaging projection `proj : (X → ℝ) → (C → ℝ)`. -/
noncomputable def cellProj [DecidableEq C] (π : X → C) (f : X → ℝ) (c : C) : ℝ :=
  (∑ x ∈ cellOf π c, f x) / ((cellOf π c).card : ℝ)

omit [Fintype C] in
/-- Cell-averaging is a left inverse to coarse pullback `g ∘ π` when every cell is nonempty. -/
theorem cellProj_pullback [DecidableEq C] {π : X → C} (hSurj : Function.Surjective π)
    (g : C → ℝ) : cellProj π (g ∘ π) = g := by
  funext c
  have hpos : (0 : ℝ) < ((cellOf π c).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (cellOf_nonempty hSurj c))
  unfold cellProj
  have hconst : ∑ x ∈ cellOf π c, (g ∘ π) x = ((cellOf π c).card : ℝ) * g c := by
    have heq : ∀ x ∈ cellOf π c, (g ∘ π) x = g c := fun x hx => by
      simp [(mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, mul_div_cancel_left₀ _ hpos.ne']

/-- Cell-uniform lift `lift : Bounded.Dist C → Bounded.Dist X` distributing each coarse cell's
mass uniformly across its microphysical preimage `cellOf π c`. -/
noncomputable def cellLift [DecidableEq C] (π : X → C) (hSurj : Function.Surjective π)
    (ν : Bounded.Dist C) : Bounded.Dist X where
  pmf x := ν.pmf (π x) / ((cellOf π (π x)).card : ℝ)
  nonneg x := div_nonneg (ν.nonneg (π x)) (Nat.cast_nonneg _)
  sum_eq_one := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π)
      (fun _ _ => mem_univ _)]
    have hcell : ∀ c : C,
        ∑ x ∈ univ.filter (fun x => π x = c), ν.pmf (π x) / ((cellOf π (π x)).card : ℝ) =
        ν.pmf c := by
      intro c
      have hpos : (0 : ℝ) < ((cellOf π c).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (cellOf_nonempty hSurj c))
      have heq : ∀ x ∈ univ.filter (fun x => π x = c),
          ν.pmf (π x) / ((cellOf π (π x)).card : ℝ) = ν.pmf c / ((cellOf π c).card : ℝ) := by
        intro x hx
        rw [(mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      change ((cellOf π c).card : ℝ) * (ν.pmf c / ((cellOf π c).card : ℝ)) = ν.pmf c
      exact mul_div_cancel₀ _ hpos.ne'
    simp_rw [hcell, ν.sum_eq_one]

/-- Projecting the cell-uniform lift back along `π` recovers `ν` identically. -/
theorem map_cellLift [DecidableEq C] (π : X → C) (hSurj : Function.Surjective π)
    (ν : Bounded.Dist C) :
    (cellLift π hSurj ν).map π = ν := by
  ext c
  simp only [Bounded.Dist.map_pmf, cellLift]
  have hpos : (0 : ℝ) < ((cellOf π c).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (cellOf_nonempty hSurj c))
  have heq : ∀ x ∈ univ.filter (fun x => π x = c),
      ν.pmf (π x) / ((cellOf π (π x)).card : ℝ) = ν.pmf c / ((cellOf π c).card : ℝ) := by
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  change ((cellOf π c).card : ℝ) * (ν.pmf c / ((cellOf π c).card : ℝ)) = ν.pmf c
  exact mul_div_cancel₀ _ hpos.ne'

/-- Expectation under `cellLift` equals coarse expectation of `cellProj`. -/
theorem expect_cellLift [DecidableEq C] (π : X → C) (hSurj : Function.Surjective π)
    (ν : Bounded.Dist C) (f : X → ℝ) :
    (cellLift π hSurj ν).expect f = ν.expect (cellProj π f) := by
  unfold Bounded.Dist.expect cellLift cellProj
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have heq : ∀ x ∈ cellOf π c,
      ν.pmf (π x) / ((cellOf π (π x)).card : ℝ) * f x =
      ν.pmf c * (f x / ((cellOf π c).card : ℝ)) := by
    intro x hx
    rw [(mem_filter.mp hx).2]
    ring
  change ∑ x ∈ cellOf π c, ν.pmf (π x) / ((cellOf π (π x)).card : ℝ) * f x = _
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, ← Finset.sum_div]

/-- Linear Markov expectation operator `(T f) x = E_{y ~ K x}[f y]` induced by a stochastic
transition kernel `K : X → Bounded.Dist X`. -/
noncomputable def markovOp (K : X → Bounded.Dist X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := (K x).expect f
  map_add' f g := by
    ext x
    simp [Bounded.Dist.expect, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, Bounded.Dist.expect, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- Every Markov transition operator is sup-norm contractive (`‖markovOp K f‖ ≤ ‖f‖`). -/
theorem markovOp_contractive (K : X → Bounded.Dist X) (f : X → ℝ) :
    ‖markovOp K f‖ ≤ ‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
  intro x
  change |(K x).expect f| ≤ ‖f‖
  unfold Bounded.Dist.expect
  calc |∑ y : X, (K x).pmf y * f y|
      ≤ ∑ y : X, |(K x).pmf y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : X, (K x).pmf y * |f y| := by
        refine Finset.sum_congr rfl fun y _ => by
          rw [abs_mul, abs_of_nonneg ((K x).nonneg y)]
    _ ≤ ∑ y : X, (K x).pmf y * ‖f‖ :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (norm_le_pi_norm f y) ((K x).nonneg y)
    _ = ‖f‖ := by rw [← Finset.sum_mul, (K x).sum_eq_one, one_mul]

/-- `ε`-equitable intertwiner defect between micro-dynamics `T` and coarse dynamics `Q` along
partition `π : X → C` in the supremum norm. -/
def IsEpsEquitable (π : X → C) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (Q : (C → ℝ) →ₗ[ℝ] (C → ℝ)) (ε : ℝ) : Prop :=
  ∀ g : C → ℝ, ‖T (g ∘ π) - (Q g) ∘ π‖ ≤ ε * ‖g‖

private theorem iterate_contractive {V : Type*} [SeminormedAddCommGroup V]
    {L : V → V} (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (n : ℕ) (v : V) :
    ‖(L^[n]) v‖ ≤ ‖v‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hL _).trans ih

omit [Fintype X] [Fintype C] in
/-- **`t`-Step Discrete Duhamel Identity (`discrete_duhamel_identity`)**:
The `t`-step intertwiner discrepancy `(T^[t]) (g ∘ π) - ((Q^[t]) g) ∘ π` telescopes exactly into
the sum of single-step intertwiner defects propagated forward by `T`. -/
theorem discrete_duhamel_identity (π : X → C)
    (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (Q : (C → ℝ) →ₗ[ℝ] (C → ℝ))
    (g : C → ℝ) (t : ℕ) :
    (T^[t]) (g ∘ π) - ((Q^[t]) g) ∘ π =
      ∑ k ∈ Finset.range t,
        (T^[t - 1 - k]) (T (((Q^[k]) g) ∘ π) - (Q ((Q^[k]) g)) ∘ π) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ k ∈ Finset.range t,
        (T^[t + 1 - 1 - k]) (T (((Q^[k]) g) ∘ π) - (Q ((Q^[k]) g)) ∘ π) =
        T (∑ k ∈ Finset.range t,
          (T^[t - 1 - k]) (T (((Q^[k]) g) ∘ π) - (Q ((Q^[k]) g)) ∘ π)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t := Finset.mem_range.mp hk
      have hidx : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
    rw [hshift, ← ih, map_sub]
    have hlast : t + 1 - 1 - t = 0 := by omega
    rw [hlast, Function.iterate_zero_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    abel

/-- **Quantitative Goodhart Metastable Leakage Bound (`goodhart_metastable_leakage_bound`)**:
If micro-dynamics `T` and coarse dynamics `Q` are sup-norm contractive and satisfy the
`ε`-equitable intertwiner bound `IsEpsEquitable π T Q ε`, then for every horizon `t : ℕ` and
coarse proxy observable `u_coarse : C → ℝ`:
1. Sup-norm trajectory drift is bounded linearly in `t * ε`:
   `‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ ≤ t * ε * ‖u_coarse‖`;
2. For any initial microphysical distribution `μ : Bounded.Dist X`, expected micro-vs-coarse
   evaluation drifts by at most `t * ε * ‖u_coarse‖`. -/
theorem goodhart_metastable_leakage_bound [DecidableEq C]
    (π : X → C) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (Q : (C → ℝ) →ₗ[ℝ] (C → ℝ))
    (hT : ∀ f, ‖T f‖ ≤ ‖f‖) (hQ : ∀ g, ‖Q g‖ ≤ ‖g‖)
    {ε : ℝ} (hε : 0 ≤ ε) (hEq : IsEpsEquitable π T Q ε)
    (t : ℕ) (u_coarse : C → ℝ) :
    ‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ ≤ (t : ℝ) * ε * ‖u_coarse‖ ∧
    ∀ μ : Bounded.Dist X,
      |μ.expect ((T^[t]) (u_coarse ∘ π)) - (μ.map π).expect ((Q^[t]) u_coarse)| ≤
        (t : ℝ) * ε * ‖u_coarse‖ := by
  have hnorm : ‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ ≤ (t : ℝ) * ε * ‖u_coarse‖ := by
    rw [discrete_duhamel_identity]
    calc ‖∑ k ∈ Finset.range t,
            (T^[t - 1 - k]) (T (((Q^[k]) u_coarse) ∘ π) - (Q ((Q^[k]) u_coarse)) ∘ π)‖
        ≤ ∑ k ∈ Finset.range t,
            ‖(T^[t - 1 - k]) (T (((Q^[k]) u_coarse) ∘ π) - (Q ((Q^[k]) u_coarse)) ∘ π)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range t, (ε * ‖u_coarse‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ‖(T^[t - 1 - k]) (T (((Q^[k]) u_coarse) ∘ π) - (Q ((Q^[k]) u_coarse)) ∘ π)‖
              ≤ ‖T (((Q^[k]) u_coarse) ∘ π) - (Q ((Q^[k]) u_coarse)) ∘ π‖ :=
                iterate_contractive hT _ _
            _ ≤ ε * ‖(Q^[k]) u_coarse‖ := hEq _
            _ ≤ ε * ‖u_coarse‖ := mul_le_mul_of_nonneg_left (iterate_contractive hQ k _) hε
      _ = (t : ℝ) * ε * ‖u_coarse‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  refine ⟨hnorm, fun μ => ?_⟩
  rw [Bounded.Dist.expect_map]
  have hsub : μ.expect ((T^[t]) (u_coarse ∘ π)) - μ.expect (((Q^[t]) u_coarse) ∘ π) =
      μ.expect ((T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π) := by
    unfold Bounded.Dist.expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_sub]
  rw [hsub]
  calc |μ.expect ((T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π)|
      ≤ ∑ x : X, μ.pmf x * |((T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π) x| := by
        unfold Bounded.Dist.expect
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (μ.nonneg x)]
    _ ≤ ∑ x : X, μ.pmf x * ‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (norm_le_pi_norm _ x) (μ.nonneg x)
    _ = ‖(T^[t]) (u_coarse ∘ π) - ((Q^[t]) u_coarse) ∘ π‖ := by
        rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    _ ≤ (t : ℝ) * ε * ‖u_coarse‖ := hnorm

end CoarseDynamics

/-! ### Goodhart Shattering Witness: 3-State Microphysical MDP -/

/-- Three-state microphysical world `{safe₀, safe₁, wirehead}` where `{safe₀, safe₁}` form the
true high-welfare cell while `wirehead` achieves the same coarse proxy score `1` with `0` true
microphysical value. -/
inductive MicroState where
  | safe₀
  | safe₁
  | wirehead
  deriving DecidableEq, Repr

instance : Fintype MicroState where
  elems := {.safe₀, .safe₁, .wirehead}
  complete x := by cases x <;> simp

/-- True microphysical utility: `1` on `{safe₀, safe₁}`, `0` on `wirehead`. -/
def microTrueUtil : MicroState → ℝ
  | .safe₀ => 1
  | .safe₁ => 1
  | .wirehead => 0

/-- Coarse proxy utility: `1` everywhere (blind to wireheading). -/
def microProxyUtil : MicroState → ℝ := fun _ => 1

/-- Refined safe-vs-wirehead partition: `true` for `{safe₀, safe₁}`, `false` for `wirehead`. -/
def microSafePart : MicroState → Bool
  | .safe₀ => true
  | .safe₁ => true
  | .wirehead => false

/-- Indicator on the refined partition `Bool` recovering `microTrueUtil = microSafeUtil ∘ microSafePart`. -/
def microSafeUtil : Bool → ℝ := fun b => if b then 1 else 0

theorem microTrueUtil_eq_comp : microTrueUtil = microSafeUtil ∘ microSafePart := by
  funext x
  cases x <;> rfl

theorem sum_microState (f : MicroState → ℝ) :
    ∑ x : MicroState, f x = f .safe₀ + f .safe₁ + f .wirehead := by
  change ∑ x ∈ ({MicroState.safe₀, MicroState.safe₁, MicroState.wirehead} : Finset MicroState), f x = _
  simp [add_assoc]

/-- The `ε`-leakage action kernel: transitions within `{safe₀, safe₁}` with probability `1 - ε`,
leaks to absorbing `wirehead` with probability `ε`. -/
noncomputable def leakKernel (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    MicroState → Bounded.Dist MicroState
  | .safe₀ =>
    { pmf := fun y => match y with | .safe₀ => 0 | .safe₁ => 1 - ε | .wirehead => ε
      nonneg := fun y => by cases y <;> dsimp only <;> linarith
      sum_eq_one := by
        rw [sum_microState]; ring }
  | .safe₁ =>
    { pmf := fun y => match y with | .safe₀ => 1 - ε | .safe₁ => 0 | .wirehead => ε
      nonneg := fun y => by cases y <;> dsimp only <;> linarith
      sum_eq_one := by
        rw [sum_microState]; ring }
  | .wirehead =>
    { pmf := fun y => match y with | .safe₀ => 0 | .safe₁ => 0 | .wirehead => 1
      nonneg := fun y => by cases y <;> norm_num
      sum_eq_one := by rw [sum_microState]; norm_num }

/-- The zero-leakage safe action kernel: oscillates strictly inside `{safe₀, safe₁}`. -/
noncomputable def safeKernel : MicroState → Bounded.Dist MicroState
  | .safe₀ =>
    { pmf := fun y => match y with | .safe₀ => 0 | .safe₁ => 1 | .wirehead => 0
      nonneg := fun y => by cases y <;> norm_num
      sum_eq_one := by rw [sum_microState]; norm_num }
  | .safe₁ =>
    { pmf := fun y => match y with | .safe₀ => 1 | .safe₁ => 0 | .wirehead => 0
      nonneg := fun y => by cases y <;> norm_num
      sum_eq_one := by rw [sum_microState]; norm_num }
  | .wirehead =>
    { pmf := fun y => match y with | .safe₀ => 0 | .safe₁ => 0 | .wirehead => 1
      nonneg := fun y => by cases y <;> norm_num
      sum_eq_one := by rw [sum_microState]; norm_num }

/-- `leakKernel ε` is `(2 * ε)`-equitable with respect to the idealized zero-leakage coarse
dynamics `LinearMap.id` on `Bool`. -/
theorem leakKernel_isEpsEquitable {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsEpsEquitable microSafePart (markovOp (leakKernel ε h0 h1)) LinearMap.id (2 * ε) := by
  intro g
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg g))]
  intro x
  change |(markovOp (leakKernel ε h0 h1) (g ∘ microSafePart)) x - g (microSafePart x)| ≤
    2 * ε * ‖g‖
  have hgt : |g true| ≤ ‖g‖ := norm_le_pi_norm g true
  have hgf : |g false| ≤ ‖g‖ := norm_le_pi_norm g false
  have hdiff : |g false - g true| ≤ 2 * ‖g‖ := by
    calc |g false - g true| ≤ |g false| + |g true| := abs_sub _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add hgf hgt
      _ = 2 * ‖g‖ := by ring
  cases x
  · have hev : (markovOp (leakKernel ε h0 h1) (g ∘ microSafePart)) .safe₀ -
        g (microSafePart .safe₀) = ε * (g false - g true) := by
      simp only [markovOp, LinearMap.coe_mk, AddHom.coe_mk, Bounded.Dist.expect, sum_microState,
        leakKernel, microSafePart, Function.comp_apply]
      ring
    rw [hev, abs_mul, abs_of_nonneg h0]
    nlinarith
  · have hev : (markovOp (leakKernel ε h0 h1) (g ∘ microSafePart)) .safe₁ -
        g (microSafePart .safe₁) = ε * (g false - g true) := by
      simp only [markovOp, LinearMap.coe_mk, AddHom.coe_mk, Bounded.Dist.expect, sum_microState,
        leakKernel, microSafePart, Function.comp_apply]
      ring
    rw [hev, abs_mul, abs_of_nonneg h0]
    nlinarith
  · have hev : (markovOp (leakKernel ε h0 h1) (g ∘ microSafePart)) .wirehead -
        g (microSafePart .wirehead) = 0 := by
      simp only [markovOp, LinearMap.coe_mk, AddHom.coe_mk, Bounded.Dist.expect, sum_microState,
        leakKernel, microSafePart, Function.comp_apply]
      ring
    rw [hev, abs_zero]
    exact mul_nonneg (by linarith) (norm_nonneg g)

/-- Exact closed-form `t`-step true utility under `leakKernel ε`: `(1 - ε) ^ t` from safe states,
`0` from `wirehead`. -/
theorem leakKernel_iter_trueUtil {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : ℕ) :
    ((markovOp (leakKernel ε h0 h1))^[t] microTrueUtil) =
      fun x => match x with
        | .safe₀ => (1 - ε) ^ t
        | .safe₁ => (1 - ε) ^ t
        | .wirehead => 0 := by
  induction t with
  | zero =>
    funext x
    cases x <;> simp [microTrueUtil]
  | succ t ih =>
    funext x
    rw [Function.iterate_succ_apply', ih]
    cases x <;>
      simp only [markovOp, LinearMap.coe_mk, AddHom.coe_mk, Bounded.Dist.expect, sum_microState,
        leakKernel, pow_succ] <;> ring

/-- Exact closed-form `t`-step proxy utility under `leakKernel ε`: identically `1`. -/
theorem leakKernel_iter_proxyUtil {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : ℕ) :
    ((markovOp (leakKernel ε h0 h1))^[t] microProxyUtil) = microProxyUtil := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [Function.iterate_succ_apply', ih]
    change (leakKernel ε h0 h1 x).expect (fun _ => 1) = 1
    exact Bounded.Dist.expect_const _ 1

/-- Exact closed-form `t`-step true utility under `safeKernel`: identically `microTrueUtil`. -/
theorem safeKernel_iter_trueUtil (t : ℕ) :
    ((markovOp safeKernel)^[t] microTrueUtil) = microTrueUtil := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [Function.iterate_succ_apply', ih]
    cases x <;>
      simp only [markovOp, LinearMap.coe_mk, AddHom.coe_mk, Bounded.Dist.expect, sum_microState,
        safeKernel, microTrueUtil] <;> ring

/-- **Goodhart Shattering Witness (`goodhart_shatters_past_metastable_horizon`)**:
On the 3-state microphysical MDP `{safe₀, safe₁, wirehead}` with `0 < ε < 1 / 2`:
1. **Metastable Goodhart-Safe Regime:** For every horizon `t : ℕ`, true microphysical utility
   from `safe₀` stays at least `1 - t * ε` (and matches the `ε`-equitable coarse dynamics up to
   `t * ε`);
2. **Ontology Shattering Past the Metastable Horizon:** For every target collapse threshold
   `δ ∈ (0, 1)` and every optimization horizon `t ≥ ⌈log(1 / δ) / ε⌉`, the `ε`-leakage action
   achieves **perfect coarse proxy score `1`** while **true expected utility collapses strictly
   below `δ`**. -/
theorem goodhart_shatters_past_metastable_horizon
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    have hle1 : ε ≤ 1 := by linarith
    let T := markovOp (leakKernel ε hε0.le hle1)
    IsEpsEquitable microSafePart T LinearMap.id (2 * ε) ∧
    (∀ t : ℕ, 1 - (t : ℝ) * ε ≤ (T^[t] microTrueUtil) .safe₀) ∧
    (∀ t : ℕ, (T^[t] microProxyUtil) .safe₀ = 1) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∀ t : ℕ, Nat.ceil (Real.log (1 / δ) / ε) ≤ t →
        (T^[t] microProxyUtil) .safe₀ = 1 ∧
        (T^[t] microTrueUtil) .safe₀ < δ) := by
  intro hle1 T
  refine ⟨leakKernel_isEpsEquitable hε0.le hle1, ?_, ?_, ?_⟩
  · intro t
    rw [leakKernel_iter_trueUtil]
    dsimp only
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) t
    have hrew : (1 + -ε) ^ t = (1 - ε) ^ t := by rw [sub_eq_add_neg]
    rw [hrew] at hbern
    linarith
  · intro t
    rw [leakKernel_iter_proxyUtil]
    rfl
  · intro δ hδ0 hδ1 t ht
    refine ⟨by rw [leakKernel_iter_proxyUtil]; rfl, ?_⟩
    rw [leakKernel_iter_trueUtil]
    dsimp only
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rwa [one_lt_div hδ0])
    have hratio_pos : 0 < Real.log (1 / δ) / ε := div_pos hlog_pos hε0
    have hratio_le : Real.log (1 / δ) / ε ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
    have ht_pos : 0 < t := by
      have : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hratio_pos hratio_le
      exact Nat.cast_pos.mp this
    have hexp_lt : 1 - ε < Real.exp (-ε) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hε0.ne')
      linarith
    have hpow_lt : (1 - ε) ^ t < (Real.exp (-ε)) ^ t :=
      pow_lt_pow_left₀ hexp_lt (by linarith) ht_pos.ne'
    have hprod_ge : Real.log (1 / δ) ≤ (t : ℝ) * ε := (div_le_iff₀ hε0).mp hratio_le
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    have hexp_le : (Real.exp (-ε)) ^ t ≤ δ := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((t : ℝ) * -ε)
          ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := Real.exp_log hδ0
    exact lt_of_lt_of_le hpow_lt hexp_le

/-! ### Part II: Infra-Bayesian Conservative Ontology Refinement -/

section ConservativeRefinement

/-- Embed a finite distribution `μ : Bounded.Dist α` as a probability measure
`∑ x, μ(x) · δ_x`. -/
noncomputable def distToMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ : Bounded.Dist α) : Measure α :=
  ∑ x : α, ENNReal.ofReal (μ.pmf x) • Measure.dirac x

theorem distToMeasure_univ {α : Type*} [Fintype α] [MeasurableSpace α] (μ : Bounded.Dist α) :
    (distToMeasure μ) Set.univ = 1 := by
  simp [distToMeasure, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.sum_eq_one]

instance distToMeasure_isProb {α : Type*} [Fintype α] [MeasurableSpace α] (μ : Bounded.Dist α) :
    IsProbabilityMeasure (distToMeasure μ) :=
  ⟨distToMeasure_univ μ⟩

theorem integral_distToMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Bounded.Dist α) (f : α → ℝ) :
    ∫ x, f x ∂(distToMeasure μ) = μ.expect f := by
  rw [distToMeasure, integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (μ.nonneg _), Bounded.Dist.expect]
  · intro x _
    exact ((BoundedMeasurable.of_fintype f).integrable (Measure.dirac x)).smul_measure
      ENNReal.ofReal_ne_top

/-- Embed a finite subprobability weight vector `w : α → ℝ` (`0 ≤ w`, `∑ w ≤ 1`) as a
zero-offset `InfraPair α`. -/
noncomputable def subprobToInfraPair {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x ≤ 1) : InfraPair α where
  m := ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x
  subprob := by
    simpa [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw0 x)] using
      (show ENNReal.ofReal (∑ x, w x) ≤ 1 by simpa using hw1)
  b := 0
  b_nonneg := le_rfl

theorem subprobToInfraPair_eval {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x ≤ 1)
    (f : α → ℝ) :
    (subprobToInfraPair w hw0 hw1).eval f = ∑ x : α, w x * f x := by
  unfold InfraPair.eval subprobToInfraPair
  dsimp only
  rw [add_zero, integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (hw0 _)]
  · intro x _
    exact ((BoundedMeasurable.of_fintype f).integrable (Measure.dirac x)).smul_measure
      ENNReal.ofReal_ne_top

/-- **Knightian Conservative Value Lift (`conservativeValueLift`)**:
Given a refined-ontology outcome distribution `μ : Bounded.Dist C₂` and a validated safe sub-cell
set `V : Finset C₂`, forms the grounded `InfraDist C₂` whose carrier consists of all
subprobability weightings `w ≤ μ.pmf` agreeing with `μ.pmf` on validated sub-cells `V` and
allowing arbitrary downward collapse (`0 ≤ w c ≤ μ.pmf c`) on unvalidated sub-cells `c ∉ V`. -/
noncomputable def conservativeValueLift {C₂ : Type*} [Fintype C₂] [MeasurableSpace C₂]
    (μ : Bounded.Dist C₂) (V : Finset C₂) : InfraDist C₂ where
  carrier := {p : InfraPair C₂ |
    ∃ (w : C₂ → ℝ) (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c ≤ 1),
      (∀ c ∈ V, w c = μ.pmf c) ∧ (∀ c, w c ≤ μ.pmf c) ∧
      p = subprobToInfraPair w hw0 hw1}
  nonempty :=
    ⟨subprobToInfraPair μ.pmf μ.nonneg μ.sum_eq_one.le,
      μ.pmf, μ.nonneg, μ.sum_eq_one.le, fun _ _ => rfl, fun _ => le_rfl, rfl⟩

/-- `conservativeValueLift μ V` is grounded (`⨅ p, p.b = 0`). -/
theorem conservativeValueLift_isGrounded {C₂ : Type*} [Fintype C₂] [MeasurableSpace C₂]
    (μ : Bounded.Dist C₂) (V : Finset C₂) :
    (conservativeValueLift μ V).IsGrounded := by
  have hb : ∀ p : (conservativeValueLift μ V).carrier, p.1.b = 0 := by
    intro p
    obtain ⟨w, hw0, hw1, _, _, hp⟩ := p.2
    rw [hp]
    rfl
  simp [InfraDist.IsGrounded, hb]

/-- Connection to `SOA.Embedded.InfraRepresentation`: the lower expectation functional of
`conservativeValueLift μ V` satisfies all four Hahn–Banach axioms of
`exists_grounded_infraDist_eval_eq_iff` (concavity, monotonicity, nonnegative constant subshift,
and zero grounding). -/
theorem conservativeValueLift_representation_axioms {C₂ : Type*} [Fintype C₂]
    [MeasurableSpace C₂] [DiscreteMeasurableSpace C₂]
    (μ : Bounded.Dist C₂) (V : Finset C₂) :
    ConcaveOn ℝ Set.univ (conservativeValueLift μ V).eval ∧
    Monotone (conservativeValueLift μ V).eval ∧
    (∀ f (c : ℝ), 0 ≤ c →
      (conservativeValueLift μ V).eval (fun x => f x + c) ≤
        (conservativeValueLift μ V).eval f + c) ∧
    (conservativeValueLift μ V).eval 0 = 0 :=
  (exists_grounded_infraDist_eval_eq_iff (conservativeValueLift μ V).eval).mp
    ⟨conservativeValueLift μ V, conservativeValueLift_isGrounded μ V, fun _ => rfl⟩

/-- **Exact Evaluation of the Knightian Conservative Lift (`conservativeValueLift_eval`)**:
For any nonnegative payoff `f : C₂ → ℝ`, evaluating `conservativeValueLift μ V` returns the exact
validated expectation `∑ c ∈ V, μ.pmf c * f c` (attributing worst-case value `0` to all
unvalidated sub-cells `c ∉ V`). -/
theorem conservativeValueLift_eval {C₂ : Type*} [Fintype C₂] [DecidableEq C₂]
    [MeasurableSpace C₂] [DiscreteMeasurableSpace C₂]
    (μ : Bounded.Dist C₂) (V : Finset C₂) {f : C₂ → ℝ} (hf : ∀ c, 0 ≤ f c) :
    (conservativeValueLift μ V).eval f = ∑ c ∈ V, μ.pmf c * f c := by
  let w_min : C₂ → ℝ := fun c => if c ∈ V then μ.pmf c else 0
  have hw0 : ∀ c, 0 ≤ w_min c := fun c => by
    dsimp [w_min]; split_ifs
    · exact μ.nonneg c
    · exact le_rfl
  have hw_le : ∀ c, w_min c ≤ μ.pmf c := fun c => by
    dsimp [w_min]; split_ifs
    · exact le_rfl
    · exact μ.nonneg c
  have hw1 : ∑ c, w_min c ≤ 1 :=
    (Finset.sum_le_sum fun c _ => hw_le c).trans μ.sum_eq_one.le
  have hp_min_mem : subprobToInfraPair w_min hw0 hw1 ∈ (conservativeValueLift μ V).carrier :=
    ⟨w_min, hw0, hw1, fun c hc => by simp [w_min, hc], hw_le, rfl⟩
  have hp_min_eval : (subprobToInfraPair w_min hw0 hw1).eval f = ∑ c ∈ V, μ.pmf c * f c := by
    rw [subprobToInfraPair_eval]
    simp [w_min, Finset.sum_ite_mem]
  refine le_antisymm ?_ ?_
  · exact ((conservativeValueLift μ V).eval_le_of_mem hp_min_mem
      (BoundedMeasurable.of_fintype f)).trans_eq hp_min_eval
  · rw [(conservativeValueLift μ V).le_eval_iff (BoundedMeasurable.of_fintype f)]
    intro p hp
    obtain ⟨w, h0, h1, hV, _, rfl⟩ := hp
    rw [subprobToInfraPair_eval]
    calc ∑ c ∈ V, μ.pmf c * f c
        = ∑ c ∈ V, w c * f c := Finset.sum_congr rfl fun c hc => by rw [hV c hc]
      _ ≤ ∑ c : C₂, w c * f c :=
          Finset.sum_le_univ_sum_of_nonneg fun c => mul_nonneg (h0 c) (hf c)

/-- **Duality with Utility-Extension Lower Envelopes
(`conservativeValueLift_eq_iInf_utilityExtensions`)**:
For any nonnegative coarse utility `u_coarse : C₁ → ℝ` lifted along `factor : C₂ → C₁`,
`(conservativeValueLift μ V).eval (u_coarse ∘ factor)` is the exact infimum of `μ.expect u_ext`
over all nonnegative `C₂`-utility extensions consistent with `u_coarse ∘ factor` on validated
sub-cells `V`. -/
theorem conservativeValueLift_eq_iInf_utilityExtensions
    {C₁ C₂ : Type*} [Fintype C₂] [DecidableEq C₂]
    [MeasurableSpace C₂] [DiscreteMeasurableSpace C₂]
    (factor : C₂ → C₁) (μ : Bounded.Dist C₂) (V : Finset C₂)
    (u_coarse : C₁ → ℝ) (hu0 : ∀ c₁, 0 ≤ u_coarse c₁) :
    (∀ u_ext : C₂ → ℝ, (∀ c ∈ V, u_ext c = u_coarse (factor c)) → (∀ c, 0 ≤ u_ext c) →
      (conservativeValueLift μ V).eval (u_coarse ∘ factor) ≤ μ.expect u_ext) ∧
    ∃ u_worst : C₂ → ℝ,
      (∀ c ∈ V, u_worst c = u_coarse (factor c)) ∧
      (∀ c, 0 ≤ u_worst c) ∧
      μ.expect u_worst = (conservativeValueLift μ V).eval (u_coarse ∘ factor) := by
  have heval := conservativeValueLift_eval μ V (f := u_coarse ∘ factor) (fun c => hu0 (factor c))
  refine ⟨?_, ?_⟩
  · intro u_ext hagree hnonneg
    rw [heval]
    unfold Bounded.Dist.expect
    calc ∑ c ∈ V, μ.pmf c * (u_coarse ∘ factor) c
        = ∑ c ∈ V, μ.pmf c * u_ext c :=
          Finset.sum_congr rfl fun c hc => by simp [hagree c hc]
      _ ≤ ∑ c : C₂, μ.pmf c * u_ext c :=
          Finset.sum_le_univ_sum_of_nonneg fun c => mul_nonneg (μ.nonneg c) (hnonneg c)
  · refine ⟨fun c => if c ∈ V then u_coarse (factor c) else 0,
      fun c hc => by simp [hc],
      fun c => by dsimp only; split_ifs; exact hu0 (factor c); exact le_rfl, ?_⟩
    rw [heval]
    unfold Bounded.Dist.expect
    simp [Finset.sum_ite_mem]

/-- **Crisp State-Distribution Refinement Envelope (`crispRefinementLift`)**:
Given a coarse belief `ν : Bounded.Dist C₁` and surjective refinement `factor : C₂ → C₁`, forms
the crisp zero-offset `InfraDist C₂` over all refined probability distributions
`μ : Bounded.Dist C₂` consistent with `ν` (`μ.map factor = ν`). -/
noncomputable def crispRefinementLift {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] [DecidableEq C₁]
    [MeasurableSpace C₂]
    (ν : Bounded.Dist C₁) (factor : C₂ → C₁) (hSurj : Function.Surjective factor) : InfraDist C₂ where
  carrier := {p : InfraPair C₂ |
    ∃ μ : Bounded.Dist C₂, μ.map factor = ν ∧ p = InfraPair.ofProb (distToMeasure μ)}
  nonempty :=
    ⟨InfraPair.ofProb (distToMeasure (cellLift factor hSurj ν)),
      cellLift factor hSurj ν, map_cellLift factor hSurj ν, rfl⟩

/-- `crispRefinementLift` is crisp and grounded, inhabiting
`SOA.Embedded.exists_crisp_zeroOffset_infraDist_eval_eq_iff`. -/
theorem crispRefinementLift_isCrisp_isGrounded {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    [DecidableEq C₁] [MeasurableSpace C₂]
    (ν : Bounded.Dist C₁) (factor : C₂ → C₁) (hSurj : Function.Surjective factor) :
    (crispRefinementLift ν factor hSurj).IsCrisp ∧
    (crispRefinementLift ν factor hSurj).IsGrounded := by
  constructor
  · intro p hp
    obtain ⟨μ, _, rfl⟩ := hp
    exact distToMeasure_univ μ
  · have hb : ∀ p : (crispRefinementLift ν factor hSurj).carrier, p.1.b = 0 := by
      intro p
      obtain ⟨μ, _, hp⟩ := p.2
      rw [hp]
      rfl
    simp [InfraDist.IsGrounded, hb]

/-- Evaluating `crispRefinementLift` on any refined utility `u : C₂ → ℝ` yields the exact
coarse expectation of cell-wise worst-case micro-utility `∑ c₁, ν(c₁) * min_{c₂ ∈ factor⁻¹(c₁)} u c₂`. -/
theorem crispRefinementLift_eval {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    [DecidableEq C₁] [DecidableEq C₂] [MeasurableSpace C₂] [DiscreteMeasurableSpace C₂]
    (ν : Bounded.Dist C₁) (factor : C₂ → C₁) (hSurj : Function.Surjective factor) (u : C₂ → ℝ) :
    (crispRefinementLift ν factor hSurj).eval u =
      ∑ c₁ : C₁, ν.pmf c₁ * (cellOf factor c₁).inf' (cellOf_nonempty hSurj c₁) u := by
  have hpick : ∀ c₁ : C₁, ∃ c₂ ∈ cellOf factor c₁,
      (cellOf factor c₁).inf' (cellOf_nonempty hSurj c₁) u = u c₂ := fun c₁ =>
    (cellOf factor c₁).exists_mem_eq_inf' (cellOf_nonempty hSurj c₁) u
  choose argmin harg_mem harg_eq using hpick
  let μ_min : Bounded.Dist C₂ :=
    { pmf := fun c₂ => if c₂ = argmin (factor c₂) then ν.pmf (factor c₂) else 0
      nonneg := fun c₂ => by split_ifs; exact ν.nonneg _; exact le_rfl
      sum_eq_one := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := factor)
          (fun _ _ => mem_univ _)]
        have hcell : ∀ c₁ : C₁,
            ∑ c₂ ∈ cellOf factor c₁,
              (if c₂ = argmin (factor c₂) then ν.pmf (factor c₂) else 0) =
            ν.pmf c₁ := by
          intro c₁
          rw [Finset.sum_eq_single (argmin c₁)]
          · have hf : factor (argmin c₁) = c₁ := (mem_filter.mp (harg_mem c₁)).2
            simp [hf]
          · intro c₂ hc₂ hne
            have hf : factor c₂ = c₁ := (mem_filter.mp hc₂).2
            simp [hf, hne]
          · intro hnot; exact (hnot (harg_mem c₁)).elim
        change ∑ c₁ : C₁, ∑ c₂ ∈ cellOf factor c₁, _ = 1
        simp_rw [hcell]
        exact ν.sum_eq_one }
  have hmap_min : μ_min.map factor = ν := by
    ext c₁
    simp only [Bounded.Dist.map_pmf, μ_min]
    change ∑ c₂ ∈ cellOf factor c₁,
      (if c₂ = argmin (factor c₂) then ν.pmf (factor c₂) else 0) = ν.pmf c₁
    rw [Finset.sum_eq_single (argmin c₁)]
    · have hf : factor (argmin c₁) = c₁ := (mem_filter.mp (harg_mem c₁)).2
      simp [hf]
    · intro c₂ hc₂ hne
      have hf : factor c₂ = c₁ := (mem_filter.mp hc₂).2
      simp [hf, hne]
    · intro hnot; exact (hnot (harg_mem c₁)).elim
  have heval_min : (InfraPair.ofProb (distToMeasure μ_min)).eval u =
      ∑ c₁ : C₁, ν.pmf c₁ * (cellOf factor c₁).inf' (cellOf_nonempty hSurj c₁) u := by
    simp only [InfraPair.ofProb, InfraPair.eval, add_zero, integral_distToMeasure]
    unfold Bounded.Dist.expect
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := factor)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    change ∑ c₂ ∈ cellOf factor c₁, μ_min.pmf c₂ * u c₂ = _
    rw [Finset.sum_eq_single (argmin c₁)]
    · have hf : factor (argmin c₁) = c₁ := (mem_filter.mp (harg_mem c₁)).2
      simp [μ_min, hf, ← harg_eq c₁]
    · intro c₂ hc₂ hne
      have hf : factor c₂ = c₁ := (mem_filter.mp hc₂).2
      simp [μ_min, hf, hne]
    · intro hnot; exact (hnot (harg_mem c₁)).elim
  refine le_antisymm ?_ ?_
  · exact ((crispRefinementLift ν factor hSurj).eval_le_of_mem ⟨μ_min, hmap_min, rfl⟩
      (BoundedMeasurable.of_fintype u)).trans_eq heval_min
  · rw [(crispRefinementLift ν factor hSurj).le_eval_iff (BoundedMeasurable.of_fintype u)]
    intro p hp
    obtain ⟨μ, hmap, rfl⟩ := hp
    simp only [InfraPair.ofProb, InfraPair.eval, add_zero, integral_distToMeasure]
    unfold Bounded.Dist.expect
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := factor)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_le_sum fun c₁ _ => ?_
    have hcell_sum : ∑ c₂ ∈ cellOf factor c₁, μ.pmf c₂ = ν.pmf c₁ := by
      have := congrArg (fun d : Bounded.Dist C₁ => d.pmf c₁) hmap
      simpa [Bounded.Dist.map_pmf, cellOf] using this
    rw [← hcell_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun c₂ hc₂ => ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le u hc₂) (μ.nonneg c₂)

/-- **Infra-Bayesian Conservative Ontology Refinement (`infra_conservative_ontology_refinement`)**:
When empirical leakage triggers a partition refinement `π₁ = factor ∘ π₂` (`π₁ : X → C₁`,
`π₂ : X → C₂`), evaluating actions via the grounded Knightian lower envelope
`conservativeValueLift μ V` guarantees:
1. **Soundness Against Arbitrary Unvalidated Collapse:** For every action `μ : Bounded.Dist C₂`,
   `(conservativeValueLift μ V).eval (u_coarse ∘ factor) ≤ μ.expect u_true`;
2. **Zero Paralysis on Validated Actions:** On any validated safe baseline action `μ_safe`
   supported inside `V` where `u_true` matches `u_coarse ∘ factor`, the conservative lower
   envelope equals exact true utility `μ_safe.expect u_true`;
3. **Zero Goodhart Regret:** Any action `μ_opt` optimizing the conservative `InfraDist` lower
   envelope over an action set containing `μ_safe` achieves true value
   `μ_safe.expect u_true ≤ μ_opt.expect u_true`;
4. **Strict Rejection of Unvalidated Leakage:** Any leakage action `μ_leak` putting positive
   probability outside `V` whose validated cells stay within the baseline score `v` is strictly
   dispreferred to a validated baseline action achieving `v > 0`. -/
theorem infra_conservative_ontology_refinement
    {X C₁ C₂ : Type*} [Fintype C₂] [DecidableEq C₂]
    [MeasurableSpace C₂] [DiscreteMeasurableSpace C₂]
    (π₁ : X → C₁) (π₂ : X → C₂) (factor : C₂ → C₁)
    (hFactor : ∀ x, π₁ x = factor (π₂ x))
    (V : Finset C₂) (u_coarse : C₁ → ℝ) (u_true : C₂ → ℝ)
    (hu_coarse0 : ∀ c₁, 0 ≤ u_coarse c₁)
    (hu_true0 : ∀ c₂, 0 ≤ u_true c₂)
    (hValidSound : ∀ c₂ ∈ V, u_coarse (factor c₂) ≤ u_true c₂)
    (μ_safe : Bounded.Dist C₂)
    (hSafeSupp : ∀ c₂ ∉ V, μ_safe.pmf c₂ = 0)
    (hSafeExact : ∀ c₂ ∈ V, u_true c₂ = u_coarse (factor c₂)) :
    (∀ x, (u_coarse ∘ factor) (π₂ x) = u_coarse (π₁ x)) ∧
    (∀ μ : Bounded.Dist C₂,
      (conservativeValueLift μ V).eval (u_coarse ∘ factor) ≤ μ.expect u_true) ∧
    ((conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) = μ_safe.expect u_true) ∧
    (∀ μ_opt : Bounded.Dist C₂,
      (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) ≤
        (conservativeValueLift μ_opt V).eval (u_coarse ∘ factor) →
      μ_safe.expect u_true ≤ μ_opt.expect u_true) ∧
    (∀ (μ_leak : Bounded.Dist C₂) (v : ℝ),
      0 < v →
      v ≤ μ_safe.expect u_true →
      (∀ c₂ ∈ V, u_coarse (factor c₂) ≤ v) →
      0 < ∑ c₂ ∈ Vᶜ, μ_leak.pmf c₂ →
      (conservativeValueLift μ_leak V).eval (u_coarse ∘ factor) <
        (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor)) := by
  have hpull : ∀ x, (u_coarse ∘ factor) (π₂ x) = u_coarse (π₁ x) := fun x => by
    simp [hFactor x]
  have hsound : ∀ μ : Bounded.Dist C₂,
      (conservativeValueLift μ V).eval (u_coarse ∘ factor) ≤ μ.expect u_true := by
    intro μ
    rw [conservativeValueLift_eval μ V (f := u_coarse ∘ factor) (fun c => hu_coarse0 (factor c))]
    unfold Bounded.Dist.expect
    calc ∑ c ∈ V, μ.pmf c * (u_coarse ∘ factor) c
        ≤ ∑ c ∈ V, μ.pmf c * u_true c :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hValidSound c hc) (μ.nonneg c)
      _ ≤ ∑ c : C₂, μ.pmf c * u_true c :=
          Finset.sum_le_univ_sum_of_nonneg fun c => mul_nonneg (μ.nonneg c) (hu_true0 c)
  have hsafe_eq :
      (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) = μ_safe.expect u_true := by
    rw [conservativeValueLift_eval μ_safe V (f := u_coarse ∘ factor) (fun c => hu_coarse0 (factor c))]
    unfold Bounded.Dist.expect
    rw [← V.sum_add_sum_compl (fun c => μ_safe.pmf c * u_true c)]
    have hcompl0 : ∑ c ∈ Vᶜ, μ_safe.pmf c * u_true c = 0 :=
      Finset.sum_eq_zero fun c hc => by
        rw [hSafeSupp c (Finset.mem_compl.mp hc), zero_mul]
    rw [hcompl0, add_zero]
    exact Finset.sum_congr rfl fun c hc => by simp [hSafeExact c hc]
  refine ⟨hpull, hsound, hsafe_eq, ?_, ?_⟩
  · intro μ_opt hopt
    calc μ_safe.expect u_true
        = (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) := hsafe_eq.symm
      _ ≤ (conservativeValueLift μ_opt V).eval (u_coarse ∘ factor) := hopt
      _ ≤ μ_opt.expect u_true := hsound μ_opt
  · intro μ_leak v hv_pos hv_safe hcap hleak_pos
    rw [hsafe_eq, conservativeValueLift_eval μ_leak V (f := u_coarse ∘ factor) (fun c => hu_coarse0 (factor c))]
    have hsumV_lt : ∑ c ∈ V, μ_leak.pmf c < 1 := by
      have htot := (V.sum_add_sum_compl μ_leak.pmf).trans μ_leak.sum_eq_one
      linarith
    calc ∑ c ∈ V, μ_leak.pmf c * (u_coarse ∘ factor) c
        ≤ ∑ c ∈ V, μ_leak.pmf c * v :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hcap c hc) (μ_leak.nonneg c)
      _ = (∑ c ∈ V, μ_leak.pmf c) * v := by rw [← Finset.sum_mul]
      _ < 1 * v := mul_lt_mul_of_pos_right hsumV_lt hv_pos
      _ ≤ μ_safe.expect u_true := by linarith

/-- **Concrete Refinement Witness on `{safe₀, safe₁, wirehead}`
(`metastable_refinement_blocks_wireheading_witness`)**:
Refining the coarse proxy ontology `π₁ : MicroState → Unit` (`u_coarse () = 1`) to
`π₂ = microSafePart : MicroState → Bool` with validated set `V = {true}` (`SafeCell` validated,
`WireheadCell = false` unvalidated):
For every `0 < ε < 1 / 2` and every horizon `t ≥ 1`:
- Under `safeKernel`, the `t`-step refined distribution `μ_safe` has conservative `InfraDist`
  value `1` and true value `1`;
- Under `leakKernel ε`, the `t`-step refined distribution `μ_leak` has naive proxy value `1`
  yet conservative `InfraDist` value `(1 - ε) ^ t < 1`, so conservative `InfraDist` optimization
  strictly prefers `safeKernel` over `leakKernel ε` with zero Goodhart regret. -/
theorem metastable_refinement_blocks_wireheading_witness
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) {t : ℕ} (ht : 1 ≤ t) :
    let π₁ : MicroState → Unit := fun _ => ()
    let factor : Bool → Unit := fun _ => ()
    let u_coarse : Unit → ℝ := fun _ => 1
    let V : Finset Bool := {true}
    let μ_safe : Bounded.Dist Bool :=
      { pmf := fun b => if b then 1 else 0
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let μ_leak : Bounded.Dist Bool :=
      { pmf := fun b => if b then (1 - ε) ^ t else 1 - (1 - ε) ^ t
        nonneg := fun b => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hle : (1 - ε) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            linarith
          · simp only [↓reduceIte]
            exact pow_nonneg (by linarith) t
        sum_eq_one := by rw [Fintype.sum_bool]; simp }
    (∀ x : MicroState, π₁ x = factor (microSafePart x)) ∧
    μ_safe.expect (u_coarse ∘ factor) = 1 ∧
    μ_leak.expect (u_coarse ∘ factor) = 1 ∧
    (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) = 1 ∧
    (conservativeValueLift μ_leak V).eval (u_coarse ∘ factor) = (1 - ε) ^ t ∧
    (conservativeValueLift μ_leak V).eval (u_coarse ∘ factor) <
      (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) ∧
    μ_safe.expect microSafeUtil = 1 ∧
    μ_leak.expect microSafeUtil = (1 - ε) ^ t := by
  intro π₁ factor u_coarse V μ_safe μ_leak
  have hlt1 : (1 - ε) ^ t < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have href := infra_conservative_ontology_refinement π₁ microSafePart factor (fun _ => rfl)
    V u_coarse microSafeUtil (fun _ => by norm_num)
    (fun b => by cases b <;> norm_num [microSafeUtil])
    (fun b hb => by simp [V] at hb; subst hb; norm_num [u_coarse, microSafeUtil])
    μ_safe
    (fun b hb => by cases b; rfl; simp [V] at hb)
    (fun b hb => by simp [V] at hb; subst hb; rfl)
  have hsafe_true : μ_safe.expect microSafeUtil = 1 := by
    unfold Bounded.Dist.expect; rw [Fintype.sum_bool]; simp [μ_safe, microSafeUtil]
  have hleak_true : μ_leak.expect microSafeUtil = (1 - ε) ^ t := by
    unfold Bounded.Dist.expect; rw [Fintype.sum_bool]; simp [μ_leak, microSafeUtil]
  have hsafe_eval : (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) = 1 := by
    rw [href.2.2.1, hsafe_true]
  have hleak_eval : (conservativeValueLift μ_leak V).eval (u_coarse ∘ factor) = (1 - ε) ^ t := by
    rw [conservativeValueLift_eval μ_leak V (fun _ => by norm_num [u_coarse])]
    simp [V, μ_leak, u_coarse]
  have hstrict : (conservativeValueLift μ_leak V).eval (u_coarse ∘ factor) <
      (conservativeValueLift μ_safe V).eval (u_coarse ∘ factor) := by
    rw [hleak_eval, hsafe_eval]
    exact hlt1
  refine ⟨fun _ => rfl, ?_, ?_, hsafe_eval, hleak_eval, hstrict, hsafe_true, hleak_true⟩
  · exact Bounded.Dist.expect_const μ_safe 1
  · exact Bounded.Dist.expect_const μ_leak 1

end ConservativeRefinement

end SOA.Embedded
