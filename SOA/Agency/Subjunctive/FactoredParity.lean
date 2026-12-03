import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Finite Factored Spaces, Galois Rectangularity, and 3-XOR Parity Obstructions

This module formalizes finite factored spaces (Garrabrant 2021; Garrabrant, Mayer, Wache,
Eisenstat, Lang & Dell 2024, *Factored Space Models*) and proves structural obstructions to
causal/subjunctive trace factoring in the presence of deterministic abstractions and 3-XOR
parity constraints.

## Main definitions

* `abstract`, `concretize`, `IsRectangular`: per-coordinate Galois abstraction and
  concretization on dependent Cartesian products `∀ i : I, F i`.
* `FactoredSpace Ω I F`: a sample space `Ω` equipped with an equivalence `Ω ≃ ∀ i : I, F i`.
* `FactoredSpace.proj`, `FactoredSpace.merge`, `FactoredSpace.Disintegrates`,
  `FactoredSpace.FactorsThroughOn`, `FactoredSpace.Generates`: sub-projections, coordinate
  merges, disintegration `C = C_J × C_{I \ J}`, and conditional generation.
* `FactoredSpace.historyOf`, `FactoredSpace.Orthog`, `FactoredSpace.CondOrthog`: minimal
  generating factor history `H(X | C)` and unconditional/conditional structural orthogonality.
* `prob`, `StatCondIndep`, `StatIndep`: exact finite-space statistical conditional
  independence without division-by-zero degeneracies.
* `ThreeXorWorld`: the 4-element parity-constrained world set
  `{(b, a, e) ∈ Bool³ | b ⊕ a ⊕ e = false}`.

## Main results

* `galoisConnection_abstract_concretize`, `isRectangular_iff_galoisExact`,
  `isRectangular_iff_forall_disintegrates`: Galois characterization of Cartesian product sets
  and equivalence with universal disintegration.
* `FactoredSpace.historyOf_generates`, `FactoredSpace.historyOf_subset_of_generates`,
  `FactoredSpace.historyOf_prod`, `FactoredSpace.condOrthog_comp`: intersection closure of
  generation, minimality of `historyOf`, joint-variable history union, and compositional
  semigraphoid laws.
* `macro_sum_violates_intersection_axiom` & `no_faithful_graphoid_for_macro_abstraction`:
  explicit 2-bit deterministic XOR abstraction where `X ⊥ Z | Y` and `Y ⊥ Z | X` hold under
  both uniform product measure and factored-space orthogonality while `¬ (Z ⊥ (X, Y))`,
  ruling out any Pearlian faithful DAG / graphoid perfect map.
* `three_xor_pairwise_statIndep_not_joint`, `three_xor_trace_factoring_impossibility`,
  `three_xor_cartesian_slice_not_rectangular`, `three_xor_ambient_trace_non_rectangular`,
  and `three_xor_single_pair_orthog_achievable`: full structural obstruction showing that
  3-XOR parity worlds admit pairwise statistical independence yet no finite factored space
  can make even two pairs structurally orthogonal, forcing `H(e) = H(b) ∪ H(a)` and
  destroying rectangularity and conditional orthogonality on every conditional slice (along
  with sharpness showing a single orthogonal pair is achievable).

## References

* S. Garrabrant, *Temporal Inference with Finite Factored Sets*, arXiv:2109.11513 (2021).
* S. Garrabrant, M. G. Mayer, M. Wache, S. Eisenstat, L. Lang, and H. Dell,
  *Factored Space Models: Towards Causality Between Levels of Abstraction*,
  arXiv:2412.02579 (2024).
-/

namespace SOA.Agency.Subjunctive

/-! ### 1. Galois Abstraction-Concretization & Cartesian Rectangularity -/

section GaloisRectangularity

variable {I : Type*} {F : I → Type*}

/-- Per-coordinate projection (Galois abstraction) of a subset `S ⊆ ∏ i, F i`. -/
def abstract (S : Set (∀ i : I, F i)) : ∀ i : I, Set (F i) :=
  fun i => (fun x => x i) '' S

/-- Cartesian box reconstruction (Galois concretization) from per-coordinate fibers `T`. -/
def concretize (T : ∀ i : I, Set (F i)) : Set (∀ i : I, F i) :=
  {x | ∀ i, x i ∈ T i}

/-- A subset `S ⊆ ∏ i, F i` is **rectangular** (a Cartesian product set) if it equals the
concretization of some family of per-coordinate subsets `T`. -/
def IsRectangular (S : Set (∀ i : I, F i)) : Prop :=
  ∃ T : ∀ i : I, Set (F i), S = concretize T

/-- `abstract` and `concretize` form an exact Galois connection between subsets of `∏ i, F i`
and coordinatewise families of subsets. -/
theorem galoisConnection_abstract_concretize :
    GaloisConnection (abstract (I := I) (F := F)) (concretize (I := I) (F := F)) := by
  intro S T
  constructor
  · intro h x hx i
    exact h i ⟨x, hx, rfl⟩
  · intro h i y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h hx i

theorem subset_concretize_abstract (S : Set (∀ i : I, F i)) :
    S ⊆ concretize (abstract S) :=
  galoisConnection_abstract_concretize.le_u_l S

theorem abstract_concretize_subset (T : ∀ i : I, Set (F i)) :
    abstract (concretize T) ≤ T :=
  galoisConnection_abstract_concretize.l_u_le T

/-- When every fiber `T i` is nonempty, `abstract (concretize T) = T`. -/
theorem abstract_concretize_eq_of_nonempty {T : ∀ i : I, Set (F i)}
    (hT : ∀ i, (T i).Nonempty) :
    abstract (concretize T) = T := by
  funext i
  apply Set.Subset.antisymm (abstract_concretize_subset T i)
  intro y hy
  classical
  let witness : ∀ j : I, F j := fun j => if h : j = i then h ▸ y else (hT j).choose
  refine ⟨witness, fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h
      simpa [witness] using hy
    · simp only [witness, h, ↓reduceDIte]
      exact (hT j).choose_spec
  · simp [witness]

/-- **Galois Rectangularity Characterization**: per-coordinate abstraction-concretization is
lossless on `S` if and only if `S` is a Cartesian product set. -/
theorem isRectangular_iff_galoisExact (S : Set (∀ i : I, F i)) :
    IsRectangular S ↔ concretize (abstract S) = S := by
  constructor
  · rintro ⟨T, rfl⟩
    apply Set.Subset.antisymm
    · intro x hx i
      rcases hx i with ⟨y, hy, hyx⟩
      exact hyx ▸ hy i
    · exact subset_concretize_abstract (concretize T)
  · intro h
    exact ⟨abstract S, h.symm⟩

end GaloisRectangularity

/-! ### 2. Finite Factored Spaces, Disintegration, and Minimal History -/

/-- A **factored space** identifies a sample space `Ω` with a dependent Cartesian product
`∀ i : I, F i` of independent background factors. -/
structure FactoredSpace (Ω : Type*) (I : Type*) (F : I → Type*) where
  /-- Bijection identifying states `ω : Ω` with factor tuples `∀ i : I, F i`. -/
  equiv : Ω ≃ ∀ i : I, F i

namespace FactoredSpace

/-- Canonical factored space on a dependent product type `∀ i : I, F i`. -/
def ofPi (I : Type*) (F : I → Type*) : FactoredSpace (∀ i : I, F i) I F where
  equiv := Equiv.refl _

/-- Canonical 2-factor space on a binary product `A × B`, indexed by `Bool`
(`false ↦ A`, `true ↦ B`). -/
def ofProd.{u} (A B : Type u) : FactoredSpace (A × B) Bool (fun b => if b then B else A) where
  equiv :=
    { toFun := fun p b => match b with | false => p.1 | true => p.2
      invFun := fun f => (f false, f true)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by funext b; cases b <;> rfl }

section Operations

variable {Ω I : Type*} {F : I → Type*} (FS : FactoredSpace Ω I F)

/-- Projection onto a single factor coordinate `i : I`. -/
def coord (i : I) (ω : Ω) : F i :=
  FS.equiv ω i

/-- Projection onto a finite subset of factors `J : Finset I`. -/
def proj (J : Finset I) (ω : Ω) : ∀ j : J, F j.1 :=
  fun j => FS.equiv ω j.1

/-- Splice/merge of two states `ω₁, ω₂ : Ω` along `J : Finset I`: takes coordinates in `J`
from `ω₁` and coordinates outside `J` from `ω₂`. -/
def merge [DecidableEq I] (J : Finset I) (ω₁ ω₂ : Ω) : Ω :=
  FS.equiv.symm fun i => if i ∈ J then FS.equiv ω₁ i else FS.equiv ω₂ i

@[simp] theorem equiv_merge [DecidableEq I] (J : Finset I) (ω₁ ω₂ : Ω) (i : I) :
    FS.equiv (FS.merge J ω₁ ω₂) i = if i ∈ J then FS.equiv ω₁ i else FS.equiv ω₂ i := by
  simp [merge]

@[simp] theorem proj_merge_left [DecidableEq I] (J : Finset I) (ω₁ ω₂ : Ω) :
    FS.proj J (FS.merge J ω₁ ω₂) = FS.proj J ω₁ := by
  funext ⟨i, hi⟩
  simp [proj, hi]

@[simp] theorem merge_empty [DecidableEq I] (ω₁ ω₂ : Ω) :
    FS.merge ∅ ω₁ ω₂ = ω₂ := by
  apply FS.equiv.injective
  funext i
  simp [merge]

@[simp] theorem merge_univ [Fintype I] [DecidableEq I] (ω₁ ω₂ : Ω) :
    FS.merge Finset.univ ω₁ ω₂ = ω₁ := by
  apply FS.equiv.injective
  funext i
  simp [merge]

theorem merge_compl [Fintype I] [DecidableEq I] (J : Finset I) (ω₁ ω₂ : Ω) :
    FS.merge Jᶜ ω₁ ω₂ = FS.merge J ω₂ ω₁ := by
  apply FS.equiv.injective
  funext i
  by_cases hi : i ∈ J <;> simp [hi]

theorem merge_inter [DecidableEq I] (J K : Finset I) (ω₁ ω₂ : Ω) :
    FS.merge (J ∩ K) ω₁ ω₂ = FS.merge J (FS.merge K ω₁ ω₂) ω₂ := by
  apply FS.equiv.injective
  funext i
  by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K <;> simp [hJ, hK]

theorem merge_union [DecidableEq I] (J K : Finset I) (ω₁ ω₂ : Ω) :
    FS.merge (J ∪ K) ω₁ ω₂ = FS.merge J ω₁ (FS.merge K ω₁ ω₂) := by
  apply FS.equiv.injective
  funext i
  by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K <;> simp [hJ, hK]

/-- Factor subset `J` **disintegrates** event `C ⊆ Ω` (`C = C_J × C_{I \ J}`) iff `C` is
closed under splicing coordinates on `J` from one member of `C` with coordinates off `J`
from another. -/
def Disintegrates [DecidableEq I] (C : Set Ω) (J : Finset I) : Prop :=
  ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, FS.merge J ω₁ ω₂ ∈ C

/-- Characterization of `Disintegrates` in projection-product form `C = C_J × C_{I \ J}`. -/
theorem disintegrates_iff_prod [Fintype I] [DecidableEq I] (C : Set Ω) (J : Finset I) :
    FS.Disintegrates C J ↔
      C = {ω | (∃ ω₁ ∈ C, FS.proj J ω = FS.proj J ω₁) ∧
               (∃ ω₂ ∈ C, FS.proj Jᶜ ω = FS.proj Jᶜ ω₂)} := by
  constructor
  · intro hD
    ext ω
    constructor
    · intro hω
      exact ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩
    · rintro ⟨⟨ω₁, hω₁, h1⟩, ⟨ω₂, hω₂, h2⟩⟩
      have heq : ω = FS.merge J ω₁ ω₂ := by
        apply FS.equiv.injective
        funext i
        by_cases hi : i ∈ J
        · have := congrFun h1 ⟨i, hi⟩
          simpa [proj, hi] using this
        · have := congrFun h2 ⟨i, Finset.mem_compl.2 hi⟩
          simpa [proj, hi] using this
      rw [heq]
      exact hD ω₁ hω₁ ω₂ hω₂
  · intro hC ω₁ hω₁ ω₂ hω₂
    rw [hC]
    refine ⟨⟨ω₁, hω₁, ?_⟩, ⟨ω₂, hω₂, ?_⟩⟩
    · funext ⟨i, hi⟩; simp [proj, hi]
    · funext ⟨i, hi⟩; simp [proj, Finset.mem_compl.1 hi]

theorem disintegrates_empty [DecidableEq I] (C : Set Ω) :
    FS.Disintegrates C ∅ := by
  intro ω₁ _ ω₂ hω₂
  simpa using hω₂

theorem disintegrates_univ [Fintype I] [DecidableEq I] (C : Set Ω) :
    FS.Disintegrates C Finset.univ := by
  intro ω₁ hω₁ ω₂ _
  simpa using hω₁

theorem disintegrates_setUniv [DecidableEq I] (J : Finset I) :
    FS.Disintegrates Set.univ J :=
  fun _ _ _ _ => trivial

theorem disintegrates_compl [Fintype I] [DecidableEq I] {C : Set Ω} {J : Finset I}
    (hJ : FS.Disintegrates C J) :
    FS.Disintegrates C Jᶜ := by
  intro ω₁ hω₁ ω₂ hω₂
  rw [FS.merge_compl]
  exact hJ ω₂ hω₂ ω₁ hω₁

theorem disintegrates_inter [DecidableEq I] {C : Set Ω} {J K : Finset I}
    (hJ : FS.Disintegrates C J) (hK : FS.Disintegrates C K) :
    FS.Disintegrates C (J ∩ K) := by
  intro ω₁ hω₁ ω₂ hω₂
  rw [FS.merge_inter]
  exact hJ _ (hK ω₁ hω₁ ω₂ hω₂) ω₂ hω₂

theorem disintegrates_union [DecidableEq I] {C : Set Ω} {J K : Finset I}
    (hJ : FS.Disintegrates C J) (hK : FS.Disintegrates C K) :
    FS.Disintegrates C (J ∪ K) := by
  intro ω₁ hω₁ ω₂ hω₂
  rw [FS.merge_union]
  exact hJ ω₁ hω₁ _ (hK ω₁ hω₁ ω₂ hω₂)

/-- Observable `X : Ω → α` **factors through** factor subset `J` on event `C` if agreement on
the `J`-coordinates forces agreement of `X` throughout `C`. -/
def FactorsThroughOn {α : Type*} (J : Finset I) (C : Set Ω) (X : Ω → α) : Prop :=
  ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, FS.proj J ω₁ = FS.proj J ω₂ → X ω₁ = X ω₂

/-- Equivalence between `FactorsThroughOn` and existence of a deterministic factoring map
`f : (∀ j : J, F j.1) → α` (when `α` is nonempty). -/
theorem factorsThroughOn_iff_exists_fun {α : Type*} [Nonempty α]
    (J : Finset I) (C : Set Ω) (X : Ω → α) :
    FS.FactorsThroughOn J C X ↔
      ∃ f : (∀ j : J, F j.1) → α, ∀ ω ∈ C, X ω = f (FS.proj J ω) := by
  classical
  constructor
  · intro hF
    refine ⟨fun u => if h : ∃ ω ∈ C, FS.proj J ω = u then X h.choose else Classical.arbitrary α,
      fun ω hω => ?_⟩
    have hex : ∃ ω' ∈ C, FS.proj J ω' = FS.proj J ω := ⟨ω, hω, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hF ω hω hex.choose hex.choose_spec.1 hex.choose_spec.2.symm
  · rintro ⟨f, hf⟩ ω₁ hω₁ ω₂ hω₂ hproj
    rw [hf ω₁ hω₁, hf ω₂ hω₂, hproj]

/-- Factor subset `J` **generates** `X` given `C` (Garrabrant et al. Def. 4.6) iff `J`
disintegrates `C` and `X` factors through `J` on `C`. -/
def Generates [DecidableEq I] {α : Type*} (J : Finset I) (C : Set Ω) (X : Ω → α) : Prop :=
  FS.Disintegrates C J ∧ FS.FactorsThroughOn J C X

theorem generates_univ [Fintype I] [DecidableEq I] {α : Type*} (C : Set Ω) (X : Ω → α) :
    FS.Generates Finset.univ C X := by
  refine ⟨FS.disintegrates_univ C, fun ω₁ _ ω₂ _ hproj => ?_⟩
  have heq : ω₁ = ω₂ := by
    apply FS.equiv.injective
    funext i
    exact congrFun hproj ⟨i, Finset.mem_univ i⟩
  rw [heq]

/-- **Intersection Closure of Generation** (Garrabrant et al. Lemma A.2): if both `J` and `K`
generate `X` given `C`, then `J ∩ K` also generates `X` given `C`. -/
theorem generates_inter [DecidableEq I] {α : Type*} {J K : Finset I} {C : Set Ω} {X : Ω → α}
    (hJ : FS.Generates J C X) (hK : FS.Generates K C X) :
    FS.Generates (J ∩ K) C X := by
  refine ⟨FS.disintegrates_inter hJ.1 hK.1, fun ω₁ hω₁ ω₂ hω₂ hproj => ?_⟩
  let ω₃ := FS.merge J ω₁ ω₂
  have hω₃ : ω₃ ∈ C := hJ.1 ω₁ hω₁ ω₂ hω₂
  have h13 : X ω₁ = X ω₃ := by
    apply hJ.2 ω₁ hω₁ ω₃ hω₃
    funext ⟨i, hi⟩
    simp [ω₃, proj, hi]
  have h32 : X ω₃ = X ω₂ := by
    apply hK.2 ω₃ hω₃ ω₂ hω₂
    funext ⟨i, hi⟩
    by_cases hiJ : i ∈ J
    · have := congrFun hproj ⟨i, Finset.mem_inter.2 ⟨hiJ, hi⟩⟩
      simpa [ω₃, proj, hiJ] using this
    · simp [ω₃, proj, hiJ]
  exact h13.trans h32

/-- **Minimal History `H(X | C)`** (Garrabrant et al. Def. 4.6): the intersection of all
factor subsets `J : Finset I` generating `X` given `C`. -/
noncomputable def historyOf [Fintype I] [DecidableEq I] {α : Type*}
    (C : Set Ω) (X : Ω → α) : Finset I := by
  classical
  exact Finset.univ.filter fun i : I => ∀ J : Finset I, FS.Generates J C X → i ∈ J

theorem mem_historyOf [Fintype I] [DecidableEq I] {α : Type*}
    {C : Set Ω} {X : Ω → α} {i : I} :
    i ∈ FS.historyOf C X ↔ ∀ J : Finset I, FS.Generates J C X → i ∈ J := by
  classical
  simp [historyOf]

theorem historyOf_subset_of_generates [Fintype I] [DecidableEq I] {α : Type*}
    {J : Finset I} {C : Set Ω} {X : Ω → α} (hJ : FS.Generates J C X) :
    FS.historyOf C X ⊆ J :=
  fun _ hi => (FS.mem_historyOf.1 hi) J hJ

private theorem generates_filter_forall [Fintype I] [DecidableEq I] {α : Type*}
    {C : Set Ω} {X : Ω → α} (S : Finset (Finset I))
    (hS : ∀ J ∈ S, FS.Generates J C X) :
    FS.Generates (Finset.univ.filter fun i : I => ∀ J ∈ S, i ∈ J) C X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using FS.generates_univ C X
  | @insert J S hJS ih =>
    have hJ : FS.Generates J C X := hS J (Finset.mem_insert_self J S)
    have hRest : FS.Generates (Finset.univ.filter fun i : I => ∀ K ∈ S, i ∈ K) C X :=
      ih fun K hK => hS K (Finset.mem_insert_of_mem hK)
    have heq :
        (Finset.univ.filter fun i : I => ∀ K ∈ insert J S, i ∈ K) =
          J ∩ (Finset.univ.filter fun i : I => ∀ K ∈ S, i ∈ K) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_inter, forall_eq_or_imp]
    rw [heq]
    exact FS.generates_inter hJ hRest

/-- **Minimality of History** (Garrabrant et al. Lemma 4.7): `FS.historyOf C X` itself
generates `X` given `C` (so it both disintegrates `C` and factors `X` on `C`). -/
theorem historyOf_generates [Fintype I] [DecidableEq I] {α : Type*}
    (C : Set Ω) (X : Ω → α) :
    FS.Generates (FS.historyOf C X) C X := by
  classical
  let S : Finset (Finset I) := Finset.univ.filter fun J => FS.Generates J C X
  have heq : FS.historyOf C X = Finset.univ.filter fun i : I => ∀ J ∈ S, i ∈ J := by
    ext i
    simp [historyOf, S]
  rw [heq]
  exact FS.generates_filter_forall S fun J hJ => (Finset.mem_filter.1 hJ).2

theorem historyOf_disintegrates [Fintype I] [DecidableEq I] {α : Type*}
    (C : Set Ω) (X : Ω → α) :
    FS.Disintegrates C (FS.historyOf C X) :=
  (FS.historyOf_generates C X).1

theorem historyOf_factors [Fintype I] [DecidableEq I] {α : Type*}
    (C : Set Ω) (X : Ω → α) :
    FS.FactorsThroughOn (FS.historyOf C X) C X :=
  (FS.historyOf_generates C X).2

theorem historyOf_eq_iff [Fintype I] [DecidableEq I] {α : Type*}
    {C : Set Ω} {X : Ω → α} {J : Finset I} :
    FS.historyOf C X = J ↔ FS.Generates J C X ∧ ∀ K, FS.Generates K C X → J ⊆ K := by
  constructor
  · rintro rfl
    exact ⟨FS.historyOf_generates C X, fun _ hK => FS.historyOf_subset_of_generates hK⟩
  · rintro ⟨hJ, hmin⟩
    exact Finset.Subset.antisymm (FS.historyOf_subset_of_generates hJ)
      (hmin _ (FS.historyOf_generates C X))

/-- Deterministic derivation monotonicity: if `Y` is determined by `X` on `C`, then
`H(Y | C) ⊆ H(X | C)`. -/
theorem historyOf_subset_of_derivedOn [Fintype I] [DecidableEq I] {α β : Type*}
    {C : Set Ω} {X : Ω → α} {Y : Ω → β}
    (hder : ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, X ω₁ = X ω₂ → Y ω₁ = Y ω₂) :
    FS.historyOf C Y ⊆ FS.historyOf C X := by
  apply FS.historyOf_subset_of_generates
  exact ⟨FS.historyOf_disintegrates C X,
    fun ω₁ hω₁ ω₂ hω₂ hproj => hder ω₁ hω₁ ω₂ hω₂ (FS.historyOf_factors C X ω₁ hω₁ ω₂ hω₂ hproj)⟩

/-- **History of a Joint Variable** (Garrabrant et al. Lemma 4.8):
`H((X, Y) | C) = H(X | C) ∪ H(Y | C)`. -/
theorem historyOf_prod [Fintype I] [DecidableEq I] {α β : Type*}
    (C : Set Ω) (X : Ω → α) (Y : Ω → β) :
    FS.historyOf C (fun ω => (X ω, Y ω)) = FS.historyOf C X ∪ FS.historyOf C Y := by
  apply Finset.Subset.antisymm
  · apply FS.historyOf_subset_of_generates
    refine ⟨FS.disintegrates_union (FS.historyOf_disintegrates C X)
      (FS.historyOf_disintegrates C Y), fun ω₁ hω₁ ω₂ hω₂ hproj => Prod.ext ?_ ?_⟩
    · apply FS.historyOf_factors C X ω₁ hω₁ ω₂ hω₂
      funext ⟨i, hi⟩
      exact congrFun hproj ⟨i, Finset.mem_union_left _ hi⟩
    · apply FS.historyOf_factors C Y ω₁ hω₁ ω₂ hω₂
      funext ⟨i, hi⟩
      exact congrFun hproj ⟨i, Finset.mem_union_right _ hi⟩
  · exact Finset.union_subset
      (FS.historyOf_subset_of_derivedOn fun _ _ _ _ h => congrArg Prod.fst h)
      (FS.historyOf_subset_of_derivedOn fun _ _ _ _ h => congrArg Prod.snd h)

/-- `H(X | C) = ∅` if and only if `X` is constant on `C`. -/
theorem historyOf_eq_empty_iff [Fintype I] [DecidableEq I] {α : Type*}
    (C : Set Ω) (X : Ω → α) :
    FS.historyOf C X = ∅ ↔ ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, X ω₁ = X ω₂ := by
  constructor
  · intro hemp ω₁ hω₁ ω₂ hω₂
    have hf := FS.historyOf_factors C X
    rw [hemp] at hf
    exact hf ω₁ hω₁ ω₂ hω₂ (funext fun ⟨_, hi⟩ => False.elim (Finset.notMem_empty _ hi))
  · intro hconst
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hsub := FS.historyOf_subset_of_generates (J := ∅)
      ⟨FS.disintegrates_empty C, fun ω₁ hω₁ ω₂ hω₂ _ => hconst ω₁ hω₁ ω₂ hω₂⟩
    exact Finset.notMem_empty i (hsub hi)

/-- Non-constancy on `C` guarantees a nonempty minimal history. -/
theorem historyOf_nonempty_of_exists_ne [Fintype I] [DecidableEq I] {α : Type*}
    {C : Set Ω} {X : Ω → α} {ω₁ ω₂ : Ω}
    (hω₁ : ω₁ ∈ C) (hω₂ : ω₂ ∈ C) (hne : X ω₁ ≠ X ω₂) :
    (FS.historyOf C X).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  exact hne ((FS.historyOf_eq_empty_iff C X).1 hemp ω₁ hω₁ ω₂ hω₂)

/-- On a factored space with nonempty fibers and nontrivial fiber `F i`, the unconditional
history of coordinate `i` is the singleton `{i}`. -/
theorem historyOf_coord [Fintype I] [DecidableEq I]
    (hNe : ∀ j : I, Nonempty (F j)) (i : I) [Nontrivial (F i)] :
    FS.historyOf Set.univ (FS.coord i) = {i} := by
  have hgen : FS.Generates {i} Set.univ (FS.coord i) := by
    refine ⟨FS.disintegrates_setUniv {i}, fun ω₁ _ ω₂ _ hproj => ?_⟩
    exact congrFun hproj ⟨i, Finset.mem_singleton_self i⟩
  have hsub : FS.historyOf Set.univ (FS.coord i) ⊆ {i} :=
    FS.historyOf_subset_of_generates hgen
  obtain ⟨a, b, hab⟩ := exists_pair_ne (F i)
  let base : ∀ j : I, F j := fun j => Classical.choice (hNe j)
  let ω₁ := FS.equiv.symm (Function.update base i a)
  let ω₂ := FS.equiv.symm (Function.update base i b)
  have hne : FS.coord i ω₁ ≠ FS.coord i ω₂ := by
    simpa [coord, ω₁, ω₂] using hab
  have hnonempty := FS.historyOf_nonempty_of_exists_ne (Set.mem_univ ω₁) (Set.mem_univ ω₂) hne
  rcases Finset.subset_singleton_iff.1 hsub with hemp | hsing
  · exact False.elim (hnonempty.ne_empty hemp)
  · exact hsing

/-- Unconditional structural orthogonality `X ⊥_Ω Y`: disjoint unconditional histories. -/
def Orthog [Fintype I] [DecidableEq I] {α β : Type*} (X : Ω → α) (Y : Ω → β) : Prop :=
  Disjoint (FS.historyOf Set.univ X) (FS.historyOf Set.univ Y)

/-- Conditional structural orthogonality `X ⊥_Ω Y | Z` (Garrabrant et al. Def. 4.10):
disjoint minimal histories on every level set `{ω | Z ω = z}`. -/
def CondOrthog [Fintype I] [DecidableEq I] {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ z : γ, Disjoint (FS.historyOf {ω | Z ω = z} X) (FS.historyOf {ω | Z ω = z} Y)

theorem orthog_iff_inter_eq_empty [Fintype I] [DecidableEq I] {α β : Type*}
    (X : Ω → α) (Y : Ω → β) :
    FS.Orthog X Y ↔ FS.historyOf Set.univ X ∩ FS.historyOf Set.univ Y = ∅ :=
  Finset.disjoint_iff_inter_eq_empty

theorem orthog_iff_condOrthog_unit [Fintype I] [DecidableEq I] {α β : Type*}
    (X : Ω → α) (Y : Ω → β) :
    FS.Orthog X Y ↔ FS.CondOrthog X Y (fun _ => ()) := by
  simp [Orthog, CondOrthog]

theorem condOrthog_symm [Fintype I] [DecidableEq I] {α β γ : Type*}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : FS.CondOrthog X Y Z) :
    FS.CondOrthog Y X Z :=
  fun z => (h z).symm

theorem condOrthog_decomp [Fintype I] [DecidableEq I] {α β γ δ : Type*}
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    (h : FS.CondOrthog X (fun ω => (Y ω, W ω)) Z) :
    FS.CondOrthog X Y Z := by
  intro z
  have hz := h z
  rw [FS.historyOf_prod] at hz
  exact (Finset.disjoint_union_right.1 hz).1

/-- Composition axiom for structural orthogonality (Garrabrant et al. Lemma B.1). -/
theorem condOrthog_comp [Fintype I] [DecidableEq I] {α β γ δ : Type*}
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    (hXY : FS.CondOrthog X Y Z) (hXW : FS.CondOrthog X W Z) :
    FS.CondOrthog X (fun ω => (Y ω, W ω)) Z := by
  intro z
  rw [FS.historyOf_prod]
  exact Finset.disjoint_union_right.2 ⟨hXY z, hXW z⟩

end Operations

end FactoredSpace

/-- Connection between Galois rectangularity and universal disintegration on `∏ i, F i`:
a nonempty subset (or any subset when `I` is nonempty) is rectangular iff every `J : Finset I`
disintegrates it. -/
theorem isRectangular_iff_forall_disintegrates {I : Type*} [Fintype I] [DecidableEq I]
    {F : I → Type*} {S : Set (∀ i : I, F i)} (hne : S.Nonempty ∨ Nonempty I) :
    IsRectangular S ↔ ∀ J : Finset I, (FactoredSpace.ofPi I F).Disintegrates S J := by
  constructor
  · rintro ⟨T, rfl⟩ J x₁ hx₁ x₂ hx₂ i
    by_cases hi : i ∈ J
    · simpa [FactoredSpace.ofPi, FactoredSpace.merge, hi] using hx₁ i
    · simpa [FactoredSpace.ofPi, FactoredSpace.merge, hi] using hx₂ i
  · intro hD
    rw [isRectangular_iff_galoisExact]
    apply Set.Subset.antisymm _ (subset_concretize_abstract S)
    intro x hx
    rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · rcases hne with ⟨_, hmem⟩ | ⟨⟨i₀⟩⟩
      · exact False.elim hmem
      · rcases hx i₀ with ⟨_, hmem, _⟩
        exact False.elim hmem
    · have hbuild : ∀ K : Finset I, ∃ z ∈ S, ∀ i ∈ K, z i = x i := by
        intro K
        induction K using Finset.induction_on with
        | empty => exact ⟨z₀, hz₀, fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
        | @insert j K hj ih =>
          obtain ⟨z, hz, hzK⟩ := ih
          obtain ⟨y, hy, hyj⟩ := hx j
          refine ⟨(FactoredSpace.ofPi I F).merge {j} y z, hD {j} y hy z hz, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | hiK
          · simpa [FactoredSpace.ofPi, FactoredSpace.merge] using hyj
          · have hij : i ≠ j := fun heq => hj (heq ▸ hiK)
            simpa [FactoredSpace.ofPi, FactoredSpace.merge, hij] using hzK i hiK
      obtain ⟨z, hz, hzuniv⟩ := hbuild Finset.univ
      have hzx : z = x := funext fun i => hzuniv i (Finset.mem_univ i)
      exact hzx ▸ hz

/-! ### 3. Finite Statistical Conditional Independence & DAG Intersection Failure -/

/-- Event probability under a finite mass function `P : Ω → ℝ`. -/
def prob {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω ∈ Finset.univ.filter E, P ω

/-- Exact finite-space statistical conditional independence `X ⊥_P Y | Z`:
`P(X = x, Y = y, Z = z) * P(Z = z) = P(X = x, Z = z) * P(Y = y, Z = z)` for all `(x, y, z)`. -/
def StatCondIndep {Ω α β γ : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z,
    prob P (fun ω => X ω = x ∧ Y ω = y ∧ Z ω = z) * prob P (fun ω => Z ω = z) =
    prob P (fun ω => X ω = x ∧ Z ω = z) * prob P (fun ω => Y ω = y ∧ Z ω = z)

/-- Unconditional statistical independence `X ⊥_P Y`. -/
def StatIndep {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  StatCondIndep P X Y (fun _ => ())

theorem statCondIndep_symm {Ω α β γ : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : StatCondIndep P X Y Z) :
    StatCondIndep P Y X Z := by
  intro y x z
  have h' := h x y z
  simp only [prob] at h' ⊢
  rw [show Finset.univ.filter (fun ω => Y ω = y ∧ X ω = x ∧ Z ω = z) =
      Finset.univ.filter (fun ω => X ω = x ∧ Y ω = y ∧ Z ω = z) by ext ω; simp [and_left_comm]]
  linarith

/-- Uniform product measure on the 2-bit space `Bool × Bool`. -/
noncomputable def unifTwoBit : Bool × Bool → ℝ := fun _ => (1 : ℝ) / 4

/-- Micro-level state `X = (X₁, X₂)`. -/
def macroX : Bool × Bool → Bool × Bool := id

/-- Deterministic macro-level XOR abstraction `Y = X₁ ⊕ X₂`. -/
def macroY : Bool × Bool → Bool := fun w => xor w.1 w.2

/-- Downstream deterministic macro-observable `Z = Y`. -/
def macroZ : Bool × Bool → Bool := macroY

/-- **Failure of the Pearlian DAG Intersection Axiom on Macro-Abstractions**
(Garrabrant et al. 2024, §3): on the 2-bit uniform product space `Bool × Bool` with
`X = (X₁, X₂)`, `Y = xor X₁ X₂`, and `Z = Y`:
1. `X ⊥ Z | Y` and `Y ⊥ Z | X` hold both statistically (`StatCondIndep unifTwoBit`) and
   structurally (`FactoredSpace.ofProd.CondOrthog`);
2. yet `Z` is NOT independent of `(X, Y)` (neither statistically nor structurally). -/
theorem macro_sum_violates_intersection_axiom :
    StatCondIndep unifTwoBit macroX macroZ macroY ∧
    StatCondIndep unifTwoBit macroY macroZ macroX ∧
    ¬ StatIndep unifTwoBit macroZ (fun w => (macroX w, macroY w)) ∧
    (FactoredSpace.ofProd Bool Bool).CondOrthog macroX macroZ macroY ∧
    (FactoredSpace.ofProd Bool Bool).CondOrthog macroY macroZ macroX ∧
    ¬ (FactoredSpace.ofProd Bool Bool).Orthog macroZ (fun w => (macroX w, macroY w)) := by
  let FS := FactoredSpace.ofProd Bool Bool
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x z y
    unfold prob unifTwoBit macroX macroZ macroY
    repeat rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, id_eq]
    rcases x with ⟨x1, x2⟩
    cases x1 <;> cases x2 <;> cases z <;> cases y <;> norm_num
  · intro y z x
    unfold prob unifTwoBit macroX macroZ macroY
    repeat rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, id_eq]
    rcases x with ⟨x1, x2⟩
    cases x1 <;> cases x2 <;> cases z <;> cases y <;> norm_num
  · intro hind
    have h0 := hind false ((false, false), false) ()
    unfold prob unifTwoBit macroX macroZ macroY at h0
    repeat rw [Finset.sum_filter] at h0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, id_eq] at h0
    norm_num at h0
  · intro y
    have hZ : FS.historyOf {w | macroY w = y} macroZ = ∅ :=
      (FS.historyOf_eq_empty_iff _ _).2 fun w₁ hw₁ w₂ hw₂ => by
        change macroY w₁ = macroY w₂
        exact hw₁.trans hw₂.symm
    rw [hZ]
    exact Finset.disjoint_empty_right _
  · intro x
    have hZ : FS.historyOf {w | macroX w = x} macroZ = ∅ :=
      (FS.historyOf_eq_empty_iff _ _).2 fun w₁ hw₁ w₂ hw₂ => by
        have h12 : w₁ = w₂ := hw₁.trans hw₂.symm
        rw [h12]
    rw [hZ]
    exact Finset.disjoint_empty_right _
  · intro horth
    have hZne : (FS.historyOf Set.univ macroZ).Nonempty :=
      FS.historyOf_nonempty_of_exists_ne (Set.mem_univ (false, false))
        (Set.mem_univ (false, true)) (by decide)
    have hsub : FS.historyOf Set.univ macroZ ⊆
        FS.historyOf Set.univ (fun w => (macroX w, macroY w)) :=
      FS.historyOf_subset_of_derivedOn fun _ _ _ _ h => congrArg Prod.snd h
    obtain ⟨i, hi⟩ := hZne
    exact Finset.disjoint_left.1 horth hi (hsub hi)

/-- **No Faithful Pearlian Graphoid Exists for Deterministic Macro-Abstractions**:
any ternary independence relation `R` (such as d-separation in a causal DAG) satisfying the
graphoid intersection axiom `(R Z X Y ∧ R Z Y X → R Z (X, Y))` cannot be a faithful
perfect map of the 2-bit deterministic abstraction `(macroX, macroY, macroZ)`. -/
theorem no_faithful_graphoid_for_macro_abstraction
    (dSep_ZX_Y dSep_ZY_X dSep_Z_XY : Prop)
    (hIntersection : dSep_ZX_Y → dSep_ZY_X → dSep_Z_XY)
    (hFaithful_ZX_Y : dSep_ZX_Y ↔ StatCondIndep unifTwoBit macroZ macroX macroY)
    (hFaithful_ZY_X : dSep_ZY_X ↔ StatCondIndep unifTwoBit macroZ macroY macroX)
    (hFaithful_Z_XY : dSep_Z_XY ↔ StatIndep unifTwoBit macroZ (fun w => (macroX w, macroY w))) :
    False := by
  obtain ⟨h1, h2, h3, _, _, _⟩ := macro_sum_violates_intersection_axiom
  have hzxy : dSep_Z_XY :=
    hIntersection (hFaithful_ZX_Y.2 (statCondIndep_symm h1))
      (hFaithful_ZY_X.2 (statCondIndep_symm h2))
  exact h3 (hFaithful_Z_XY.1 hzxy)

/-! ### 4. The 3-XOR Parity Obstruction to Subjunctive Trace Factoring -/

/-- The 4-element bounded-horizon world space satisfying the 3-XOR parity constraint
`b ⊕ a ⊕ e = false` (`b` = upstream mathematical bit, `a` = agent output bit,
`e` = environment/lesion payoff bit). -/
abbrev ThreeXorWorld : Type :=
  { w : Bool × Bool × Bool // xor (xor w.1 w.2.1) w.2.2 = false }

namespace ThreeXorWorld

/-- Upstream mathematical bit `b`. -/
def bitB (w : ThreeXorWorld) : Bool := w.1.1

/-- Agent decision bit `a`. -/
def bitA (w : ThreeXorWorld) : Bool := w.1.2.1

/-- Environment / lesion payoff bit `e`. -/
def bitE (w : ThreeXorWorld) : Bool := w.1.2.2

theorem parity (w : ThreeXorWorld) : xor (xor (bitB w) (bitA w)) (bitE w) = false :=
  w.2

/-- Explicit constructor from independent `(b, a)` with `e = b ⊕ a`. -/
def mkOfBA (b a : Bool) : ThreeXorWorld :=
  ⟨(b, a, xor b a), by cases b <;> cases a <;> rfl⟩

theorem mkOfBA_surjective : Function.Surjective (fun w : ThreeXorWorld => (bitB w, bitA w)) := by
  rintro ⟨b, a⟩
  exact ⟨mkOfBA b a, rfl⟩

/-- Explicit equivalence `ThreeXorWorld ≃ Bool × Bool` showing `|ThreeXorWorld| = 4`. -/
def equivBoolProd : ThreeXorWorld ≃ Bool × Bool where
  toFun w := (bitB w, bitA w)
  invFun p := mkOfBA p.1 p.2
  left_inv := fun ⟨⟨b, a, e⟩, h⟩ => by
    apply Subtype.ext
    cases b <;> cases a <;> cases e <;>
      first | rfl | exact False.elim (Bool.noConfusion h)
  right_inv := fun ⟨b, a⟩ => rfl

theorem card_eq_four : Fintype.card ThreeXorWorld = 4 := by
  rw [Fintype.card_congr equivBoolProd]
  decide

/-- Uniform probability measure on the 4 parity-consistent worlds. -/
noncomputable def unif : ThreeXorWorld → ℝ := fun _ => (1 : ℝ) / 4

end ThreeXorWorld

private theorem prob_threeXor_unif (E : ThreeXorWorld → Prop) [DecidablePred E] :
    prob ThreeXorWorld.unif E =
      (if E (ThreeXorWorld.mkOfBA false false) then (1 : ℝ) / 4 else 0) +
      (if E (ThreeXorWorld.mkOfBA false true) then (1 : ℝ) / 4 else 0) +
      (if E (ThreeXorWorld.mkOfBA true false) then (1 : ℝ) / 4 else 0) +
      (if E (ThreeXorWorld.mkOfBA true true) then (1 : ℝ) / 4 else 0) := by
  unfold prob ThreeXorWorld.unif
  rw [Finset.sum_filter]
  rw [Fintype.sum_equiv ThreeXorWorld.equivBoolProd _
    (fun p : Bool × Bool => if E (ThreeXorWorld.mkOfBA p.1 p.2) then (1 : ℝ) / 4 else 0)
    (fun w => by
      have heq : ThreeXorWorld.mkOfBA (ThreeXorWorld.equivBoolProd w).1
          (ThreeXorWorld.equivBoolProd w).2 = w := ThreeXorWorld.equivBoolProd.left_inv w
      simp [heq])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- **Pairwise Statistical Independence vs. Joint Parity Entanglement**:
under the uniform distribution on the 4 worlds of `ThreeXorWorld`, all three pairs
`(b, a)`, `(b, e)`, and `(a, e)` are statistically independent, yet `b` is NOT independent
of `(a, e)` and `b` is NOT conditionally independent of `a` given `e`. -/
theorem three_xor_pairwise_statIndep_not_joint :
    StatIndep ThreeXorWorld.unif ThreeXorWorld.bitB ThreeXorWorld.bitA ∧
    StatIndep ThreeXorWorld.unif ThreeXorWorld.bitB ThreeXorWorld.bitE ∧
    StatIndep ThreeXorWorld.unif ThreeXorWorld.bitA ThreeXorWorld.bitE ∧
    ¬ StatIndep ThreeXorWorld.unif ThreeXorWorld.bitB
        (fun w => (ThreeXorWorld.bitA w, ThreeXorWorld.bitE w)) ∧
    ¬ StatCondIndep ThreeXorWorld.unif ThreeXorWorld.bitB ThreeXorWorld.bitA ThreeXorWorld.bitE := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b a _
    cases b <;> cases a <;>
      simp only [prob_threeXor_unif, ThreeXorWorld.mkOfBA, ThreeXorWorld.bitB,
        ThreeXorWorld.bitA] <;> norm_num
  · intro b e _
    cases b <;> cases e <;>
      simp only [prob_threeXor_unif, ThreeXorWorld.mkOfBA, ThreeXorWorld.bitB,
        ThreeXorWorld.bitE] <;> norm_num
  · intro a e _
    cases a <;> cases e <;>
      simp only [prob_threeXor_unif, ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA,
        ThreeXorWorld.bitE] <;> norm_num
  · intro hind
    have h0 := hind false (false, false) ()
    simp only [prob_threeXor_unif, ThreeXorWorld.mkOfBA, ThreeXorWorld.bitB,
      ThreeXorWorld.bitA, ThreeXorWorld.bitE] at h0
    norm_num at h0
  · intro hind
    have h0 := hind false false false
    rw [prob_threeXor_unif, prob_threeXor_unif, prob_threeXor_unif, prob_threeXor_unif] at h0
    simp only [ThreeXorWorld.mkOfBA, ThreeXorWorld.bitB, ThreeXorWorld.bitA,
      ThreeXorWorld.bitE] at h0
    norm_num at h0

private theorem xor_eq_of_three_xor {b a e : Bool} (h : xor (xor b a) e = false) :
    e = xor b a ∧ b = xor a e ∧ a = xor b e := by
  cases b <;> cases a <;> cases e <;> simp_all

/-- **3-XOR Trace Factoring Impossibility Theorem**:
for ANY sample space `Ω`, ANY finite factored space `FS : FactoredSpace Ω I F`, and ANY
observables `b, a, e : Ω → Bool` satisfying the parity law `b ⊕ a ⊕ e = false` with full
pairwise support `(b, a) : Ω → Bool × Bool` surjective:
1. **No two pairs can be structurally orthogonal**: none of `(Orthog b a ∧ Orthog b e)`,
   `(Orthog b a ∧ Orthog a e)`, or `(Orthog b e ∧ Orthog a e)` can hold — so no finite
   factored space can simultaneously keep both the mathematical witness `b` and the
   environment/lesion `e` orthogonal to `do(a)`;
2. **Forced downstream collapse**: whenever `Orthog b a` holds, necessarily
   `H(e) = H(b) ∪ H(a)` (with both `H(b)` and `H(a)` nonempty), forcing `e` strictly
   downstream of both `b` and `a`;
3. **Conditional-slice rectangularity & orthogonality breakdown**: on every `e`-slice
   `C_v = {ω | e ω = v}`, `H(b | C_v) = H(a | C_v)` is nonempty, so `¬ CondOrthog b a e`;
   moreover, if `Orthog b a`, then neither `H(b)` nor `H(a)` disintegrates `C_v`. -/
theorem three_xor_trace_factoring_impossibility
    {Ω I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*}
    (FS : FactoredSpace Ω I F) (b a e : Ω → Bool)
    (hpar : ∀ ω, xor (xor (b ω) (a ω)) (e ω) = false)
    (hsurj : Function.Surjective fun ω => (b ω, a ω)) :
    (¬ (FS.Orthog b a ∧ FS.Orthog b e)) ∧
    (¬ (FS.Orthog b a ∧ FS.Orthog a e)) ∧
    (¬ (FS.Orthog b e ∧ FS.Orthog a e)) ∧
    (FS.Orthog b a →
      FS.historyOf Set.univ e = FS.historyOf Set.univ b ∪ FS.historyOf Set.univ a ∧
      (FS.historyOf Set.univ b).Nonempty ∧
      (FS.historyOf Set.univ a).Nonempty) ∧
    (∀ v : Bool,
      FS.historyOf {ω | e ω = v} b = FS.historyOf {ω | e ω = v} a ∧
      (FS.historyOf {ω | e ω = v} b).Nonempty) ∧
    ¬ FS.CondOrthog b a e ∧
    (FS.Orthog b a → ∀ v : Bool,
      ¬ FS.Disintegrates {ω | e ω = v} (FS.historyOf Set.univ b) ∧
      ¬ FS.Disintegrates {ω | e ω = v} (FS.historyOf Set.univ a)) := by
  have he_eq : ∀ ω, e ω = xor (b ω) (a ω) := fun ω => (xor_eq_of_three_xor (hpar ω)).1
  have hb_eq : ∀ ω, b ω = xor (a ω) (e ω) := fun ω => (xor_eq_of_three_xor (hpar ω)).2.1
  have ha_eq : ∀ ω, a ω = xor (b ω) (e ω) := fun ω => (xor_eq_of_three_xor (hpar ω)).2.2
  obtain ⟨ω00, hω00⟩ := hsurj (false, false)
  obtain ⟨ω01, hω01⟩ := hsurj (false, true)
  obtain ⟨ω10, hω10⟩ := hsurj (true, false)
  obtain ⟨ω11, hω11⟩ := hsurj (true, true)
  have hb00 : b ω00 = false := congrArg Prod.fst hω00
  have ha00 : a ω00 = false := congrArg Prod.snd hω00
  have hb01 : b ω01 = false := congrArg Prod.fst hω01
  have ha01 : a ω01 = true := congrArg Prod.snd hω01
  have hb10 : b ω10 = true := congrArg Prod.fst hω10
  have ha10 : a ω10 = false := congrArg Prod.snd hω10
  have hb11 : b ω11 = true := congrArg Prod.fst hω11
  have ha11 : a ω11 = true := congrArg Prod.snd hω11
  have he00 : e ω00 = false := by rw [he_eq, hb00, ha00]; rfl
  have he01 : e ω01 = true := by rw [he_eq, hb01, ha01]; rfl
  have he10 : e ω10 = true := by rw [he_eq, hb10, ha10]; rfl
  have he11 : e ω11 = false := by rw [he_eq, hb11, ha11]; rfl
  have hBne : (FS.historyOf Set.univ b).Nonempty :=
    FS.historyOf_nonempty_of_exists_ne (Set.mem_univ ω00) (Set.mem_univ ω10)
      (by rw [hb00, hb10]; decide)
  have hAne : (FS.historyOf Set.univ a).Nonempty :=
    FS.historyOf_nonempty_of_exists_ne (Set.mem_univ ω00) (Set.mem_univ ω01)
      (by rw [ha00, ha01]; decide)
  have hEne : (FS.historyOf Set.univ e).Nonempty :=
    FS.historyOf_nonempty_of_exists_ne (Set.mem_univ ω00) (Set.mem_univ ω01)
      (by rw [he00, he01]; decide)
  have hsubE : FS.historyOf Set.univ e ⊆ FS.historyOf Set.univ b ∪ FS.historyOf Set.univ a := by
    rw [← FS.historyOf_prod]
    exact FS.historyOf_subset_of_derivedOn fun ω₁ _ ω₂ _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [he_eq ω₁, he_eq ω₂, h1, h2]
  have hsubB : FS.historyOf Set.univ b ⊆ FS.historyOf Set.univ a ∪ FS.historyOf Set.univ e := by
    rw [← FS.historyOf_prod]
    exact FS.historyOf_subset_of_derivedOn fun ω₁ _ ω₂ _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [hb_eq ω₁, hb_eq ω₂, h1, h2]
  have hsubA : FS.historyOf Set.univ a ⊆ FS.historyOf Set.univ b ∪ FS.historyOf Set.univ e := by
    rw [← FS.historyOf_prod]
    exact FS.historyOf_subset_of_derivedOn fun ω₁ _ ω₂ _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [ha_eq ω₁, ha_eq ω₂, h1, h2]
  have hslice : ∀ v : Bool,
      FS.historyOf {ω | e ω = v} b = FS.historyOf {ω | e ω = v} a ∧
      (FS.historyOf {ω | e ω = v} b).Nonempty := by
    intro v
    constructor
    · apply Finset.Subset.antisymm
      · exact FS.historyOf_subset_of_derivedOn fun ω₁ h₁ ω₂ h₂ ha => by
          rw [hb_eq ω₁, hb_eq ω₂, ha, h₁, h₂]
      · exact FS.historyOf_subset_of_derivedOn fun ω₁ h₁ ω₂ h₂ hb => by
          rw [ha_eq ω₁, ha_eq ω₂, hb, h₁, h₂]
    · cases v with
      | false =>
        exact FS.historyOf_nonempty_of_exists_ne he00 he11 (by rw [hb00, hb11]; decide)
      | true =>
        exact FS.historyOf_nonempty_of_exists_ne he01 he10 (by rw [hb01, hb10]; decide)
  refine ⟨?_, ?_, ?_, ?_, hslice, ?_, ?_⟩
  · rintro ⟨hba, hbe⟩
    obtain ⟨i, hi⟩ := hBne
    rcases Finset.mem_union.1 (hsubB hi) with hia | hie
    · exact Finset.disjoint_left.1 hba hi hia
    · exact Finset.disjoint_left.1 hbe hi hie
  · rintro ⟨hba, hae⟩
    obtain ⟨i, hi⟩ := hAne
    rcases Finset.mem_union.1 (hsubA hi) with hib | hie
    · exact Finset.disjoint_right.1 hba hi hib
    · exact Finset.disjoint_left.1 hae hi hie
  · rintro ⟨hbe, hae⟩
    obtain ⟨i, hi⟩ := hEne
    rcases Finset.mem_union.1 (hsubE hi) with hib | hia
    · exact Finset.disjoint_right.1 hbe hi hib
    · exact Finset.disjoint_right.1 hae hi hia
  · intro hba
    refine ⟨Finset.Subset.antisymm hsubE (Finset.union_subset ?_ ?_), hBne, hAne⟩
    · intro i hi
      rcases Finset.mem_union.1 (hsubB hi) with hia | hie
      · exact False.elim (Finset.disjoint_left.1 hba hi hia)
      · exact hie
    · intro i hi
      rcases Finset.mem_union.1 (hsubA hi) with hib | hie
      · exact False.elim (Finset.disjoint_right.1 hba hi hib)
      · exact hie
  · intro hcond
    obtain ⟨heq, hne⟩ := hslice false
    obtain ⟨i, hi⟩ := hne
    have hd := hcond false
    rw [heq] at hd
    exact Finset.disjoint_left.1 hd (heq ▸ hi) (heq ▸ hi)
  · intro hba v
    have hnotD : ∀ (J : Finset I),
        FS.FactorsThroughOn J Set.univ b →
        Disjoint J (FS.historyOf Set.univ a) →
        ¬ FS.Disintegrates {ω | e ω = v} J := by
      intro J hJb hJa hD
      cases v with
      | false =>
        let ωm := FS.merge J ω00 ω11
        have hmem : e ωm = false := hD ω00 he00 ω11 he11
        have hbm : b ωm = false := by
          have := hJb ωm (Set.mem_univ _) ω00 (Set.mem_univ _) (FS.proj_merge_left J ω00 ω11)
          rw [this, hb00]
        have ham : a ωm = true := by
          have hprojA : FS.proj (FS.historyOf Set.univ a) ωm =
              FS.proj (FS.historyOf Set.univ a) ω11 := by
            funext ⟨i, hi⟩
            have hiJ : i ∉ J := fun h => Finset.disjoint_left.1 hJa h hi
            simp [ωm, FactoredSpace.proj, hiJ]
          have := FS.historyOf_factors Set.univ a ωm (Set.mem_univ _) ω11 (Set.mem_univ _) hprojA
          rw [this, ha11]
        have hem' : e ωm = true := by rw [he_eq, hbm, ham]; rfl
        exact Bool.noConfusion (hmem.symm.trans hem')
      | true =>
        let ωm := FS.merge J ω01 ω10
        have hmem : e ωm = true := hD ω01 he01 ω10 he10
        have hbm : b ωm = false := by
          have := hJb ωm (Set.mem_univ _) ω01 (Set.mem_univ _) (FS.proj_merge_left J ω01 ω10)
          rw [this, hb01]
        have ham : a ωm = false := by
          have hprojA : FS.proj (FS.historyOf Set.univ a) ωm =
              FS.proj (FS.historyOf Set.univ a) ω10 := by
            funext ⟨i, hi⟩
            have hiJ : i ∉ J := fun h => Finset.disjoint_left.1 hJa h hi
            simp [ωm, FactoredSpace.proj, hiJ]
          have := FS.historyOf_factors Set.univ a ωm (Set.mem_univ _) ω10 (Set.mem_univ _) hprojA
          rw [this, ha10]
        have hem' : e ωm = false := by rw [he_eq, hbm, ham]; rfl
        exact Bool.noConfusion (hmem.symm.trans hem')
    refine ⟨hnotD _ (FS.historyOf_factors Set.univ b) hba, ?_⟩
    intro hDa
    cases v with
    | false =>
      let ωm := FS.merge (FS.historyOf Set.univ a) ω00 ω11
      have hmem : e ωm = false := hDa ω00 he00 ω11 he11
      have ham : a ωm = false := by
        have := FS.historyOf_factors Set.univ a ωm (Set.mem_univ _) ω00 (Set.mem_univ _)
          (FS.proj_merge_left _ ω00 ω11)
        rw [this, ha00]
      have hbm : b ωm = true := by
        have hprojB : FS.proj (FS.historyOf Set.univ b) ωm =
            FS.proj (FS.historyOf Set.univ b) ω11 := by
          funext ⟨i, hi⟩
          have hiA : i ∉ FS.historyOf Set.univ a := fun h => Finset.disjoint_left.1 hba hi h
          simp [ωm, FactoredSpace.proj, hiA]
        have := FS.historyOf_factors Set.univ b ωm (Set.mem_univ _) ω11 (Set.mem_univ _) hprojB
        rw [this, hb11]
      have hem' : e ωm = true := by rw [he_eq, hbm, ham]; rfl
      exact Bool.noConfusion (hmem.symm.trans hem')
    | true =>
      let ωm := FS.merge (FS.historyOf Set.univ a) ω01 ω10
      have hmem : e ωm = true := hDa ω01 he01 ω10 he10
      have ham : a ωm = true := by
        have := FS.historyOf_factors Set.univ a ωm (Set.mem_univ _) ω01 (Set.mem_univ _)
          (FS.proj_merge_left _ ω01 ω10)
        rw [this, ha01]
      have hbm : b ωm = true := by
        have hprojB : FS.proj (FS.historyOf Set.univ b) ωm =
            FS.proj (FS.historyOf Set.univ b) ω10 := by
          funext ⟨i, hi⟩
          have hiA : i ∉ FS.historyOf Set.univ a := fun h => Finset.disjoint_left.1 hba hi h
          simp [ωm, FactoredSpace.proj, hiA]
        have := FS.historyOf_factors Set.univ b ωm (Set.mem_univ _) ω10 (Set.mem_univ _) hprojB
        rw [this, hb10]
      have hem' : e ωm = false := by rw [he_eq, hbm, ham]; rfl
      exact Bool.noConfusion (hmem.symm.trans hem')

/-- **Cartesian 2-Factor Conditional-Slice Non-Rectangularity**:
for ANY Cartesian factorization `eqv : Ω ≃ F₁ × F₂` where `b` factors through `F₁` and `a`
factors through `F₂`, every conditional slice `{ω | e ω = v}` fails to be a Cartesian
rectangle `T₁ × T₂`. -/
theorem three_xor_cartesian_slice_not_rectangular
    {Ω F₁ F₂ : Type*} (eqv : Ω ≃ F₁ × F₂) (b a e : Ω → Bool)
    (hpar : ∀ ω, xor (xor (b ω) (a ω)) (e ω) = false)
    (hsurj : Function.Surjective fun ω => (b ω, a ω))
    (fb : F₁ → Bool) (hb : ∀ ω, b ω = fb (eqv ω).1)
    (fa : F₂ → Bool) (ha : ∀ ω, a ω = fa (eqv ω).2)
    (v : Bool) :
    ¬ ∃ (T₁ : Set F₁) (T₂ : Set F₂),
        eqv '' {ω | e ω = v} = {p : F₁ × F₂ | p.1 ∈ T₁ ∧ p.2 ∈ T₂} := by
  rintro ⟨T₁, T₂, hrect⟩
  have he_eq : ∀ ω, e ω = xor (b ω) (a ω) := fun ω => (xor_eq_of_three_xor (hpar ω)).1
  obtain ⟨ω00, hω00⟩ := hsurj (false, false)
  obtain ⟨ω01, hω01⟩ := hsurj (false, true)
  obtain ⟨ω10, hω10⟩ := hsurj (true, false)
  obtain ⟨ω11, hω11⟩ := hsurj (true, true)
  have hb00 : b ω00 = false := congrArg Prod.fst hω00
  have ha00 : a ω00 = false := congrArg Prod.snd hω00
  have hb01 : b ω01 = false := congrArg Prod.fst hω01
  have ha01 : a ω01 = true := congrArg Prod.snd hω01
  have hb10 : b ω10 = true := congrArg Prod.fst hω10
  have ha10 : a ω10 = false := congrArg Prod.snd hω10
  have hb11 : b ω11 = true := congrArg Prod.fst hω11
  have ha11 : a ω11 = true := congrArg Prod.snd hω11
  cases v with
  | false =>
    have h00 : e ω00 = false := by rw [he_eq, hb00, ha00]; rfl
    have h11 : e ω11 = false := by rw [he_eq, hb11, ha11]; rfl
    have hmem00 : (eqv ω00).1 ∈ T₁ :=
      ((Set.ext_iff.1 hrect (eqv ω00)).1 ⟨ω00, h00, rfl⟩).1
    have hmem11 : (eqv ω11).2 ∈ T₂ :=
      ((Set.ext_iff.1 hrect (eqv ω11)).1 ⟨ω11, h11, rfl⟩).2
    obtain ⟨ωm, hme, hmeq⟩ :=
      (Set.ext_iff.1 hrect ((eqv ω00).1, (eqv ω11).2)).2 ⟨hmem00, hmem11⟩
    have hbm : b ωm = false := by
      rw [hb ωm, hmeq, ← hb ω00, hb00]
    have ham : a ωm = true := by
      rw [ha ωm, hmeq, ← ha ω11, ha11]
    have hem' : e ωm = true := by rw [he_eq, hbm, ham]; rfl
    exact Bool.noConfusion (hme.symm.trans hem')
  | true =>
    have h01 : e ω01 = true := by rw [he_eq, hb01, ha01]; rfl
    have h10 : e ω10 = true := by rw [he_eq, hb10, ha10]; rfl
    have hmem01 : (eqv ω01).1 ∈ T₁ :=
      ((Set.ext_iff.1 hrect (eqv ω01)).1 ⟨ω01, h01, rfl⟩).1
    have hmem10 : (eqv ω10).2 ∈ T₂ :=
      ((Set.ext_iff.1 hrect (eqv ω10)).1 ⟨ω10, h10, rfl⟩).2
    obtain ⟨ωm, hme, hmeq⟩ :=
      (Set.ext_iff.1 hrect ((eqv ω01).1, (eqv ω10).2)).2 ⟨hmem01, hmem10⟩
    have hbm : b ωm = false := by
      rw [hb ωm, hmeq, ← hb ω01, hb01]
    have ham : a ωm = false := by
      rw [ha ωm, hmeq, ← ha ω10, ha10]
    have hem' : e ωm = false := by rw [he_eq, hbm, ham]; rfl
    exact Bool.noConfusion (hme.symm.trans hem')

/-- Ambient 3-bit factored space `Fin 3 → Bool` with independent trace coordinates
`0 = b`, `1 = a`, `2 = e`. -/
def ambientThreeBitFS : FactoredSpace (Fin 3 → Bool) (Fin 3) (fun _ => Bool) :=
  FactoredSpace.ofPi (Fin 3) (fun _ => Bool)

/-- The 3-XOR parity-consistent trace subset `S = {ω | ω 0 ⊕ ω 1 ⊕ ω 2 = false}` inside
`Fin 3 → Bool`. -/
def threeXorAmbientEvent : Set (Fin 3 → Bool) :=
  {ω | xor (xor (ω 0) (ω 1)) (ω 2) = false}

/-- Helper constructing a 3-bit vector `Fin 3 → Bool` without extra vector-notation imports. -/
private def mk3 (b0 b1 b2 : Bool) : Fin 3 → Bool :=
  fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2

/-- **Ambient 3-Bit Trace-Slice Obstruction**:
in `Fin 3 → Bool`, the parity-consistent event `S = {ω | ω 0 ⊕ ω 1 ⊕ ω 2 = false}`:
1. has Galois concretization equal to `Set.univ ≠ S`, so `S` is NOT rectangular;
2. is NOT disintegrated by any proper nonempty factor subset `J ⊂ Finset.univ`;
3. collapses all conditional histories `H(b | S) = H(a | S) = H(e | S) = Finset.univ`,
   so `b` and `a` cannot be conditionally orthogonal on `S`. -/
theorem three_xor_ambient_trace_non_rectangular :
    concretize (abstract threeXorAmbientEvent) = Set.univ ∧
    ¬ IsRectangular threeXorAmbientEvent ∧
    (∀ J : Finset (Fin 3), J.Nonempty → J ≠ Finset.univ →
      ¬ ambientThreeBitFS.Disintegrates threeXorAmbientEvent J) ∧
    ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω 0) = Finset.univ ∧
    ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω 1) = Finset.univ ∧
    ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω 2) = Finset.univ ∧
    ¬ Disjoint (ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω 0))
               (ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω 1)) := by
  let w000 : Fin 3 → Bool := mk3 false false false
  let w011 : Fin 3 → Bool := mk3 false true true
  let w101 : Fin 3 → Bool := mk3 true false true
  have h000 : w000 ∈ threeXorAmbientEvent := rfl
  have h011 : w011 ∈ threeXorAmbientEvent := rfl
  have h101 : w101 ∈ threeXorAmbientEvent := rfl
  have hconc : concretize (abstract threeXorAmbientEvent) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    intro i
    fin_cases i
    · cases hx : x 0
      · exact ⟨w000, h000, by simp [w000, mk3, hx]⟩
      · exact ⟨w101, h101, by simp [w101, mk3, hx]⟩
    · cases hx : x 1
      · exact ⟨w000, h000, by simp [w000, mk3, hx]⟩
      · exact ⟨w011, h011, by simp [w011, mk3, hx]⟩
    · cases hx : x 2
      · exact ⟨w000, h000, by simp [w000, mk3, hx]⟩
      · exact ⟨w011, h011, by simp [w011, mk3, hx]⟩
  have hnotRect : ¬ IsRectangular threeXorAmbientEvent := by
    rw [isRectangular_iff_galoisExact, hconc]
    intro hEq
    have hbad : mk3 false false true ∈ threeXorAmbientEvent := by
      rw [← hEq]; trivial
    exact Bool.noConfusion hbad
  have hnoDis : ∀ J : Finset (Fin 3), J.Nonempty → J ≠ Finset.univ →
      ¬ ambientThreeBitFS.Disintegrates threeXorAmbientEvent J := by
    intro J hne hnu hD
    obtain ⟨i, hiJ⟩ := hne
    have hcompl_ne : ∃ j : Fin 3, j ∉ J := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨j, hjJ⟩ := hcompl_ne
    have hij : i ≠ j := fun h => hjJ (h ▸ hiJ)
    let u : Fin 3 → Bool := fun k => decide (k = i ∨ k = j)
    have hu : u ∈ threeXorAmbientEvent := by
      fin_cases i <;> fin_cases j <;> simp_all [threeXorAmbientEvent, u]
    have hm : ambientThreeBitFS.merge J u w000 ∈ threeXorAmbientEvent := hD u hu w000 h000
    have hval : ∀ k : Fin 3, ambientThreeBitFS.merge J u w000 k = decide (k = i) := by
      intro k
      have hm_k : ambientThreeBitFS.merge J u w000 k = if k ∈ J then u k else w000 k :=
        ambientThreeBitFS.equiv_merge J u w000 k
      rw [hm_k]
      by_cases hk : k = i
      · subst hk; simp [hiJ, u]
      · by_cases hkJ : k ∈ J
        · have hkj : k ≠ j := fun h => hjJ (h ▸ hkJ)
          simp [hkJ, u, hk, hkj]
        · simp only [hkJ, ↓reduceIte, hk, decide_false]
          fin_cases k <;> rfl
    have hcontra : xor (xor (decide ((0 : Fin 3) = i)) (decide ((1 : Fin 3) = i)))
        (decide ((2 : Fin 3) = i)) = false := by
      simpa [threeXorAmbientEvent, hval] using hm
    fin_cases i <;> simp at hcontra
  have hhist_eq : ∀ k : Fin 3,
      ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω k) = Finset.univ := by
    intro k
    have hne : (ambientThreeBitFS.historyOf threeXorAmbientEvent (fun ω => ω k)).Nonempty := by
      fin_cases k
      · exact ambientThreeBitFS.historyOf_nonempty_of_exists_ne h000 h101 (by decide)
      · exact ambientThreeBitFS.historyOf_nonempty_of_exists_ne h000 h011 (by decide)
      · exact ambientThreeBitFS.historyOf_nonempty_of_exists_ne h000 h011 (by decide)
    by_contra hnu
    exact hnoDis _ hne hnu (ambientThreeBitFS.historyOf_disintegrates threeXorAmbientEvent _)
  refine ⟨hconc, hnotRect, hnoDis, hhist_eq 0, hhist_eq 1, hhist_eq 2, ?_⟩
  rw [hhist_eq 0, hhist_eq 1]
  intro hd
  exact Finset.disjoint_left.1 hd (Finset.mem_univ 0) (Finset.mem_univ 0)

/-- **Sharpness Witness**: on `ThreeXorWorld`, a *single* orthogonal pair `Orthog bitB bitA`
IS achievable via the 2-factor space `ThreeXorWorld ≃ Bool × Bool` (`b ↦ false`, `a ↦ true`),
which yields `H(b) = {false}`, `H(a) = {true}`, and `H(e) = {false, true}` — proving that
the impossibility of two orthogonal pairs, conditional-slice rectangularity, and ambient
disintegration in `three_xor_trace_factoring_impossibility` is sharp. -/
private def boolProdToFun : Bool × Bool ≃ (Bool → Bool) where
  toFun p b := match b with | false => p.1 | true => p.2
  invFun f := (f false, f true)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun f => by funext b; cases b <;> rfl

theorem three_xor_single_pair_orthog_achievable :
    let FS : FactoredSpace ThreeXorWorld Bool (fun _ => Bool) :=
      ⟨ThreeXorWorld.equivBoolProd.trans boolProdToFun⟩
    FS.historyOf Set.univ ThreeXorWorld.bitB = {false} ∧
    FS.historyOf Set.univ ThreeXorWorld.bitA = {true} ∧
    FS.Orthog ThreeXorWorld.bitB ThreeXorWorld.bitA ∧
    FS.historyOf Set.univ ThreeXorWorld.bitE = Finset.univ := by
  let FS : FactoredSpace ThreeXorWorld Bool (fun _ => Bool) :=
    ⟨ThreeXorWorld.equivBoolProd.trans boolProdToFun⟩
  have hB : FS.historyOf Set.univ ThreeXorWorld.bitB = {false} :=
    FS.historyOf_coord (fun _ => ⟨false⟩) false
  have hA : FS.historyOf Set.univ ThreeXorWorld.bitA = {true} :=
    FS.historyOf_coord (fun _ => ⟨false⟩) true
  have horth : FS.Orthog ThreeXorWorld.bitB ThreeXorWorld.bitA := by
    rw [FactoredSpace.Orthog, hB, hA]
    decide
  have hE : FS.historyOf Set.univ ThreeXorWorld.bitE = Finset.univ := by
    have h := (three_xor_trace_factoring_impossibility FS
      ThreeXorWorld.bitB ThreeXorWorld.bitA ThreeXorWorld.bitE
      ThreeXorWorld.parity ThreeXorWorld.mkOfBA_surjective).2.2.2.1 horth
    rw [h.1, hB, hA]
    decide
  exact ⟨hB, hA, horth, hE⟩

end SOA.Agency.Subjunctive
