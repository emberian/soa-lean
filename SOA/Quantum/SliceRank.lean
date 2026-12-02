import SOA.Quantum.AsymptoticRank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! # Slice rank and cap sets

## Main definitions

* `PartyTensor.IsSlice` describes a factorization across a party and its complement.
  `PartyTensor.sliceRank` counts the fewest slices in a decomposition.
* `PartyTensor.subrank` is the largest dimension of a full-party diagonal obtainable by restriction.
* `IsCapSet` requires every zero-sum triple in a subset of ternary affine space to be constant.

## Main results

* `PartyTensor.sliceRank_sharedRecord` proves Tao's diagonal lemma over arbitrary fields.
  It yields the lower bound by subrank in `PartyTensor.subrank_le_sliceRank`.
* Two adjacent wires show that slice rank can increase strictly above the product of the
  individual slice ranks. A single wire also separates slice rank from a spectral point.
* `capSet_card_le` bounds a cap set in dimension `n` by `3 * 2.756 ^ n`. Its zero-sum
  indicator is diagonal, and its monomial expansion gives three families of low-degree slices.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt
  capset bound* (2016).
* J. S. Ellenberg and D. Gijswijt, *On large subsets of* `𝔽_q^n` *with no
  three-term arithmetic progression*, Annals of Mathematics 185 (2017).
* S. R. Dahmen, J. Hölzl and R. Y. Lewis, *Formalizing the solution to the
  cap set problem*, ITP 2019.
-/

open Finset
namespace SOA.Quantum

variable {K : Type*} [Field K]

namespace PartyTensor

variable {J : Type*} [DecidableEq J]

/-- Data of a factorization across a singleton cut. -/
structure SliceTerm (K : Type*) {J : Type*} (d : J → ℕ) where
  site : J
  vector : Fin (d site) → K
  rest : (∀ j : {j // j ≠ site}, Fin (d j)) → K

/-- The coefficient array of a slice. -/
def SliceTerm.eval {d : J → ℕ} (s : SliceTerm K d) (a : ∀ j, Fin (d j)) : K :=
  s.vector (a s.site) * s.rest (fun j => a j)

/-- A tensor admitting a factorization along some party. -/
def IsSlice [Nontrivial J] (X : PartyTensor K J) : Prop := ∃ s : SliceTerm K X.dim, X.coeff = s.eval

private def HasSlices (X : PartyTensor K J) (r : ℕ) : Prop :=
  ∃ s : Fin r → SliceTerm K X.dim, ∀ a, X.coeff a = ∑ i, (s i).eval a

/-- Minimum number of slices in a decomposition of the coefficient array.
At least two parties are required. With one party every nonzero tensor is already a single slice,
and with no parties there is no site along which to take a slice. -/
noncomputable def sliceRank [Nontrivial J] (X : PartyTensor K J) : ℕ := sInf {r | HasSlices X r}

private theorem slices_along (X : PartyTensor K J) (j : J) : HasSlices X (X.dim j) := by
  classical
  let e := Equiv.piSplitAt j (fun k => Fin (X.dim k))
  refine ⟨fun i => ⟨j, fun x => if i = x then 1 else 0, fun b => X.coeff (e.symm (i, b))⟩,
    fun a => ?_⟩
  simp only [SliceTerm.eval, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  exact congrArg X.coeff (e.symm_apply_apply a).symm

private theorem minimalSlices [Nontrivial J] (X : PartyTensor K J) : HasSlices X X.sliceRank :=
  Nat.sInf_mem (s := {r | HasSlices X r}) ⟨_, slices_along X (Classical.arbitrary J)⟩

omit [DecidableEq J] in
/-- Any finite family of slices summing to the coefficient array gives an upper bound. -/
theorem sliceRank_le_sum [Nontrivial J] (X : PartyTensor K J) {I : Type*} [Fintype I]
    (s : I → SliceTerm K X.dim) (h : ∀ a, X.coeff a = ∑ i, (s i).eval a) :
    sliceRank X ≤ Fintype.card I := by
  let e := Fintype.equivFin I
  apply Nat.sInf_le (s := {r | HasSlices X r})
  exact ⟨fun i => s (e.symm i), fun a => (h a).trans (e.symm.sum_comp _).symm⟩

/-- Splitting off the coordinate at one party gives a slice decomposition
with one term per local basis vector. -/
theorem sliceRank_le_dim [Nontrivial J] (X : PartyTensor K J) (j : J) : sliceRank X ≤ X.dim j :=
  Nat.sInf_le (s := {r | HasSlices X r}) (slices_along X j)

omit [DecidableEq J] in
theorem IsSlice.sliceRank_le_one [Nontrivial J] {X : PartyTensor K J} (h : IsSlice X) :
    sliceRank X ≤ 1 := by
  obtain ⟨s,hs⟩ := h
  simpa using sliceRank_le_sum X (fun _ : Unit => s) (fun a => by simp [hs])

@[simp] theorem sliceRank_zero [Nontrivial J] : sliceRank (zero : PartyTensor K J) = 0 :=
  Nat.eq_zero_of_le_zero (sliceRank_le_dim _ (Classical.arbitrary J))

theorem sliceRank_eq_zero_iff [Nontrivial J] (X : PartyTensor K J) :
    X.sliceRank = 0 ↔ ∀ a, X.coeff a = 0 := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h ▸ minimalSlices X
    simpa using hs
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le (s := {r | HasSlices X r})
    exact ⟨Fin.elim0, by simpa using h⟩

theorem sliceRank_le_one_iff [Nontrivial J] (X : PartyTensor K J) :
    sliceRank X ≤ 1 ↔ IsSlice X := by
  refine ⟨fun h => ?_, IsSlice.sliceRank_le_one⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · refine ⟨⟨Classical.arbitrary J, fun _ => 0, fun _ => 0⟩, funext fun a => ?_⟩
    simpa [SliceTerm.eval] using (sliceRank_eq_zero_iff X).1 h0 a
  · obtain ⟨s, hs⟩ := h1 ▸ minimalSlices X
    exact ⟨s 0, funext fun a => by simpa using hs a⟩

variable [Fintype J]

private def SliceTerm.map {d e : J → ℕ} (s : SliceTerm K d)
    (L : ∀ j, Matrix (Fin (e j)) (Fin (d j)) K) : SliceTerm K e :=
  ⟨s.site, fun x => ∑ y, L _ x y * s.vector y,
    fun a => ∑ b, (∏ j : {j // j ≠ s.site}, L j (a j) (b j)) * s.rest b⟩

private theorem SliceTerm.map_eval {d e : J → ℕ} (s : SliceTerm K d)
    (L : ∀ j, Matrix (Fin (e j)) (Fin (d j)) K) (a : ∀ j, Fin (e j)) :
    (s.map L).eval a = ∑ b, (∏ j, L j (a j) (b j)) * s.eval b := by
  classical
  let E := Equiv.piSplitAt s.site (fun j => Fin (d j))
  simp only [map, eval, sum_mul, mul_sum]
  rw [sum_comm, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv E.symm
  intro b
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ s.site]
  have h₁ : E.symm b s.site = b.1 := congrArg Prod.fst (E.apply_symm_apply b)
  have h₂ : (fun j : {j // j ≠ s.site} => E.symm b j) = b.2 :=
    congrArg Prod.snd (E.apply_symm_apply b)
  simp only [h₁, congrFun h₂]
  ring

theorem sliceRank_mono_of_restricts [Nontrivial J] {X Y : PartyTensor K J} (h : X.Restricts Y) :
    sliceRank X ≤ sliceRank Y := by
  obtain ⟨s,hs⟩ := minimalSlices Y
  obtain ⟨L,hL⟩ := h
  apply Nat.sInf_le (s := {r | HasSlices X r})
  refine ⟨fun i => (s i).map L, fun a => ?_⟩
  simp_rw [hL, hs, mul_sum, SliceTerm.map_eval]
  exact sum_comm

theorem sliceRank_le_tensorRank [Nontrivial J] (X : PartyTensor K J) :
    sliceRank X ≤ tensorRank X := by
  apply (sliceRank_mono_of_restricts X.restricts_of_tensorRank).trans
  simpa [sharedRecord] using
    sliceRank_le_dim (sharedRecord (K := K) (univ : Finset J) X.tensorRank) (Classical.arbitrary J)

theorem sliceRank_directSum_le [Nontrivial J] (X Y : PartyTensor K J) :
    sliceRank (X.directSum Y) ≤ sliceRank X + sliceRank Y := by
  classical
  obtain ⟨s,hs⟩ := minimalSlices X
  obtain ⟨t,ht⟩ := minimalSlices Y
  let L (j : J) : Matrix (Fin ((X.directSum Y).dim j)) (Fin (X.dim j)) K := fun z x =>
    if z = x.castAdd (Y.dim j) then 1 else 0
  let R (j : J) : Matrix (Fin ((X.directSum Y).dim j)) (Fin (Y.dim j)) K := fun z y =>
    if z = Fin.natAdd (X.dim j) y then 1 else 0
  have h := sliceRank_le_sum (X.directSum Y)
    (Sum.elim (fun i => (s i).map L) (fun i => (t i).map R))
  apply (by simpa using h : (∀ a, (X.directSum Y).coeff a = _) → _)
  intro a
  simp only [SliceTerm.map_eval]
  rw [sum_comm, sum_comm (s := univ) (t := univ (α := ∀ j, Fin (Y.dim j)))]
  simp_rw [← mul_sum, ← hs, ← ht]
  have hx := sum_mul_directSum X Y (fun z => if a = z then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at hx
  simpa [L, R, Fintype.prod_ite_zero, funext_iff, ite_mul] using hx

end PartyTensor

section Coordinates

variable {D I : Type*} [Fintype D] [Fintype I]

/-- Some set of coordinate evaluations is a basis of the dual of `V`.
In particular, arbitrary values on these coordinates extend to an element of `V`. -/
theorem exists_coordinate_basis (V : Submodule K (D → K)) :
    ∃ P : Finset D, P.card = Module.finrank K V ∧
      ∀ f : D → K, ∃ c : V, ∀ x ∈ P, c.val x = f x := by
  classical
  let E (x : D) : Module.Dual K V := (LinearMap.proj x).comp V.subtype
  have h : Submodule.span K (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro c hc
    obtain ⟨x,hx⟩ : ∃ x, c.val x ≠ 0 := by
      by_contra! hz
      exact hc (Subtype.ext (funext hz))
    exact ⟨E x, ⟨x,rfl⟩, hx⟩
  let B := Module.Basis.ofSpan h.ge
  let T := (linearIndepOn_empty K id).extend (Set.empty_subset (Set.range E))
  let ind (i : T) : D := Classical.choose (Module.Basis.ofSpan_subset h.ge (Set.mem_range_self i))
  have hind (i : T) : E (ind i) = B i :=
    Classical.choose_spec (Module.Basis.ofSpan_subset h.ge (Set.mem_range_self i))
  have hi : Function.Injective ind := fun i j hij =>
    B.injective ((hind i).symm.trans ((congrArg E hij).trans (hind j)))
  let _ : Fintype T := Fintype.ofInjective ind hi
  refine ⟨univ.image ind, ?_, fun f => ?_⟩
  · rw [card_image_of_injective _ hi, card_univ, ← Module.finrank_eq_card_basis B,
      Subspace.dual_finrank_eq]
  · let g := B.constr K (fun i => f (ind i))
    refine ⟨(Module.evalEquiv K V).symm g, ?_⟩
    rintro _ hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change E (ind i) ((Module.evalEquiv K V).symm g) = _
    rw [Module.apply_evalEquiv_symm_apply, hind]
    exact B.constr_basis K _ _

/-- A subspace over any field has a vector with at least its dimension
in nonzero coordinates. -/
theorem exists_large_support [DecidableEq K] (V : Submodule K (D → K)) :
    ∃ c : V, Module.finrank K V ≤ (univ.filter fun x => c.val x ≠ 0).card := by
  obtain ⟨P,hP,h⟩ := exists_coordinate_basis V
  obtain ⟨c,hc⟩ := h (fun _ => 1)
  refine ⟨c, hP ▸ card_le_card (fun x hx => ?_)⟩
  exact mem_filter.mpr ⟨mem_univ _, (hc x hx).trans_ne one_ne_zero⟩

private def equations (v : I → D → K) : (D → K) →ₗ[K] (I → K) where
  toFun c i := ∑ x, c x * v i x
  map_add' c d := by ext; simp [add_mul, sum_add_distrib]
  map_smul' t c := by ext; simp [Finset.mul_sum, mul_assoc]

private theorem card_le_nullity (v : I → D → K) :
    Fintype.card D ≤ Module.finrank K (equations v).ker + Fintype.card I := by
  let L := equations v
  have h := L.finrank_range_add_finrank_ker
  have h' := Submodule.finrank_le L.range
  simp only [Module.finrank_fintype_fun_eq_card] at h h'
  change _ ≤ Module.finrank K L.ker + _
  omega

/-- After imposing a family of homogeneous equations on the coordinates in
`S`, a vector survives on all but at most one coordinate per equation. -/
private theorem restricted_support [DecidableEq D] (S : Finset D) (v : I → D → K) :
    ∃ (c : D → K) (T : Finset D), T ⊆ S ∧ S.card ≤ T.card + Fintype.card I ∧
      (∀ x ∈ T, c x ≠ 0) ∧ (∀ x ∉ S, c x = 0) ∧ ∀ i, (∑ x, c x * v i x) = 0 := by
  classical
  let w (i : I) (x : S) := v i x
  obtain ⟨c,hc⟩ := exists_large_support (equations w).ker
  let c' (x : D) := if h : x ∈ S then c.val ⟨x,h⟩ else 0
  let T : Finset S := univ.filter (fun x => c.val x ≠ 0)
  refine ⟨c', T.map (Function.Embedding.subtype _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  · rw [card_map]
    have h := card_le_nullity w
    rw [Fintype.card_coe] at h
    exact h.trans (Nat.add_le_add_right hc _)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    simpa [c', y.property] using (mem_filter.mp hy).2
  · intro x hx; simp [c',hx]
  · intro i
    have h : (∑ x : S, c.val x * v i x) = 0 := congrFun c.property i
    rw [← h]
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro x hx
      have hn : x ∉ S := fun h => hx ⟨⟨x,h⟩,rfl⟩
      simp [c',hn]
    · intro x; simp [c',x.property]

end Coordinates

namespace PartyTensor

variable {J : Type*} [DecidableEq J]

section Diagonal

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I]

/-- Contract the parties in `U` successively. At each step one imposes just
the equations coming from the slices at that party. -/
private theorem contract_parties (site : I → J) (v : I → D → K) (P : Finset D) (U : Finset J) :
    ∃ (u : J → D → K) (S : Finset D), S ⊆ P ∧
      P.card ≤ S.card + ∑ j ∈ U, Fintype.card {i // site i = j} ∧
      (∀ j ∈ U, ∀ x ∈ S, u j x ≠ 0) ∧ (∀ j ∈ U, ∀ x ∉ P, u j x = 0) ∧
      ∀ i, site i ∈ U → (∑ x, u (site i) x * v i x) = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,P, by simp⟩
  | @insert j U hj ih =>
    obtain ⟨u,S,hSP,hsize,hu,hout,heq⟩ := ih
    obtain ⟨c,T,hTS,hcard,hc,hzero,hkill⟩ := restricted_support S (fun i : {i // site i = j} => v i)
    let u' (k : J) := if k = j then c else u k
    refine ⟨u',T,hTS.trans hSP, ?_, ?_, ?_, ?_⟩
    · rw [sum_insert hj]; omega
    · intro k hk x hx
      rcases mem_insert.mp hk with rfl | hk
      · simpa [u'] using hc x hx
      · simpa [u', ne_of_mem_of_not_mem hk hj] using hu k hk x (hTS hx)
    · intro k hk x hx
      rcases mem_insert.mp hk with rfl | hk
      · simpa [u'] using hzero x (fun h => hx (hSP h))
      · simpa [u', ne_of_mem_of_not_mem hk hj] using hout k hk x hx
    · intro i hi
      by_cases h : site i = j
      · simpa [u',h] using hkill ⟨i,h⟩
      · simpa [u',h] using heq i ((mem_insert.mp hi).resolve_left h)

/-- Fewer slices than diagonal entries can all be annihilated by a product
functional which is nonzero on the diagonal. -/
private theorem separates_diagonal [Fintype J] [Nontrivial J] (site : I → J) (v : I → D → K)
    (h : Fintype.card I < Fintype.card D) :
    ∃ u : J → D → K, (∀ i, (∑ x, u (site i) x * v i x) = 0) ∧
      (∑ x, ∏ j, u j x) ≠ 0 := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  let w (i : {i // site i = a}) := v i
  obtain ⟨P,hP,hext⟩ := exists_coordinate_basis (equations w).ker
  obtain ⟨u,S,hSP,hsize,hS,hout,hkill⟩ := contract_parties site v P (univ.erase a)
  have hc := card_le_nullity w
  rw [← hP] at hc
  have hsum : (∑ j, Fintype.card {i // site i = j}) = Fintype.card I := by
    simpa only [← Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv site)
  rw [← add_sum_erase _ _ (mem_univ a)] at hsum
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨c,hc'⟩ := hext (fun y => if y = x then 1 else 0)
  let u' (j : J) := if j = a then c.val else u j
  refine ⟨u', ?_, ?_⟩
  · intro i
    by_cases hi : site i = a
    · simpa [u',hi] using (show (∑ y, c.val y * v i y) = 0 from congrFun c.property ⟨i,hi⟩)
    · simpa [u',hi] using hkill i (by simp [hi])
  · rw [sum_eq_single x]
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      by_cases hj : j = a
      · simp [u',hj,hc' x (hSP hx)]
      · simpa [u',hj] using hS j (by simp [hj]) x hx
    · intro y _ hy
      by_cases hyP : y ∈ P
      · exact prod_eq_zero (mem_univ a) (by simp [u',hc' y hyP,hy])
      · apply prod_eq_zero (mem_univ b)
        simpa [u', Ne.symm hab] using hout b (by simp [Ne.symm hab]) y hyP
    · simp

end Diagonal

variable [Fintype J]

/-- Tao's diagonal lemma, valid over arbitrary fields. -/
@[simp] theorem sliceRank_sharedRecord [Nontrivial J] (r : ℕ) :
    sliceRank (sharedRecord (K := K) (univ : Finset J) r) = r := by
  classical
  let X := sharedRecord (K := K) (univ : Finset J) r
  refine le_antisymm ((sliceRank_le_tensorRank X).trans (tensorRank_sharedRecord r).le) ?_
  by_contra! h
  obtain ⟨s,hs⟩ := minimalSlices X
  let e (j : J) : Fin (X.dim j) ≃ Fin r := finCongr (by simp [X,sharedRecord])
  let v (i : Fin X.sliceRank) (x : Fin r) := (s i).vector ((e (s i).site).symm x)
  obtain ⟨u,hkill,hn⟩ := separates_diagonal (fun i => (s i).site) v (by simpa [X] using h)
  let L (j : J) : Matrix (Fin 1) (Fin (X.dim j)) K := fun _ y => u j (e j y)
  let a : J → Fin 1 := fun _ => 0
  have hz (i : Fin X.sliceRank) : ((s i).map L).eval a = 0 := by
    have hi := hkill i
    rw [← (e (s i).site).sum_comp] at hi
    have hh : (∑ y, u (s i).site (e (s i).site y) * (s i).vector y) = 0 := by simpa [v] using hi
    simp [SliceTerm.eval, SliceTerm.map, L, hh]
  have hz' : (∑ y, (∏ j, L j (a j) (y j)) * X.coeff y) = 0 := by
    simp_rw [hs, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => ((s i).map_eval L a).symm.trans (hz i)
  change (∑ y, (∏ j, L j (a j) (y j)) * (sharedRecord (K := K) univ r).coeff y) = 0 at hz'
  simp only [sharedRecord_coeff_eq_sum_recordBasisIdx, mul_sum] at hz'
  rw [sum_comm] at hz'
  have he (j : J) (x : Fin r) : e j (recordBasisIdx univ x j) = x := Fin.ext (by simp [e])
  exact hn (by simpa [mul_ite, L, he] using hz')

/-- Every obtainable full-party diagonal has dimension at most the slice rank. -/
theorem diagonal_le_sliceRank [Nontrivial J] {X : PartyTensor K J} {r : ℕ}
    (h : (sharedRecord univ r).Restricts X) : r ≤ sliceRank X := by
  simpa using sliceRank_mono_of_restricts h

/-- The largest dimension of a full-party diagonal obtainable from a tensor. -/
noncomputable def subrank [Nontrivial J] (X : PartyTensor K J) : ℕ :=
  sSup {r : ℕ | (sharedRecord univ r).Restricts X}

private theorem diagonalDims_bddAbove [Nontrivial J] (X : PartyTensor K J) :
    BddAbove {r : ℕ | (sharedRecord univ r).Restricts X} :=
  ⟨X.sliceRank, fun _ hr => diagonal_le_sliceRank hr⟩

/-- The diagonal of dimension equal to the subrank is obtainable. -/
theorem restricts_of_subrank [Nontrivial J] (X : PartyTensor K J) :
    (sharedRecord univ X.subrank).Restricts X := by
  apply Nat.sSup_mem (s := {r : ℕ | (sharedRecord univ r).Restricts X}) _ (diagonalDims_bddAbove X)
  exact ⟨0, show TensorSemiring.mk (sharedRecord univ 0) ≤ TensorSemiring.mk X by
    simpa using StrassenSemiring.zero_le (TensorSemiring.mk X)⟩

theorem le_subrank_iff [Nontrivial J] (X : PartyTensor K J) (r : ℕ) :
    r ≤ subrank X ↔ (sharedRecord univ r).Restricts X :=
  ⟨fun h => (restricts_sharedRecord_mono_dim univ_nonempty h).trans X.restricts_of_subrank,
    fun h => le_csSup (diagonalDims_bddAbove X) h⟩

theorem subrank_le_sliceRank [Nontrivial J] (X : PartyTensor K J) : subrank X ≤ sliceRank X :=
  diagonal_le_sliceRank X.restricts_of_subrank

@[simp] theorem subrank_sharedRecord [Nontrivial J] (r : ℕ) :
    subrank (sharedRecord (K := K) (univ : Finset J) r) = r := by
  apply le_antisymm
  · simpa using subrank_le_sliceRank (sharedRecord (K := K) (univ : Finset J) r)
  · exact (le_subrank_iff _ _).2 (.refl _)

/-- A nontrivial cut gives a matrix-rank lower bound on tensor rank. -/
theorem flatteningRank_le_tensorRank [Nontrivial J] (X : PartyTensor K J) (C : Finset J)
    (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) : flatteningRank C X ≤ X.tensorRank :=
  spectralPoint_le_tensorRank X (flatteningSpectralPoint C hC hCc)

private theorem wire_sliceRank_one (a b c : Fin 3) (ha : c ≠ a) (hb : c ≠ b) :
    sliceRank (wire (K := K) a b 2) = 1 := by
  apply le_antisymm
  · simpa [wire, sharedRecord, ha, hb] using sliceRank_le_dim (wire (K := K) a b 2) c
  by_contra! h
  have hz := (sliceRank_eq_zero_iff _).1 (by omega : sliceRank (wire (K := K) a b 2) = 0)
  have h1 := hz (recordBasisIdx {a,b} (0 : Fin 2))
  rw [sharedRecord_coeff_eq_ite (by simp)] at h1
  simp [recordBasisIdx_val_of_mem] at h1

/-- Adjacent two-dimensional wires each have slice rank one. Their product
restricts to the two-dimensional three-party diagonal. -/
theorem not_sliceRank_submultiplicative (K : Type*) [Field K] :
    let X := wire (K := K) (0 : Fin 3) 1 2
    let Y := wire (K := K) (1 : Fin 3) 2 2
    X.sliceRank = 1 ∧ Y.sliceRank = 1 ∧ 2 ≤ (X.tensorProd Y).sliceRank := by
  dsimp only
  have hx := wire_sliceRank_one (K := K) 0 1 2 (by decide) (by decide)
  have hy := wire_sliceRank_one (K := K) 1 2 0 (by decide) (by decide)
  have h := restricts_sharedRecord_insert (K := K) (S := ({0, 1} : Finset (Fin 3)))
    (a := 1) (by decide) 2 2
  rw [show insert (2 : Fin 3) ({0,1} : Finset (Fin 3)) = univ by decide] at h
  exact ⟨hx, hy, diagonal_le_sliceRank h⟩

/-- The cut separating the two ends of a wire is a spectral point strictly
larger than its slice rank. -/
theorem exists_sliceRank_lt_spectralPoint (K : Type*) [Field K] :
    ∃ F : SpectralPoint K (Fin 3),
      (wire (K := K) (0 : Fin 3) 1 2).sliceRank = 1 ∧ F (wire 0 1 2) = 2 ∧
      ((wire (K := K) (0 : Fin 3) 1 2).sliceRank : ℝ) < F (wire 0 1 2) := by
  let F : SpectralPoint K (Fin 3) := flatteningSpectralPoint {0} (by decide) (by decide)
  have h : F (wire 0 1 2) = 2 :=
    flatteningRank_wire_of_sep_left (by decide : (0 : Fin 3) ∈ ({0} : Finset _))
      (by decide : (1 : Fin 3) ∉ ({0} : Finset _)) 2
  refine ⟨F, wire_sliceRank_one 0 1 2 (by decide) (by decide), h, ?_⟩
  rw [wire_sliceRank_one 0 1 2 (by decide) (by decide),h]; norm_num

end PartyTensor

/-- Every zero-sum triple in the set is constant. -/
def IsCapSet {n : ℕ} (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

namespace CapSet

/-- Total degree of a monomial with ternary exponents. -/
def degree {n : ℕ} (a : Fin n → Fin 3) : ℕ := ∑ i, (a i).val

/-- Exponents of the constant, square, and mixed terms of `1 - (x+y+z)^2`. -/
private def exponent : Fin 7 → Fin 3 → Fin 3 :=
  ![![0,0,0], ![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![1,0,1], ![0,1,1]]

private def weight : Fin 7 → ZMod 3 := ![1,-1,-1,-1,-2,-2,-2]

private theorem coordinate_expansion (x : Fin 3 → ZMod 3) :
    1 - (x 0 + x 1 + x 2)^2 = ∑ t, weight t * ∏ j, x j ^ (exponent t j).val := by
  simp [Fin.sum_univ_succ,Fin.prod_univ_succ,weight,exponent]
  ring

private def powers {n : ℕ} (t : Fin n → Fin 7) (j : Fin 3) (i : Fin n) := exponent (t i) j

private def monomial {n : ℕ} (a : Fin n → Fin 3) (x : Fin n → ZMod 3) :=
  ∏ i, x i ^ (a i).val

private theorem expansion {n : ℕ} (x : Fin 3 → Fin n → ZMod 3) :
    (∏ i, (1 - (x 0 i + x 1 i + x 2 i)^2)) =
    ∑ t : Fin n → Fin 7, (∏ i, weight (t i)) * ∏ j, monomial (powers t j) (x j) := by
  have hi (i : Fin n) := coordinate_expansion (fun j => x j i)
  simp_rw [hi]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib,prod_comm]
  rfl

private theorem exists_low_degree {n : ℕ} (t : Fin n → Fin 7) :
    ∃ j, degree (powers t j) ≤ 2*n/3 := by
  have h (u : Fin 7) : ∑ j, (exponent u j).val ≤ 2 := by decide +revert
  have hb : ∑ j, degree (powers t j) ≤ 2*n := by
    unfold degree powers
    rw [sum_comm]
    simpa [Nat.mul_comm] using (sum_le_sum (s := univ) fun (i : Fin n) _ => h (t i))
  by_contra! hn
  simp only [Fin.sum_univ_succ] at hb
  have h0 := hn 0
  have h1 := hn (Fin.succ 0)
  have h2 := hn (Fin.succ (Fin.succ 0))
  omega

/-- Ternary exponent vectors of total degree at most `⌊2n/3⌋`. -/
def lowExponents (n : ℕ) : Finset (Fin n → Fin 3) :=
  univ.filter (fun a => degree a ≤ 2 * n / 3)


open PartyTensor

private theorem indicator {n : ℕ} {A : Finset (Fin n → ZMod 3)} (hA : IsCapSet A)
    (x : Fin 3 → A) :
    (∏ i : Fin n, (1 - ((x 0).val i + (x 1).val i + (x 2).val i)^2)) =
      if ∀ j k, x j = x k then 1 else 0 := by
  classical
  have hz : ∀ u : ZMod 3, 1-u^2 = if u = 0 then 1 else 0 := by decide
  simp_rw [hz,Fintype.prod_ite_zero,prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := hA _ (x 0).property _ (x 1).property _ (x 2).property (funext h)
    have hx : ∀ j, x j = x 1 := by
      intro j
      fin_cases j
      · exact Subtype.ext h1
      · rfl
      · exact Subtype.ext h2.symm
    exact fun j k => (hx j).trans (hx k).symm
  · intro h i
    rw [h 0 1, h 2 1]
    exact (by decide : ∀ u : ZMod 3, u+u+u=0) _

/-- The diagonal indexed by a cap set is a sum of at most three slices
per low-degree exponent vector. -/
theorem card_le_three_mul_lowExponents (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    A.card ≤ 3 * (lowExponents n).card := by
  classical
  let X := sharedRecord (K := ZMod 3) (univ : Finset (Fin 3)) A.card
  let e (j : Fin 3) : Fin (X.dim j) ≃ A := (finCongr (by simp [X,sharedRecord])).trans
    (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hc (a : ∀ j, Fin (X.dim j)) : X.coeff a =
      ∏ i, (1 - ((e 0 (a 0)).val i + (e 1 (a 1)).val i + (e 2 (a 2)).val i)^2) := by
    rw [indicator hA (fun j => e j (a j)),sharedRecord_coeff_eq_ite univ_nonempty]
    simp only [mem_univ,forall_const]
    congr 1
    apply propext
    have he (j k : Fin 3) : e j (a j) = e k (a k) ↔ (a j).val = (a k).val := by
      unfold e
      simp only [Equiv.trans_apply,Equiv.apply_eq_iff_eq]
      exact Fin.ext_iff
    simp_rw [he]
  let j (t : Fin n → Fin 7) := Classical.choose (exists_low_degree t)
  let key (t : Fin n → Fin 7) : Fin 3 × lowExponents n :=
    ⟨j t, powers t (j t), mem_filter.mpr ⟨mem_univ _,Classical.choose_spec (exists_low_degree t)⟩⟩
  let V (t : Fin n → Fin 7) (k : Fin 3) (z : Fin (X.dim k)) := monomial (powers t k) (e k z).val
  let W (t : Fin n → Fin 7) := ∏ i, weight (t i)
  let s (p : Fin 3 × lowExponents n) : SliceTerm (ZMod 3) X.dim :=
    ⟨p.1,fun z => monomial p.2.val (e _ z).val, fun a =>
      ∑ t : Fin n → Fin 7, if key t = p then W t * ∏ k : {k // k ≠ p.1}, V t k (a k) else 0⟩
  have hd (a : ∀ j, Fin (X.dim j)) : X.coeff a = ∑ p, (s p).eval a := by
    rw [hc, expansion (fun j => (e j (a j)).val)]
    simp only [s,SliceTerm.eval,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (j t)]
    change W t * (V t (j t) (a (j t)) * _) = V t (j t) (a (j t)) * (W t * _)
    ring
  have h := PartyTensor.sliceRank_le_sum X s hd
  simpa [X] using h

/-- Generating-function bound at `t = 3/5`. Cubing clears the
denominator of the degree threshold. -/
private theorem lowExponents_le (n : ℕ) : ((lowExponents n).card : ℝ) ≤ (2.756 : ℝ)^n := by
  let t : ℝ := 3/5
  let d := 2*n/3
  let M : ℝ := (lowExponents n).card
  have ht : 0 < t := by norm_num [t]
  have ht1 : t ≤ 1 := by norm_num [t]
  have hgf : (∑ a : Fin n → Fin 3, t ^ degree a) = (1+t+t^2)^n := by
    have h (a : Fin n → Fin 3) : t ^ degree a = ∏ i, t ^ (a i).val := by
      simp [degree,Finset.prod_pow_eq_pow_sum]
    simp_rw [h]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 3) => t ^ b.val)]
    simp [Fin.sum_univ_succ,add_assoc]
  have hb : M * t^d ≤ (1+t+t^2)^n := by
    rw [← hgf]
    calc
      M*t^d = ∑ _a ∈ lowExponents n, t^d := by simp [M]
      _ ≤ ∑ a ∈ lowExponents n, t ^ degree a := sum_le_sum fun _ ha =>
        pow_le_pow_of_le_one ht.le ht1 (mem_filter.mp ha).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hd : 3*d ≤ 2*n := by dsimp [d]; omega
  have hn : t^(2*n) ≤ t^(3*d) := pow_le_pow_of_le_one ht.le ht1 hd
  have hcube : (1+t+t^2)^3 ≤ (2.756:ℝ)^3 * t^2 := by norm_num [t]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  apply (mul_le_mul_iff_left₀ (pow_pos ht (2*n))).mp
  change M^3 * t^(2*n) ≤ _
  calc
    M^3 * t^(2*n) ≤ M^3 * t^(3*d) := by gcongr
    _ = (M*t^d)^3 := by rw [mul_pow,← pow_mul,Nat.mul_comm d]
    _ ≤ ((1+t+t^2)^n)^3 := pow_le_pow_left₀ (by positivity) hb _
    _ = ((1+t+t^2)^3)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ ((2.756:ℝ)^3*t^2)^n := pow_le_pow_left₀ (by positivity) hcube _
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm 3 n]

end CapSet

/-- The Ellenberg–Gijswijt bound for ternary cap sets. -/
theorem capSet_card_le (n : ℕ) (A : Finset (Fin n → ZMod 3)) (hA : IsCapSet A) :
    (A.card : ℝ) ≤ 3 * (2.756 : ℝ)^n := by
  have h := CapSet.card_le_three_mul_lowExponents n A hA
  exact (by exact_mod_cast h : (A.card : ℝ) ≤ 3 * ((CapSet.lowExponents n).card : ℝ)).trans
    (mul_le_mul_of_nonneg_left (CapSet.lowExponents_le n) (by norm_num))

end SOA.Quantum

#print axioms SOA.Quantum.exists_large_support
#print axioms SOA.Quantum.PartyTensor.sliceRank_sharedRecord
#print axioms SOA.Quantum.PartyTensor.subrank_le_sliceRank
#print axioms SOA.Quantum.PartyTensor.not_sliceRank_submultiplicative
#print axioms SOA.Quantum.PartyTensor.exists_sliceRank_lt_spectralPoint
#print axioms SOA.Quantum.capSet_card_le
