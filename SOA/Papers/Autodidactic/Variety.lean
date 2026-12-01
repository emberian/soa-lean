import Mathlib

/-!
# Barbour–Smolin variety of a graph: the maximum, and why only asymmetric graphs reach it

*The Autodidactic Universe* (§4.4, Eqs. (108)–(109)) defines the variety of a graph on `N` nodes
from the views of its nodes: "One way to describe the view of a node i is to consider the nth
neighborhood of i, denoted Nⁿ(i). This is a subgraph consisting of i and all the nodes connected
to i by n or fewer hops, plus all the links among them. One can then say two nodes i and j are
m-step distinguishable if m is the smallest integer such that the two neighborhoods, Nᵐ(i) and
Nᵐ(j) are not isomorphic. We define the distinguishability `D(i, j) = 1/m(i, j)` (108) … the graph
variety with the sum over all pairs, `V = ∑_{i<j} D(i, j)` (109)."

Its numerical section says: "we find evidence that for large N, a typical element of the
Erdös-Rényi ensemble with a fraction of connected edges p = 0.5 is likely to have all first
neighborhoods of nodes non-isomorphic to each other. This gives the maximum value of variety that
can be achieved with this definition." For the GraphWave variety (114) it says the opposite:
"typical members of Erdos-Renyi ensembles do not maximize variety."

## Conventions

* `nbhd G i m` is the ball `{j | edist i j ≤ m}` and `Nᵐ(i)` is the induced subgraph on it,
  compared up to (unrooted) graph isomorphism, exactly as the paper words it.
* If `Nᵐ(i) ≅ Nᵐ(j)` for every `m`, the paper's `m(i, j)` does not exist; we set `D(i, j) = 0`
  (no distinguishability), the only value consistent with `D = 1/m` as `m → ∞`.

## Main results

* `not_distinguishable_zero`: `N⁰(i) ≅ N⁰(j)` always, so `m(i, j) ≥ 1` and `0 ≤ D ≤ 1`;
  `distinguishability_eq_one_iff`: `D(i, j) = 1` iff the first neighbourhoods are not isomorphic.
* `variety_le`: `V(G) ≤ N(N-1)/2`, with equality iff all first neighbourhoods are pairwise
  non-isomorphic (`variety_eq_max_iff`; short, since `D ≤ 1` with equality iff distinguishable
  at radius `1`).
* `distinguishability_eq_zero_of_iso`: nodes exchanged by an automorphism are never
  distinguishable; hence `isAsymmetric_of_variety_eq_max`: **a maximal-variety graph has only
  the trivial automorphism.** `variety_lt_max_two`: no graph on two nodes is maximal.
* `card_simpleGraph_fin`: there are `2 ^ (N choose 2)` labelled graphs on `N` nodes, so
  `maxVarietyFraction N` is the probability that `G(N, 1/2)` has maximal variety.
* `variety_example6_eq_max`: **non-vacuity**, an explicit graph on 6 nodes attains the maximum.

## Open target: typical graphs have maximal variety

The paper's numerical claim, made precise, is `Tendsto maxVarietyFraction atTop (𝓝 1)`. It is
not proved here. The expected proof is an Erdős–Rényi style union bound over pairs `i ≠ j`, the
closed neighbourhoods `A = N[i]`, `B = N[j]` and bijections `σ : A ≃ B`: if `σ` is an isomorphism,
the edges on the pairs inside `A` that meet `A \ B` are determined by the edges on their images
inside `B`, and on `A ∩ B` the pairs moved by `σ` contain a third that are disjoint from their
images, so each `σ` costs a factor `2^{-Ω(N · #moved points)}`; together with binomial tail bounds
on `|A \ B|` and `|A|` this beats the `N^{2t}` bijections moving `t` points. The two missing
ingredients (the one-third selection lemma for the induced permutation of pairs and Chernoff
bounds for neighbourhood sizes, both over the counting measure on labelled graphs) are the
engineering obligation left by this lane.

## Fidelity

* **The claim relayed to us**, "variety is maximised by random graphs": for the neighbourhood
  variety (109) this is close to the paper, which says that for large `N` a typical
  `G(N, 1/2)` graph is likely to attain the maximum `N(N-1)/2` (numerical "evidence" about
  asymptotically almost all graphs, not a characterisation of the maximisers). For the GraphWave
  variety (114) it is the opposite of the paper, which says typical Erdős–Rényi graphs do *not*
  maximise it.
* **Barbour–Smolin** (hep-th/9203041, §4, read for this lane) is not the source of the "typical
  graphs are maximal" claim: the preliminary numerics they report (an earlier study, their [3],
  for the adjacency-row variety, not the neighbourhood one) found the opposite, "Extremal variety graphs are very special; they have much higher variety than the
  average value of the ensemble of randomly generated graphs", and "Graphs which are invariant
  under a symmetry operation cannot be extremal" (our `isAsymmetric_of_variety_eq_max`, for
  Eq. (109)). Their neighbourhood variety compares neighbourhoods "with one marked point" (rooted
  isomorphism) and sums `1/Rᵢ` with `Rᵢ = maxⱼ Kᵢⱼ`; Eq. (108)–(109) of the Autodidactic paper uses
  unrooted isomorphism and sums over pairs. We formalise the Autodidactic definition.
* **Negative test**: `variety_lt_max_two` shows the maximum is not attained for every `N`.
* **Non-vacuity**: `variety_example6_eq_max`.

## Bibliography

* S. Alexander et al., *The Autodidactic Universe*, arXiv:2104.03902 (v2, 2021), §4.4.
* J. Barbour, L. Smolin, *Extremal variety as the foundation of a cosmological quantum theory*,
  arXiv:hep-th/9203041 (1992), §4 ("Extremal variety graphs"); the paper's [59].
-/

open Finset

namespace SOA.Papers.Autodidactic

variable {V : Type*} (G : SimpleGraph V)

/-- The `m`-th neighbourhood ball of `i`: the nodes at most `m` hops from `i`. -/
def nbhd (i : V) (m : ℕ) : Set V := {j | G.edist i j ≤ m}

/-- Nodes `i` and `j` are distinguishable at radius `m`: `Nᵐ(i)` and `Nᵐ(j)` are not isomorphic. -/
def Distinguishable (m : ℕ) (i j : V) : Prop :=
  IsEmpty (G.induce (nbhd G i m) ≃g G.induce (nbhd G j m))

open Classical in
/-- The paper's `m(i, j)`, the least radius at which `i` and `j` are distinguishable (`0` if
there is none). -/
noncomputable def distIndex (i j : V) : ℕ :=
  if h : ∃ m, Distinguishable G m i j then Nat.find h else 0

/-- The distinguishability `D(i, j) = 1 / m(i, j)` (Eq. (108)), `0` if never distinguishable. -/
noncomputable def distinguishability (i j : V) : ℝ := (distIndex G i j : ℝ)⁻¹

/-- The variety `V = ∑_{i<j} D(i, j)` of a graph on `N` nodes (Eq. (109)). -/
noncomputable def variety {N : ℕ} (G : SimpleGraph (Fin N)) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), distinguishability G p.1 p.2

theorem nbhd_zero (i : V) : nbhd G i 0 = {i} := by
  ext j
  change G.edist i j ≤ ((0 : ℕ) : ℕ∞) ↔ j ∈ ({i} : Set V)
  rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Set.mem_singleton_iff,
    eq_comm]

theorem mem_nbhd_zero_iff {i j : V} : j ∈ nbhd G i 0 ↔ j = i := by
  rw [nbhd_zero, Set.mem_singleton_iff]

theorem nbhd_one [DecidableEq V] (i : V) : nbhd G i 1 = {j | j = i ∨ G.Adj i j} := by
  ext j
  simp only [nbhd, Set.mem_ofPred_eq, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  tauto

/-- Radius-zero neighbourhoods are single nodes, always isomorphic. -/
theorem not_distinguishable_zero (i j : V) : ¬ Distinguishable G 0 i j := by
  intro h
  have hi : ∀ x : nbhd G i 0, (x : V) = i := fun x => (mem_nbhd_zero_iff G).1 x.2
  have hj : ∀ x : nbhd G j 0, (x : V) = j := fun x => (mem_nbhd_zero_iff G).1 x.2
  refine h.false ⟨⟨fun _ => ⟨j, (mem_nbhd_zero_iff G).2 rfl⟩,
    fun _ => ⟨i, (mem_nbhd_zero_iff G).2 rfl⟩,
    fun x => Subtype.ext (hi x).symm, fun y => Subtype.ext (hj y).symm⟩, ?_⟩
  intro a b
  simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
  rw [hi a, hi b]
  simp

theorem distIndex_ne_zero_iff (i j : V) : distIndex G i j ≠ 0 ↔ ∃ m, Distinguishable G m i j := by
  classical
  unfold distIndex
  constructor
  · intro h; by_contra hne; rw [dite_eq_right_of_eq_false (eq_false hne)] at h; exact h rfl
  · intro h
    rw [dite_eq_left_of_eq_true (eq_true h)]
    intro h0
    exact not_distinguishable_zero G i j (h0 ▸ Nat.find_spec h)

theorem distinguishability_nonneg (i j : V) : 0 ≤ distinguishability G i j :=
  inv_nonneg.2 (Nat.cast_nonneg _)

theorem distinguishability_le_one (i j : V) : distinguishability G i j ≤ 1 := by
  unfold distinguishability
  by_cases h : distIndex G i j = 0
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)

/-- `D(i, j) = 1` exactly when the first neighbourhoods `N¹(i)` and `N¹(j)` are not isomorphic. -/
theorem distinguishability_eq_one_iff (i j : V) :
    distinguishability G i j = 1 ↔ Distinguishable G 1 i j := by
  classical
  unfold distinguishability
  rw [inv_eq_one, Nat.cast_eq_one]
  constructor
  · intro h
    have hne : distIndex G i j ≠ 0 := by rw [h]; exact one_ne_zero
    obtain hex := (distIndex_ne_zero_iff G i j).1 hne
    unfold distIndex at h
    rw [dite_eq_left_of_eq_true (eq_true hex)] at h
    exact h ▸ Nat.find_spec hex
  · intro h
    have hex : ∃ m, Distinguishable G m i j := ⟨1, h⟩
    unfold distIndex
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    refine le_antisymm (Nat.find_min' hex h) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    exact not_distinguishable_zero G i j (h0 ▸ Nat.find_spec hex)

/-- The number of pairs `i < j` of nodes. -/
theorem card_pairs_lt (N : ℕ) :
    (univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N.choose 2 := by
  have hc : N.choose 2 = (powersetCard 2 (univ : Finset (Fin N))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hc]
  refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
  · intro p hp q hq h
    simp only [mem_filter, mem_univ, true_and] at hp hq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset _) := h ▸ by simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset _) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at h1 h2
    ext <;> omega
  · intro s hs
    simp only [Finset.mem_powersetCard, subset_univ, true_and] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simp [h], rfl⟩
    · exact ⟨(b, a), by simp [h], Finset.pair_comm _ _⟩

/-- **The maximum variety.** `V(G) ≤ N(N-1)/2`. -/
theorem variety_le {N : ℕ} (G : SimpleGraph (Fin N)) : variety G ≤ N.choose 2 := by
  rw [variety, ← card_pairs_lt, ← nsmul_one, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => distinguishability_le_one G p.1 p.2

/-- **The paper's characterisation of the maximum.** `V(G) = N(N-1)/2` iff the first
neighbourhoods of any two distinct nodes are non-isomorphic. -/
theorem variety_eq_max_iff {N : ℕ} (G : SimpleGraph (Fin N)) :
    variety G = N.choose 2 ↔ ∀ i j : Fin N, i ≠ j → Distinguishable G 1 i j := by
  have hsym : ∀ i j : Fin N, Distinguishable G 1 i j → Distinguishable G 1 j i :=
    fun i j h => ⟨fun e => h.false e.symm⟩
  rw [variety, ← card_pairs_lt, ← nsmul_one, ← Finset.sum_const,
    Finset.sum_eq_sum_iff_of_le (fun p _ => distinguishability_le_one G p.1 p.2)]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (distinguishability_eq_one_iff G i j).1 (h (i, j) (by simp [hlt]))
    · exact hsym _ _ ((distinguishability_eq_one_iff G j i).1 (h (j, i) (by simp [hlt])))
  · intro h p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    exact (distinguishability_eq_one_iff G p.1 p.2).2 (h _ _ hp.ne)

/-- An automorphism carrying `i` to `j` carries every neighbourhood `Nᵐ(i)` onto `Nᵐ(j)`. -/
noncomputable def nbhdIsoOfIso (σ : G ≃g G) (i : V) (m : ℕ) :
    G.induce (nbhd G i m) ≃g G.induce (nbhd G (σ i) m) where
  toFun x := ⟨σ x, by
    show G.edist (σ i) (σ x) ≤ m; rw [σ.edist_eq]; exact x.2⟩
  invFun y := ⟨σ.symm y, by
    show G.edist i (σ.symm y) ≤ m
    have := σ.symm.edist_eq (σ i) y
    rw [RelIso.symm_apply_apply] at this; rw [this]; exact y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
    exact σ.map_adj_iff

/-- Nodes exchanged by an automorphism are never distinguishable: `D(i, σ i) = 0`. -/
theorem distinguishability_eq_zero_of_iso (σ : G ≃g G) (i : V) :
    distinguishability G i (σ i) = 0 := by
  have : distIndex G i (σ i) = 0 := by
    by_contra h
    obtain ⟨m, hm⟩ := (distIndex_ne_zero_iff G i (σ i)).1 h
    exact hm.false (nbhdIsoOfIso G σ i m)
  simp [distinguishability, this]

/-- **Maximal variety forces asymmetry**: a graph of maximal variety has no nontrivial
automorphism. -/
theorem isAsymmetric_of_variety_eq_max {N : ℕ} {G : SimpleGraph (Fin N)}
    (h : variety G = N.choose 2) (σ : G ≃g G) : σ = RelIso.refl _ := by
  refine RelIso.ext fun i => ?_
  change σ i = i
  by_contra hne
  have h1 := (distinguishability_eq_one_iff G i (σ i)).2 ((variety_eq_max_iff G).1 h i (σ i)
    (Ne.symm hne))
  rw [distinguishability_eq_zero_of_iso] at h1
  exact zero_ne_one h1

/-- **Negative test**: no graph on two nodes has maximal variety (swapping the nodes is an
automorphism). -/
theorem variety_lt_max_two (G : SimpleGraph (Fin 2)) : variety G < (2 : ℕ).choose 2 := by
  refine lt_of_le_of_ne (variety_le G) fun h => ?_
  let σ : G ≃g G :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [G.adj_comm] }
  have := congrArg (fun f : G ≃g G => f 0) (isAsymmetric_of_variety_eq_max h σ)
  simp [σ] at this

/-! ### Counting labelled graphs -/

/-- Labelled simple graphs on `V` are the subsets of the non-diagonal unordered pairs. -/
def simpleGraphEquivSet (V : Type*) :
    SimpleGraph V ≃ Set {e : Sym2 V // ¬ e.IsDiag} where
  toFun G := {e | e.1 ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, (⟨e, h⟩ : {e : Sym2 V // ¬ e.IsDiag}) ∈ s}
  left_inv G := by
    ext a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨⟨_, h⟩, _⟩; exact h
    · intro h; exact ⟨⟨by simpa using h.ne, h⟩, h.ne⟩
  right_inv s := by
    ext ⟨e, he⟩
    simp only [Set.mem_ofPred_eq, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨_, h⟩, _⟩; exact h
    · intro h; exact ⟨⟨he, h⟩, he⟩

/-- There are `2 ^ (N choose 2)` labelled simple graphs on `N` vertices. -/
theorem card_simpleGraph_fin (N : ℕ) : Fintype.card (SimpleGraph (Fin N)) = 2 ^ N.choose 2 := by
  classical
  rw [Fintype.card_congr (simpleGraphEquivSet (Fin N)), Fintype.card_set,
    Sym2.card_subtype_not_diag, Fintype.card_fin]

open Classical in
/-- The fraction of labelled graphs on `N` vertices whose variety is maximal. -/
noncomputable def maxVarietyFraction (N : ℕ) : ℝ :=
  ((univ.filter fun G : SimpleGraph (Fin N) => variety G = N.choose 2).card : ℝ) /
    Fintype.card (SimpleGraph (Fin N))

/-! ### Non-vacuity: a graph on six nodes with maximal variety -/

section Example

/-- Edges of a 6-node graph whose closed first neighbourhoods are pairwise non-isomorphic. -/
def example6Edges : List (ℕ × ℕ) := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]

/-- The graph on `Fin 6` with edges `example6Edges`. -/
def example6 : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.val, b.val) ∈ example6Edges ∨ (b.val, a.val) ∈ example6Edges)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel example6.Adj := fun a b => by unfold example6; infer_instance

variable {G}

theorem card_eq_of_induce_iso {s t : Set V} (e : G.induce s ≃g G.induce t) :
    Nat.card s = Nat.card t :=
  Nat.card_congr e.toEquiv

theorem card_adjPairs_eq_of_induce_iso {s t : Set V} (e : G.induce s ≃g G.induce t) :
    Nat.card {p : s × s // G.Adj p.1 p.2} = Nat.card {p : t × t // G.Adj p.1 p.2} := by
  refine Nat.card_congr
    { toFun := fun p => ⟨(e p.1.1, e p.1.2), (e.map_adj_iff.2 p.2 :)⟩
      invFun := fun q => ⟨(e.symm q.1.1, e.symm q.1.2), (e.symm.map_adj_iff.2 q.2 :)⟩
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }

theorem example6_distinguishable (i j : Fin 6) (hij : i ≠ j) : Distinguishable example6 1 i j := by
  refine ⟨fun e => ?_⟩
  have h1 := card_eq_of_induce_iso e
  have h2 := card_adjPairs_eq_of_induce_iso e
  rw [nbhd_one, nbhd_one] at h1 h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 h2
  revert h1 h2 hij
  fin_cases i <;> fin_cases j <;> decide

/-- **Non-vacuity**: the maximum `N(N-1)/2` of the variety is attained, by `example6` (`N = 6`). -/
theorem variety_example6_eq_max : variety example6 = (6 : ℕ).choose 2 :=
  (variety_eq_max_iff example6).2 example6_distinguishable

end Example

end SOA.Papers.Autodidactic
