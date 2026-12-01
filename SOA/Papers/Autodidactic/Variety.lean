import Mathlib
import SOA.Solomonoff.Prefix.Bounds
import SOA.Bounded.TimeBoundedMDL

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
* `tendsto_maxVarietyFraction_one`: **asymptotic maximal variety** — `Tendsto maxVarietyFraction
  atTop (𝓝 1)`, proving the paper's numerical observation for `G(N, 1/2)`.
* `incompressible_graph_fraction_ge`, `eventually_maxVariety_incompressible_fraction_gt`,
  `KP_encodeGraph_pathGraph_le`, `sophisticatedVariety`: **sophisticated variety** — at least
  `1 - 2^{-d}` of labelled graphs on `N` nodes have prefix Kolmogorov complexity
  `KP(G) ≥ N.choose 2 - d` (so typical maximal-variety graphs are algorithmically incompressible
  white noise), whereas structured graph families (`pathGraph N`) have `KP(G) ≤ O(log N)` and
  positive variety; gating variety by bounded description complexity separates structured graphs
  from random Erdős–Rényi noise.
* `soph_encodeGraph_le_nine_of_incompressible`, `eventually_maxVariety_low_soph_fraction_gt`,
  `typedGraphSoph`, `eventually_maxVariety_low_typedGraphSoph_fraction_gt`: **parameter-free
  Koppel sophistication of graphs** — without any user-chosen complexity budget `B`, and at a fixed
  `N`-independent significance constant `c`, at least `1 - 2^{-d}` of all labelled graphs on
  `Fin N` (and eventually strictly more than `1 - 2 * 2^{-d}` of all maximal-variety graphs
  `variety G = N.choose 2`) have intrinsic two-part Koppel sophistication `soph V c (encodeGraph G) ≤ 9`
  and typed `N`-vertex graph ensemble sophistication
  `typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + O(1) = O(log N)` (sharp up to `O(log N)` by
  `unbounded_KP_of_isTotalGraphModel`), proving that naive variety maximization selects lawless
  white noise even under parameter-free two-part MDL sophistication.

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

namespace SOA.Papers.Autodidactic

/-! ### Asymptotic maximal variety: `Tendsto maxVarietyFraction atTop (𝓝 1)` -/

section AsymptoticVariety

open Filter Topology

/-- Non-diagonal unordered vertex pairs on `Fin N`, the edge slots of a simple graph. -/
abbrev EdgeSlot (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

theorem card_edgeSlot (N : ℕ) : Fintype.card (EdgeSlot N) = N.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Bijection between labelled graphs on `Fin N` and Boolean assignments to edge slots. -/
noncomputable def graphEquivFun (N : ℕ) : SimpleGraph (Fin N) ≃ (EdgeSlot N → Bool) :=
  (simpleGraphEquivSet (Fin N)).trans
    { toFun := fun s e => @decide (e ∈ s) (Classical.propDecidable _)
      invFun := fun f => {e | f e = true}
      left_inv := fun s => by
        ext e
        simp only [Set.mem_ofPred_eq]
        by_cases h : e ∈ s <;> simp [h]
      right_inv := fun f => by
        funext e
        simp only [Set.mem_ofPred_eq]
        by_cases h : f e = true
        · rw [@decide_eq_true (f e = true) (Classical.propDecidable _) h, h]
        · rw [@decide_eq_false (f e = true) (Classical.propDecidable _) h,
            Bool.eq_false_iff.2 h] }

theorem graphEquivFun_adj {N : ℕ} (G : SimpleGraph (Fin N)) {a b : Fin N} (hab : a ≠ b) :
    graphEquivFun N G ⟨s(a, b), by simpa using hab⟩ = true ↔ G.Adj a b := by
  dsimp [graphEquivFun, simpleGraphEquivSet]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  simp [SimpleGraph.mem_edgeSet]

/-- Outside vertices `Fin N \ {u, v}`. -/
def outsideVerts {N : ℕ} (u v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => w ≠ u ∧ w ≠ v

theorem card_outsideVerts {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    (outsideVerts u v).card = N - 2 := by
  have heq : outsideVerts u v = univ \ ({u, v} : Finset (Fin N)) := by
    ext w
    simp [outsideVerts]
  rw [heq]
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset (Fin N)))
  rw [card_univ, Fintype.card_fin, Finset.card_pair huv] at hadd
  omega

open Classical in
/-- Outside vertices adjacent to `u` and non-adjacent to `v`. -/
noncomputable def diffSet {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) : Finset (Fin N) :=
  (outsideVerts u v).filter fun w => G.Adj u w ∧ ¬ G.Adj v w

theorem mem_nbhd_one_of_mem_diffSet {N : ℕ} {G : SimpleGraph (Fin N)} {u v w : Fin N}
    (hw : w ∈ diffSet G u v) : w ∈ nbhd G u 1 ∧ w ∉ nbhd G v 1 := by
  classical
  have hw' := Finset.mem_filter.1 hw
  have hout := (Finset.mem_filter.1 hw'.1).2
  rw [nbhd_one, nbhd_one]
  exact ⟨Or.inr hw'.2.1, fun h => h.elim hout.2 hw'.2.2⟩

/-- Incident edge slot `(u, w)` (when `b = true`) or `(v, w)` (when `b = false`) for
`w ∈ outsideVerts u v`. -/
def incEdge {N : ℕ} {u v : Fin N} (w : outsideVerts u v) (b : Bool) : EdgeSlot N :=
  if b then
    ⟨s(u, w.1), by
      rw [Sym2.mk_isDiag_iff]
      exact (Finset.mem_filter.1 w.2).2.1.symm⟩
  else
    ⟨s(v, w.1), by
      rw [Sym2.mk_isDiag_iff]
      exact (Finset.mem_filter.1 w.2).2.2.symm⟩

theorem incEdge_injective {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    Function.Injective (fun wb : outsideVerts u v × Bool => incEdge wb.1 wb.2) := by
  rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩ h
  have hw₁ := (Finset.mem_filter.1 w₁.2).2
  have hw₂ := (Finset.mem_filter.1 w₂.2).2
  cases b₁ <;> cases b₂ <;>
    simp only [incEdge, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq, Sym2.eq_iff] at h
  · rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (Subtype.ext h2) rfl
    · exact absurd h1.symm hw₂.2
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1.symm huv
    · exact absurd h1.symm hw₂.2
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 huv
    · exact absurd h1.symm hw₂.1
  · rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (Subtype.ext h2) rfl
    · exact absurd h1.symm hw₂.1

/-- Splitting all edge slots into `(outsideVerts u v → Bool × Bool)` and the remaining slots. -/
noncomputable def splitIncEquiv {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    (EdgeSlot N → Bool) ≃
      ((outsideVerts u v → Bool × Bool) ×
        ({e : EdgeSlot N //
          ¬ ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = e} → Bool)) where
  toFun ω :=
    (fun w => (ω (incEdge w true), ω (incEdge w false)),
     fun e => ω e.1)
  invFun pr e :=
    if h : ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = e then
      let wb := Classical.choose h
      if wb.2 then (pr.1 wb.1).1 else (pr.1 wb.1).2
    else pr.2 ⟨e, h⟩
  left_inv ω := by
    funext e
    dsimp only
    by_cases h : ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = e
    · rw [dite_eq_left h]
      set wb := Classical.choose h
      have hwb : incEdge wb.1 wb.2 = e := Classical.choose_spec h
      cases h2 : wb.2 <;> simp [← hwb, h2]
    · rw [dite_eq_right h]
  right_inv := by
    rintro ⟨f, r⟩
    ext
    · rename_i w
      dsimp only
      have ht : ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = incEdge w true :=
        ⟨(w, true), rfl⟩
      rw [dite_eq_left ht]
      have hspec : (fun wb : outsideVerts u v × Bool => incEdge wb.1 wb.2) (Classical.choose ht) =
          (fun wb : outsideVerts u v × Bool => incEdge wb.1 wb.2) (w, true) :=
        Classical.choose_spec ht
      have heq := incEdge_injective huv hspec
      rw [heq]
      simp
    · rename_i w
      dsimp only
      have hf : ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = incEdge w false :=
        ⟨(w, false), rfl⟩
      rw [dite_eq_left hf]
      have hspec : (fun wb : outsideVerts u v × Bool => incEdge wb.1 wb.2) (Classical.choose hf) =
          (fun wb : outsideVerts u v × Bool => incEdge wb.1 wb.2) (w, false) :=
        Classical.choose_spec hf
      have heq := incEdge_injective huv hspec
      rw [heq]
      simp
    · rename_i e
      dsimp only
      rw [dite_eq_right e.2]

/-- Exponential moment bound on `(α → Bool × Bool)`: at most `2^k * (7/8)^|α|` fraction of pairs
of subsets satisfy `#{w | f w = (true, false)} ≤ k`. -/
theorem card_filter_true_false_le (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    (((univ.filter fun f : α → Bool × Bool =>
        (univ.filter fun w : α => f w = (true, false)).card ≤ k).card : ℝ) /
      (Fintype.card (α → Bool × Bool) : ℝ)) ≤
      (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ Fintype.card α := by
  let wt : Bool × Bool → ℝ := fun b => if b = (true, false) then (1 / 2 : ℝ) else 1
  have hwt_sum : ∑ b : Bool × Bool, wt b = 7 / 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    norm_num [wt]
  have hprod_eq : ∀ f : α → Bool × Bool,
      ∏ w : α, wt (f w) = (1 / 2 : ℝ) ^ (univ.filter fun w : α => f w = (true, false)).card := by
    intro f
    simp only [wt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsum_all : ∑ f : α → Bool × Bool, ∏ w : α, wt (f w) = (7 / 2 : ℝ) ^ Fintype.card α := by
    rw [← Fintype.prod_sum (fun (_ : α) (b : Bool × Bool) => wt b)]
    simp only [Finset.prod_const, card_univ, hwt_sum]
  set bad := univ.filter fun f : α → Bool × Bool =>
    (univ.filter fun w : α => f w = (true, false)).card ≤ k
  have hmarkov : (bad.card : ℝ) * (1 / 2 : ℝ) ^ k ≤ (7 / 2 : ℝ) ^ Fintype.card α := by
    calc (bad.card : ℝ) * (1 / 2 : ℝ) ^ k
        = ∑ _f ∈ bad, (1 / 2 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ bad, ∏ w : α, wt (f w) := by
          refine Finset.sum_le_sum fun f hf => ?_
          rw [hprod_eq f]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.1 hf).2
      _ ≤ ∑ f : α → Bool × Bool, ∏ w : α, wt (f w) :=
          Finset.sum_le_univ_sum_of_nonneg fun f => by
            rw [hprod_eq f]; positivity
      _ = (7 / 2 : ℝ) ^ Fintype.card α := hsum_all
  have hcard : (Fintype.card (α → Bool × Bool) : ℝ) = (4 : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
    norm_num
  rw [hcard, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hmarkov (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  have hcancel : (2 : ℝ) ^ k * ((bad.card : ℝ) * (1 / 2 : ℝ) ^ k) = bad.card := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hrhs : (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ Fintype.card α * (4 : ℝ) ^ Fintype.card α =
      (2 : ℝ) ^ k * (7 / 2 : ℝ) ^ Fintype.card α := by
    rw [mul_assoc, ← mul_pow]
    congr 1
    norm_num
  linarith

open Classical in
/-- Tail bound for `|diffSet G u v| ≤ k` over uniform `SimpleGraph (Fin N)`. -/
theorem badDiff_fraction_le {N : ℕ} {u v : Fin N} (huv : u ≠ v) (k : ℕ) :
    (((univ.filter fun G : SimpleGraph (Fin N) => (diffSet G u v).card ≤ k).card : ℝ) /
      (Fintype.card (SimpleGraph (Fin N)) : ℝ)) ≤
      (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ (N - 2) := by
  let e := (graphEquivFun N).trans (splitIncEquiv huv)
  let P : (outsideVerts u v → Bool × Bool) → Prop := fun f =>
    (univ.filter fun w : outsideVerts u v => f w = (true, false)).card ≤ k
  have hiff : ∀ G : SimpleGraph (Fin N), (diffSet G u v).card ≤ k ↔ P (e G).1 := by
    intro G
    suffices (diffSet G u v).card =
        (univ.filter fun w : outsideVerts u v => (e G).1 w = (true, false)).card by
      rw [this]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.1 hw).1⟩) ?_ ?_ ?_
    · intro w hw
      have hw' := Finset.mem_filter.1 hw
      have hout := (Finset.mem_filter.1 hw'.1).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply,
        splitIncEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
      have hu : graphEquivFun N G (incEdge ⟨w, hw'.1⟩ true) = true := by
        simpa [incEdge] using (graphEquivFun_adj G hout.1.symm).2 hw'.2.1
      have hv : graphEquivFun N G (incEdge ⟨w, hw'.1⟩ false) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        exact hw'.2.2 ((graphEquivFun_adj G hout.2.symm).1 (by simpa [incEdge] using htrue))
      exact ⟨hu, hv⟩
    · intro w₁ hw₁ w₂ hw₂ h; exact congrArg Subtype.val h
    · intro w hw
      have hw' := (Finset.mem_filter.1 hw).2
      have hout := (Finset.mem_filter.1 w.2).2
      simp only [e, Equiv.trans_apply, splitIncEquiv, Equiv.coe_fn_mk, Prod.mk.injEq] at hw'
      have hu : G.Adj u w.1 :=
        (graphEquivFun_adj G hout.1.symm).1 (by simpa [incEdge] using hw'.1)
      have hv : ¬ G.Adj v w.1 := by
        intro hadj
        have := (graphEquivFun_adj G hout.2.symm).2 hadj
        simp [incEdge] at hw'
        rw [this] at hw'
        exact Bool.noConfusion hw'.2
      exact ⟨w.1, Finset.mem_filter.2 ⟨w.2, hu, hv⟩, Subtype.ext rfl⟩
  let Rest := {slot : EdgeSlot N //
    ¬ ∃ wb : outsideVerts u v × Bool, incEdge wb.1 wb.2 = slot} → Bool
  have hcard_bad :
      (univ.filter fun G : SimpleGraph (Fin N) => (diffSet G u v).card ≤ k).card =
        (univ.filter P).card * Fintype.card Rest := by
    rw [← Fintype.card_coe]
    have hbij : {G : SimpleGraph (Fin N) // G ∈ univ.filter fun G => (diffSet G u v).card ≤ k} ≃
        {f // f ∈ univ.filter P} × Rest :=
      { toFun := fun G =>
          (⟨(e G.1).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff G.1).1 (Finset.mem_filter.1 G.2).2⟩⟩,
           (e G.1).2)
        invFun := fun fr =>
          ⟨e.symm (fr.1.1, fr.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (hiff _).2 (by simp [(Finset.mem_filter.1 fr.1.2).2])⟩⟩
        left_inv := fun G => Subtype.ext (by simp)
        right_inv := fun fr => by ext <;> simp }
    rw [Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_coe]
  have hcard_all : Fintype.card (SimpleGraph (Fin N)) =
      Fintype.card (outsideVerts u v → Bool × Bool) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hrest_pos : (0 : ℝ) < Fintype.card Rest := by
    exact_mod_cast Fintype.card_pos (α := Rest)
  rw [hcard_bad, hcard_all, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hrest_pos.ne']
  have h1 := card_filter_true_false_le (outsideVerts u v) k
  rwa [Fintype.card_coe, card_outsideVerts huv] at h1

/-- Compatibility of `G` with an edge-preserving map `φ : K₀ → Fin N` on a `k`-subset `K₀`. -/
def Compat {N : ℕ} (K₀ : Finset (Fin N)) (φ : K₀ → Fin N) (G : SimpleGraph (Fin N)) : Prop :=
  ∀ x y : K₀, x ≠ y → (G.Adj x.1 y.1 ↔ G.Adj (φ x) (φ y))

theorem exists_compat_of_not_distinguishable {N : ℕ} {G : SimpleGraph (Fin N)} {u v : Fin N}
    {k : ℕ} (hk : k ≤ (diffSet G u v).card) (hiso : ¬ Distinguishable G 1 u v) :
    ∃ K₀ ∈ powersetCard k (univ : Finset (Fin N)),
      ∃ φ : K₀ → Fin N, Function.Injective φ ∧ (∀ x : K₀, φ x ∉ K₀) ∧ Compat K₀ φ G := by
  classical
  rw [Distinguishable, not_isEmpty_iff] at hiso
  obtain ⟨e⟩ := hiso
  obtain ⟨K₀, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨K₀, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hKcard⟩, ?_⟩
  have hin_u : ∀ x : K₀, x.1 ∈ nbhd G u 1 := fun x =>
    (mem_nbhd_one_of_mem_diffSet (hKsub x.2)).1
  have hnot_v : ∀ x : K₀, x.1 ∉ nbhd G v 1 := fun x =>
    (mem_nbhd_one_of_mem_diffSet (hKsub x.2)).2
  let φ : K₀ → Fin N := fun x => (e ⟨x.1, hin_u x⟩).1
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y hxy
    have he : e ⟨x.1, hin_u x⟩ = e ⟨y.1, hin_u y⟩ := Subtype.ext hxy
    have hx := e.injective he
    exact Subtype.ext (Subtype.mk.inj hx)
  · intro x hx
    exact hnot_v ⟨φ x, hx⟩ (e ⟨x.1, hin_u x⟩).2
  · intro x y _
    have h := e.map_rel_iff' (a := ⟨x.1, hin_u x⟩) (b := ⟨y.1, hin_u y⟩)
    simpa [SimpleGraph.induce, φ] using h.symm

open Classical in
/-- For fixed `K₀` of size `k` and injective `φ : K₀ → Fin N` with image disjoint from `K₀`, at
most `2^(N.choose 2 - k.choose 2)` graphs satisfy `Compat K₀ φ G`. -/
theorem card_compat_le {N : ℕ} {K₀ : Finset (Fin N)} (φ : K₀ → Fin N)
    (hφ_inj : Function.Injective φ) (hφ_disj : ∀ x : K₀, φ x ∉ K₀) :
    ((univ.filter (Compat K₀ φ)).card : ℝ) / (Fintype.card (SimpleGraph (Fin N)) : ℝ) ≤
      (1 / 2 : ℝ) ^ K₀.card.choose 2 := by
  let InPred : EdgeSlot N → Prop := fun e => ∀ z ∈ e.1, z ∈ K₀
  let OutSlot := {e : EdgeSlot N // ¬ InPred e}
  let res : SimpleGraph (Fin N) → (OutSlot → Bool) := fun G e => graphEquivFun N G e.1
  have hres_injOn : Set.InjOn res ((univ.filter (Compat K₀ φ) : Finset _) : Set _) := by
    intro G₁ hG₁_mem G₂ hG₂_mem hres
    refine SimpleGraph.ext ?_
    funext a b
    apply propext
    by_cases hab : a = b
    · subst hab; simp [SimpleGraph.irrefl]
    by_cases hK : a ∈ K₀ ∧ b ∈ K₀
    · let x : K₀ := ⟨a, hK.1⟩
      let y : K₀ := ⟨b, hK.2⟩
      have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
      have hφxy : φ x ≠ φ y := fun h => hxy (hφ_inj h)
      have hG₁ := (Finset.mem_filter.1 hG₁_mem).2 x y hxy
      have hG₂ := (Finset.mem_filter.1 hG₂_mem).2 x y hxy
      let e' : EdgeSlot N := ⟨s(φ x, φ y), by simpa using hφxy⟩
      have hout' : ¬ InPred e' := fun hin =>
        hφ_disj x (hin (φ x) (Sym2.mem_iff.2 (.inl rfl)))
      have heq : graphEquivFun N G₁ e' = graphEquivFun N G₂ e' := congrFun hres ⟨e', hout'⟩
      have hiff : G₁.Adj (φ x) (φ y) ↔ G₂.Adj (φ x) (φ y) := by
        rw [← graphEquivFun_adj G₁ hφxy, ← graphEquivFun_adj G₂ hφxy, heq]
      exact hG₁.trans (hiff.trans hG₂.symm)
    · let e : EdgeSlot N := ⟨s(a, b), by simpa using hab⟩
      have hout : ¬ InPred e := fun hin =>
        hK ⟨hin a (Sym2.mem_iff.2 (.inl rfl)), hin b (Sym2.mem_iff.2 (.inr rfl))⟩
      have heq : graphEquivFun N G₁ e = graphEquivFun N G₂ e := congrFun hres ⟨e, hout⟩
      rw [← graphEquivFun_adj G₁ hab, ← graphEquivFun_adj G₂ hab, heq]
  have hcard_compat : (univ.filter (Compat K₀ φ)).card ≤ 2 ^ Fintype.card OutSlot := by
    calc (univ.filter (Compat K₀ φ)).card
        = ((univ.filter (Compat K₀ φ)).image res).card :=
          (Finset.card_image_of_injOn hres_injOn).symm
      _ ≤ (univ : Finset (OutSlot → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ Fintype.card OutSlot := by rw [card_univ, Fintype.card_fun, Fintype.card_bool]
  let inEmbed : {e : Sym2 K₀ // ¬ e.IsDiag} → {e : EdgeSlot N // InPred e} := fun e =>
    ⟨⟨Sym2.map Subtype.val e.1, by
        rw [Sym2.isDiag_map Subtype.val_injective]
        exact e.2⟩,
     by
        rcases e with ⟨q, -⟩
        induction q using Sym2.ind with
        | _ x y =>
          intro z hz
          change z ∈ (s(x.1, y.1) : Sym2 (Fin N)) at hz
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Subtype.prop _⟩
  have hinEmbed_inj : Function.Injective inEmbed := by
    intro e₁ e₂ h
    have h1 : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 :=
      congrArg (fun u => u.1.1) h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective h1)
  have hk_le_in : K₀.card.choose 2 ≤ Fintype.card {e : EdgeSlot N // InPred e} := by
    calc K₀.card.choose 2
        = Fintype.card {e : Sym2 K₀ // ¬ e.IsDiag} := by
            rw [Sym2.card_subtype_not_diag, Fintype.card_coe]
      _ ≤ Fintype.card {e : EdgeSlot N // InPred e} :=
            Fintype.card_le_of_injective inEmbed hinEmbed_inj
  have hsum_slots :
      Fintype.card {e : EdgeSlot N // InPred e} + Fintype.card OutSlot = N.choose 2 := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      Finset.card_filter_add_card_filter_not, card_univ, card_edgeSlot]
  have hout_add : Fintype.card OutSlot + K₀.card.choose 2 ≤ N.choose 2 := by omega
  rw [card_simpleGraph_fin, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  calc ((univ.filter (Compat K₀ φ)).card : ℝ)
      ≤ ((2 ^ Fintype.card OutSlot : ℕ) : ℝ) := by exact_mod_cast hcard_compat
    _ = (2 : ℝ) ^ Fintype.card OutSlot := by norm_cast
    _ = (1 / 2 : ℝ) ^ K₀.card.choose 2 * (2 : ℝ) ^ (Fintype.card OutSlot + K₀.card.choose 2) := by
          rw [pow_add, mul_comm, mul_assoc, ← mul_pow]
          norm_num
    _ ≤ (1 / 2 : ℝ) ^ K₀.card.choose 2 * (2 : ℝ) ^ N.choose 2 := by
          gcongr
          norm_num

open Classical in
/-- Union bound for Event 2 (`k ≤ |diffSet G u v| ∧ ¬ Distinguishable G 1 u v`) for fixed `u ≠ v`. -/
theorem badIso_fraction_le (N k : ℕ) (u v : Fin N) :
    (((univ.filter fun G : SimpleGraph (Fin N) =>
        k ≤ (diffSet G u v).card ∧ ¬ Distinguishable G 1 u v).card : ℝ) /
      (Fintype.card (SimpleGraph (Fin N)) : ℝ)) ≤
      (2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2 := by
  let validPhi (K₀ : Finset (Fin N)) : Finset (K₀ → Fin N) :=
    univ.filter fun φ : K₀ → Fin N => Function.Injective φ ∧ ∀ x : K₀, φ x ∉ K₀
  have hsub : (univ.filter fun G : SimpleGraph (Fin N) =>
        k ≤ (diffSet G u v).card ∧ ¬ Distinguishable G 1 u v) ⊆
      (powersetCard k (univ : Finset (Fin N))).biUnion fun K₀ =>
        (validPhi K₀).biUnion fun φ => univ.filter (Compat K₀ φ) := by
    intro G hG
    have hG' := (Finset.mem_filter.1 hG).2
    obtain ⟨K₀, hK₀, φ, hinj, hdisj, hcompat⟩ := exists_compat_of_not_distinguishable hG'.1 hG'.2
    exact Finset.mem_biUnion.2 ⟨K₀, hK₀, Finset.mem_biUnion.2
      ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hdisj⟩,
       Finset.mem_filter.2 ⟨Finset.mem_univ _, hcompat⟩⟩⟩
  have hcard_le :
      ((univ.filter fun G : SimpleGraph (Fin N) =>
          k ≤ (diffSet G u v).card ∧ ¬ Distinguishable G 1 u v).card : ℝ) ≤
        ∑ K₀ ∈ powersetCard k (univ : Finset (Fin N)),
          ∑ φ ∈ validPhi K₀, ((univ.filter (Compat K₀ φ)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun K₀ _ => Finset.card_biUnion_le))
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  rw [div_le_iff₀ hpos]
  refine hcard_le.trans ?_
  have hinner : ∀ K₀ ∈ powersetCard k (univ : Finset (Fin N)),
      (∑ φ ∈ validPhi K₀, ((univ.filter (Compat K₀ φ)).card : ℝ)) ≤
        (N : ℝ) ^ k * ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N))) := by
    intro K₀ hK₀
    have hKcard : K₀.card = k := (Finset.mem_powersetCard.1 hK₀).2
    calc ∑ φ ∈ validPhi K₀, ((univ.filter (Compat K₀ φ)).card : ℝ)
        ≤ ∑ _φ ∈ validPhi K₀,
            ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N))) := by
          refine Finset.sum_le_sum fun φ hφ => ?_
          have hφ' := (Finset.mem_filter.1 hφ).2
          have hc := (div_le_iff₀ hpos).1 (card_compat_le φ hφ'.1 hφ'.2)
          rwa [hKcard] at hc
      _ = (validPhi K₀).card *
            ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ k *
            ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N))) := by
          have hphi_card : (validPhi K₀).card ≤ N ^ k := by
            calc (validPhi K₀).card ≤ (univ : Finset (K₀ → Fin N)).card :=
                  Finset.card_filter_le _ _
              _ = N ^ k := by
                  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hKcard]
          gcongr
          exact_mod_cast hphi_card
  have hpow_card : (powersetCard k (univ : Finset (Fin N))).card ≤ 2 ^ N := by
    have hsubp : powersetCard k (univ : Finset (Fin N)) ⊆ powerset (univ : Finset (Fin N)) :=
      fun s hs => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hs).1
    calc (powersetCard k (univ : Finset (Fin N))).card
        ≤ (powerset (univ : Finset (Fin N))).card := Finset.card_le_card hsubp
      _ = 2 ^ N := by rw [Finset.card_powerset, card_univ, Fintype.card_fin]
  calc ∑ K₀ ∈ powersetCard k (univ : Finset (Fin N)),
          ∑ φ ∈ validPhi K₀, ((univ.filter (Compat K₀ φ)).card : ℝ)
      ≤ ∑ _K₀ ∈ powersetCard k (univ : Finset (Fin N)),
          (N : ℝ) ^ k * ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N))) :=
        Finset.sum_le_sum hinner
    _ = (powersetCard k (univ : Finset (Fin N))).card *
          ((N : ℝ) ^ k * ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N *
          ((N : ℝ) ^ k * ((1 / 2 : ℝ) ^ k.choose 2 * Fintype.card (SimpleGraph (Fin N)))) := by
        gcongr
        exact_mod_cast hpow_card
    _ = (2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2 *
          Fintype.card (SimpleGraph (Fin N)) := by ring

private theorem linear_le_two_pow_aux : ∀ m : ℕ, 11 ≤ m → 36 * m + 27 ≤ 2 ^ m := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : 2 ^ (11 + (d + 1)) = 2 * 2 ^ (11 + d) := by rw [← add_assoc, pow_succ']
    have h1 := ih (Nat.le_add_right 11 d)
    omega

private theorem second_term_le_half_pow {N : ℕ} (hN : 370 ≤ N) :
    let k := (N - 2) / 8
    (N : ℝ) ^ 2 * ((2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) ≤ (1 / 2 : ℝ) ^ k := by
  intro k
  have hk46 : 46 ≤ k := by dsimp [k]; omega
  have hN_le : N ≤ 9 * k := by dsimp [k]; omega
  have hm11 : 11 ≤ k / 4 := by omega
  have hN_pow : N ≤ 2 ^ (k / 4) := by
    have hlin := linear_le_two_pow_aux (k / 4) hm11
    have hk_div : k ≤ 4 * (k / 4) + 3 := by omega
    omega
  have hexp_le : 2 * (k / 4) + N + (k / 4) * k + k ≤ k.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_sub_one]
    have hq : k / 4 ≤ k := Nat.div_le_self k 4
    have h4 : 4 * (k / 4) ≤ k := Nat.mul_div_le k 4
    have hmul : 4 * ((k / 4) * k) ≤ k * k := by
      calc 4 * ((k / 4) * k) = (4 * (k / 4)) * k := by ring
        _ ≤ k * k := Nat.mul_le_mul_right k h4
    have hk_sq : 46 * k ≤ k * k := Nat.mul_le_mul_right k hk46
    omega
  have hN_real : (N : ℝ) ≤ (2 : ℝ) ^ (k / 4) := by exact_mod_cast hN_pow
  calc (N : ℝ) ^ 2 * ((2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2)
      ≤ ((2 : ℝ) ^ (k / 4)) ^ 2 * ((2 : ℝ) ^ N * ((2 : ℝ) ^ (k / 4)) ^ k *
          (1 / 2 : ℝ) ^ k.choose 2) := by
        gcongr
    _ = (2 : ℝ) ^ (2 * (k / 4) + N + (k / 4) * k) * (1 / 2 : ℝ) ^ k.choose 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm ((k / 4) : ℕ) 2]
        simp only [pow_add]
        ring
    _ ≤ (2 : ℝ) ^ (2 * (k / 4) + N + (k / 4) * k) *
          (1 / 2 : ℝ) ^ (2 * (k / 4) + N + (k / 4) * k + k) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le) (by positivity)
    _ = (1 / 2 : ℝ) ^ k := by
        rw [pow_add ((1 / 2 : ℝ)), ← mul_assoc, ← mul_pow]
        norm_num

private theorem first_term_le_three_fourths {N : ℕ} (_hN : 2 ≤ N) :
    let k := (N - 2) / 8
    (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ (N - 2) ≤ (3 / 4 : ℝ) ^ k := by
  intro k
  have h8k : 8 * k ≤ N - 2 := by dsimp [k]; omega
  calc (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ (N - 2)
      ≤ (2 : ℝ) ^ k * (7 / 8 : ℝ) ^ (8 * k) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) h8k) (by positivity)
    _ = (2 * (7 / 8 : ℝ) ^ 8) ^ k := by rw [pow_mul, ← mul_pow]
    _ ≤ (3 / 4 : ℝ) ^ k := by
        gcongr
        norm_num

theorem maxVarietyFraction_le_one (N : ℕ) : maxVarietyFraction N ≤ 1 := by
  classical
  unfold maxVarietyFraction
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

theorem one_sub_maxVarietyFraction_le {N : ℕ} (hN : 370 ≤ N) :
    let k := (N - 2) / 8
    1 - maxVarietyFraction N ≤ (N : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
  classical
  intro k
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (SimpleGraph (Fin N))))
    (p := fun G : SimpleGraph (Fin N) => variety G = N.choose 2)
  rw [card_univ] at hsplit
  have h1sub : 1 - maxVarietyFraction N =
      ((univ.filter fun G : SimpleGraph (Fin N) => ¬ variety G = N.choose 2).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin N)) : ℝ) := by
    unfold maxVarietyFraction
    rw [one_sub_div hpos.ne']
    congr 1
    have hcast : ((univ.filter fun G : SimpleGraph (Fin N) => variety G = N.choose 2).card : ℝ) +
        ((univ.filter fun G : SimpleGraph (Fin N) => ¬ variety G = N.choose 2).card : ℝ) =
        (Fintype.card (SimpleGraph (Fin N)) : ℝ) := by exact_mod_cast hsplit
    linarith
  rw [h1sub]
  let pairsNe : Finset (Fin N × Fin N) := univ.filter fun p => p.1 ≠ p.2
  have hunion : (univ.filter fun G : SimpleGraph (Fin N) => ¬ variety G = N.choose 2) ⊆
      pairsNe.biUnion (fun p =>
        (univ.filter fun G : SimpleGraph (Fin N) => (diffSet G p.1 p.2).card ≤ k) ∪
        (univ.filter fun G : SimpleGraph (Fin N) =>
          k ≤ (diffSet G p.1 p.2).card ∧ ¬ Distinguishable G 1 p.1 p.2)) := by
    intro G hG
    have hnot := (Finset.mem_filter.1 hG).2
    rw [variety_eq_max_iff] at hnot
    push Not at hnot
    obtain ⟨u, v, huv, hnd⟩ := hnot
    refine Finset.mem_biUnion.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩, ?_⟩
    rcases le_total (diffSet G u v).card k with hle | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge, hnd⟩)
  have hcard_u :
      ((univ.filter fun G : SimpleGraph (Fin N) => ¬ variety G = N.choose 2).card : ℝ) ≤
        ∑ p ∈ pairsNe,
          (((univ.filter fun G : SimpleGraph (Fin N) => (diffSet G p.1 p.2).card ≤ k).card : ℝ) +
           ((univ.filter fun G : SimpleGraph (Fin N) =>
              k ≤ (diffSet G p.1 p.2).card ∧ ¬ Distinguishable G 1 p.1 p.2).card : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hunion).trans
      ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun p _ => Finset.card_union_le _ _))
  have hpairs_card : (pairsNe.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hc : pairsNe.card ≤ N ^ 2 := by
      calc pairsNe.card ≤ (univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
        _ = N ^ 2 := by rw [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    exact_mod_cast hc
  calc ((univ.filter fun G : SimpleGraph (Fin N) => ¬ variety G = N.choose 2).card : ℝ) /
          (Fintype.card (SimpleGraph (Fin N)) : ℝ)
      ≤ (∑ p ∈ pairsNe,
          (((univ.filter fun G : SimpleGraph (Fin N) => (diffSet G p.1 p.2).card ≤ k).card : ℝ) /
             (Fintype.card (SimpleGraph (Fin N)) : ℝ) +
           ((univ.filter fun G : SimpleGraph (Fin N) =>
              k ≤ (diffSet G p.1 p.2).card ∧ ¬ Distinguishable G 1 p.1 p.2).card : ℝ) /
             (Fintype.card (SimpleGraph (Fin N)) : ℝ))) := by
        refine (div_le_div_of_nonneg_right hcard_u hpos.le).trans_eq ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ => add_div _ _ _
    _ ≤ ∑ _p ∈ pairsNe,
          ((3 / 4 : ℝ) ^ k + (2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) := by
        refine Finset.sum_le_sum fun p hp => add_le_add ?_ (badIso_fraction_le N k p.1 p.2)
        have huv : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        exact (badDiff_fraction_le huv k).trans (first_term_le_three_fourths (by omega))
    _ = pairsNe.card *
          ((3 / 4 : ℝ) ^ k + (2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 *
          ((3 / 4 : ℝ) ^ k + (2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) := by
        gcongr
    _ = (N : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k +
          (N : ℝ) ^ 2 * ((2 : ℝ) ^ N * (N : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) := by ring
    _ ≤ (N : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
        gcongr
        exact second_term_le_half_pow hN

/-- **Asymptotically almost all labelled graphs attain maximal Barbour–Smolin variety.**
For `G(N, 1/2)`, the fraction of graphs whose closed first neighbourhoods are pairwise
non-isomorphic (hence `variety G = N.choose 2`) tends to `1` as `N → ∞`. -/
theorem tendsto_maxVarietyFraction_one : Tendsto maxVarietyFraction atTop (𝓝 1) := by
  have hk_top : Tendsto (fun N : ℕ => (N - 2) / 8) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨8 * b + 2, fun N hN => ?_⟩
    omega
  have h1 : Tendsto (fun k : ℕ => ((8 * k + 9 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    have h34 : ∀ k : ℕ, (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ := fun k => by
      rw [← inv_pow]; congr 1; norm_num
    have hpow2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simp_rw [h34, ← div_eq_mul_inv]
      exact tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
    have hpow1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 1 * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simp_rw [h34, ← div_eq_mul_inv]
      exact tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hpow0 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlin : (fun k : ℕ => ((8 * k + 9 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ k) =
        fun k : ℕ => 64 * ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k) +
          144 * ((k : ℝ) ^ 1 * (3 / 4 : ℝ) ^ k) + 81 * (3 / 4 : ℝ) ^ k := by
      funext k; ring
    rw [hlin]
    simpa using ((hpow2.const_mul 64).add (hpow1.const_mul 144)).add (hpow0.const_mul 81)
  have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr : Tendsto (fun N : ℕ =>
      ((8 * ((N - 2) / 8 : ℕ) + 9 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((N - 2) / 8) +
        (1 / 2 : ℝ) ^ ((N - 2) / 8)) atTop (𝓝 0) := by
    simpa using (h1.comp hk_top).add (h2.comp hk_top)
  have hsub_zero : Tendsto (fun N => 1 - maxVarietyFraction N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
    · filter_upwards with N
      linarith [maxVarietyFraction_le_one N]
    · filter_upwards [eventually_ge_atTop 370] with N hN
      have hle := one_sub_maxVarietyFraction_le hN
      have hN_bound : (N : ℝ) ≤ 8 * (((N - 2) / 8 : ℕ) : ℝ) + 9 := by
        have : N ≤ 8 * ((N - 2) / 8) + 9 := by omega
        exact_mod_cast this
      refine hle.trans ?_
      gcongr
  have := hsub_zero.const_sub 1
  simpa using this

end AsymptoticVariety

/-! ### Sophisticated Variety: separating algorithmic structure from Erdős–Rényi noise -/

section SophisticatedVariety

open Filter Topology SOA.Solomonoff

/-- Canonical list of ordered vertex pairs `(i, j)` with `i < j` on `Fin N`. -/
def pairsLtList (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i =>
    ((List.finRange N).drop (i.val + 1)).map fun j => (i, j)

theorem mem_pairsLtList {N : ℕ} {p : Fin N × Fin N} :
    p ∈ pairsLtList N ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp only [pairsLtList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨b, hb, rfl, rfl⟩⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hb
    rw [List.getElem_drop, List.getElem_finRange] at hget
    have hval : (Fin.cast List.length_finRange ⟨a.val + 1 + k, _⟩ : Fin N).val = b.val :=
      congrArg Fin.val hget
    simp only [Fin.val_cast] at hval
    change a.val < b.val
    omega
  · intro hij
    change i.val < j.val at hij
    have hk : j.val - (i.val + 1) < ((List.finRange N).drop (i.val + 1)).length := by
      simp only [List.length_drop, List.length_finRange]; omega
    have hget : ((List.finRange N).drop (i.val + 1))[j.val - (i.val + 1)] = j := by
      rw [List.getElem_drop, List.getElem_finRange]
      ext
      simp only [Fin.val_cast]
      omega
    exact ⟨i, ⟨j, hget ▸ List.getElem_mem hk, rfl, rfl⟩⟩

private theorem sum_range_sub_succ (N : ℕ) :
    ((List.range N).map fun i => N - (i + 1)).sum = N.choose 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_sub_cancel_right,
      List.map_map]
    have hfn : ((fun i => N + 1 - (i + 1)) ∘ Nat.succ) = fun i => N - (i + 1) := by
      funext i; dsimp only [Function.comp_apply]; omega
    rw [hfn, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem length_pairsLtList (N : ℕ) : (pairsLtList N).length = N.choose 2 := by
  unfold pairsLtList
  rw [List.length_flatMap]
  have h1 : (List.map (fun i : Fin N =>
      (((List.finRange N).drop (i.val + 1)).map fun j => (i, j)).length) (List.finRange N)) =
      ((List.finRange N).map Fin.val).map (fun i => N - (i + 1)) := by
    rw [List.map_map]
    congr 1
    funext i
    simp [List.length_drop]
  rw [h1, List.map_coe_finRange_eq_range, sum_range_sub_succ]

open Classical in
/-- Canonical `N.choose 2`-bit encoding of a labelled simple graph on `Fin N`. -/
noncomputable def encodeGraph {N : ℕ} (G : SimpleGraph (Fin N)) : List Bool :=
  (pairsLtList N).map fun p => decide (G.Adj p.1 p.2)

theorem length_encodeGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    (encodeGraph G).length = N.choose 2 := by
  simp [encodeGraph, length_pairsLtList]

theorem encodeGraph_injective (N : ℕ) :
    Function.Injective (encodeGraph (N := N)) := by
  classical
  intro G₁ G₂ h
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmem : (a, b) ∈ pairsLtList N := mem_pairsLtList.2 hab
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have h1 := congrArg (fun l : List Bool => l[k]?) h
    simp only [encodeGraph, List.getElem?_map, List.getElem?_eq_getElem hk, hget,
      Option.map_some, Option.some.injEq, decide_eq_decide] at h1
    exact h1
  · simp [SimpleGraph.irrefl]
  · have hmem : (b, a) ∈ pairsLtList N := mem_pairsLtList.2 hba
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have h1 := congrArg (fun l : List Bool => l[k]?) h
    simp only [encodeGraph, List.getElem?_map, List.getElem?_eq_getElem hk, hget,
      Option.map_some, Option.some.injEq, decide_eq_decide] at h1
    exact ⟨fun ha => (h1.1 ha.symm).symm, fun ha => (h1.2 ha.symm).symm⟩

open Classical in
/-- **Sophisticated (complexity-budgeted) variety**: Barbour–Smolin variety gated by prefix
Kolmogorov complexity budget `B` (`if KP(encodeGraph G) ≤ B then variety G else 0`).

Note: this functional is *complexity-budgeted variety* (`variety` restricted to descriptions of
length `≤ B`), distinct from Koppel–Mota two-part sophistication (`soph` / `timeSoph` in
`SOA.Bounded.TimeBoundedMDL`), which measures the length of the minimal *total* model half of a
two-part code. -/
noncomputable def sophisticatedVariety (V : PrefixMachine (List Bool)) (B : ℕ) {N : ℕ}
    (G : SimpleGraph (Fin N)) : ℝ :=
  if V.KP (encodeGraph G) ≤ B then variety G else 0

open Classical in
/-- Fraction of labelled graphs on `Fin N` that are `d`-incompressible (`KP(G) + d ≥ N.choose 2`). -/
noncomputable def incompressibleGraphFraction (V : PrefixMachine (List Bool)) (d N : ℕ) : ℝ :=
  (((univ.filter fun G : SimpleGraph (Fin N) =>
      (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d).card : ℝ) /
    (Fintype.card (SimpleGraph (Fin N)) : ℝ))

open Classical in
/-- Fewer than `2 ^ (N.choose 2 - d)` graphs on `Fin N` have `KP(encodeGraph G) + d < N.choose 2`. -/
theorem card_compressible_graphs_lt (V : PrefixMachine (List Bool)) (d N : ℕ) :
    ((univ.filter fun G : SimpleGraph (Fin N) =>
        V.KP (encodeGraph G) + d < N.choose 2).card) < 2 ^ (N.choose 2 - d) := by
  let img := (univ.filter fun G : SimpleGraph (Fin N) =>
    V.KP (encodeGraph G) + d < N.choose 2).image encodeGraph
  have hcard_eq : img.card = (univ.filter fun G : SimpleGraph (Fin N) =>
      V.KP (encodeGraph G) + d < N.choose 2).card :=
    Finset.card_image_of_injective _ (encodeGraph_injective N)
  have hsub : img ⊆ (words Bool (N.choose 2)).filter (fun x => V.KP x + d < N.choose 2) := by
    intro w hw
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_filter.2 ⟨mem_words.2 (length_encodeGraph G), (Finset.mem_filter.1 hG).2⟩
  rw [← hcard_eq]
  exact (Finset.card_le_card hsub).trans_lt (V.card_filter_KP_add_lt (N.choose 2) d)

/-- **Incompressibility of random graphs**: at least `1 - 2^{-d}` of all labelled graphs on `Fin N`
satisfy `KP(encodeGraph G) ≥ N.choose 2 - d`, on *every* prefix machine `V`. -/
theorem incompressible_graph_fraction_ge (V : PrefixMachine (List Bool)) (d N : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ d ≤ incompressibleGraphFraction V d N := by
  classical
  unfold incompressibleGraphFraction
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (SimpleGraph (Fin N))))
    (p := fun G : SimpleGraph (Fin N) => (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d)
  rw [card_univ] at hsplit
  have hcomp : ((univ.filter fun G : SimpleGraph (Fin N) =>
      ¬ (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d).card : ℝ) ≤
      (2 : ℝ) ^ N.choose 2 * (2 : ℝ)⁻¹ ^ d := by
    have hfilt_eq : (univ.filter fun G : SimpleGraph (Fin N) =>
        ¬ (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d) =
        univ.filter (fun G : SimpleGraph (Fin N) => V.KP (encodeGraph G) + d < N.choose 2) := by
      ext G; simp only [Finset.mem_filter, not_le]
    rw [hfilt_eq]
    have hlt_nat := card_compressible_graphs_lt V d N
    rcases le_or_gt d (N.choose 2) with hd | hd
    · have hlt : ((univ.filter fun G : SimpleGraph (Fin N) =>
          V.KP (encodeGraph G) + d < N.choose 2).card : ℝ) ≤ (2 : ℝ) ^ (N.choose 2 - d) := by
        exact_mod_cast hlt_nat.le
      refine hlt.trans_eq ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
      rw [hm, Nat.add_sub_cancel_left, pow_add, mul_comm ((2 : ℝ) ^ d), mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    · rw [Nat.sub_eq_zero_of_le hd.le, pow_zero, Nat.lt_one_iff] at hlt_nat
      rw [hlt_nat, Nat.cast_zero]
      positivity
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  rw [le_div_iff₀ hpos, card_simpleGraph_fin, Nat.cast_pow, Nat.cast_ofNat, sub_mul, one_mul]
  have hcast : ((univ.filter fun G : SimpleGraph (Fin N) =>
        (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d).card : ℝ) +
      ((univ.filter fun G : SimpleGraph (Fin N) =>
        ¬ (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d).card : ℝ) =
      (2 : ℝ) ^ N.choose 2 := by
    rw [card_simpleGraph_fin] at hsplit
    exact_mod_cast hsplit
  linarith

open Classical in
/-- **Naive maximal variety is dominated by algorithmically incompressible white noise.**
For every prefix machine `V` and slack `d ≥ 1`, eventually more than `1 - 2 * 2^{-d}` of all
labelled graphs on `Fin N` *simultaneously* achieve maximal Barbour–Smolin variety
(`variety G = N.choose 2`) and require `KP(encodeGraph G) ≥ N.choose 2 - d` bits to describe. -/
theorem eventually_maxVariety_incompressible_fraction_gt (V : PrefixMachine (List Bool))
    {d : ℕ} (_hd : 1 ≤ d) :
    ∀ᶠ N in atTop,
      1 - 2 * (2 : ℝ)⁻¹ ^ d <
        (((univ.filter fun G : SimpleGraph (Fin N) =>
            variety G = N.choose 2 ∧ (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d).card : ℝ) /
          (Fintype.card (SimpleGraph (Fin N)) : ℝ)) := by
  have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
  have hlim : ∀ᶠ N in atTop, 1 - (2 : ℝ)⁻¹ ^ d < maxVarietyFraction N :=
    (tendsto_order.1 tendsto_maxVarietyFraction_one).1 (1 - (2 : ℝ)⁻¹ ^ d) (by linarith)
  filter_upwards [hlim] with N hN
  set A := univ.filter fun G : SimpleGraph (Fin N) => variety G = N.choose 2
  set B := univ.filter fun G : SimpleGraph (Fin N) =>
    (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d
  have hinter : A ∩ B = univ.filter fun G : SimpleGraph (Fin N) =>
      variety G = N.choose 2 ∧ (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d := by
    ext G; simp [A, B]
  have hcard_u : (A ∪ B).card ≤ Fintype.card (SimpleGraph (Fin N)) := by
    rw [← card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  have hmod := Finset.card_union_add_card_inter A B
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  have hinc := incompressible_graph_fraction_ge V d N
  rw [← hinter, lt_div_iff₀ hpos]
  have hA : (1 - (2 : ℝ)⁻¹ ^ d) * Fintype.card (SimpleGraph (Fin N)) < A.card :=
    (lt_div_iff₀ hpos).1 hN
  have hB : (1 - (2 : ℝ)⁻¹ ^ d) * Fintype.card (SimpleGraph (Fin N)) ≤ B.card :=
    (le_div_iff₀ hpos).1 hinc
  have hsum : (A.card : ℝ) + B.card ≤ Fintype.card (SimpleGraph (Fin N)) + (A ∩ B).card := by
    have : A.card + B.card ≤ Fintype.card (SimpleGraph (Fin N)) + (A ∩ B).card := by omega
    exact_mod_cast this
  nlinarith

open Classical in
/-- **Under sub-quadratic complexity budgets `B(N)` (`N.choose 2 - B(N) → ∞`), random graphs have
zero sophisticated variety asymptotically almost surely**, contrasting `maxVarietyFraction → 1`. -/
theorem tendsto_sophisticatedVariety_pos_fraction_zero (V : PrefixMachine (List Bool))
    (B : ℕ → ℕ) (hB : Tendsto (fun N => N.choose 2 - B N) atTop atTop) :
    Tendsto (fun N =>
      (((univ.filter fun G : SimpleGraph (Fin N) =>
          0 < sophisticatedVariety V (B N) G).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin N)) : ℝ))) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hhalf.comp hB) ?_ ?_
  · filter_upwards with N; positivity
  · filter_upwards [hB.eventually_ge_atTop 1] with N hgap
    have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
      rw [card_simpleGraph_fin]; positivity
    have hsub : (univ.filter fun G : SimpleGraph (Fin N) => 0 < sophisticatedVariety V (B N) G) ⊆
        univ.filter fun G : SimpleGraph (Fin N) => V.KP (encodeGraph G) ≤ B N := by
      intro G hG
      have h0 := (Finset.mem_filter.1 hG).2
      unfold sophisticatedVariety at h0
      split_ifs at h0 with hle
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
      · exact absurd h0 (lt_irrefl 0)
    have hcard : (univ.filter fun G : SimpleGraph (Fin N) => V.KP (encodeGraph G) ≤ B N).card ≤
        2 ^ B N := by
      rw [← Finset.card_image_of_injective _ (encodeGraph_injective N)]
      refine V.card_le_two_pow_of_KP_le fun w hw => ?_
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hw
      exact (Finset.mem_filter.1 hG).2
    have hle_B : B N ≤ N.choose 2 := by omega
    rw [div_le_iff₀ hpos, card_simpleGraph_fin, Nat.cast_pow, Nat.cast_ofNat]
    calc ((univ.filter fun G : SimpleGraph (Fin N) =>
            0 < sophisticatedVariety V (B N) G).card : ℝ)
        ≤ ((2 ^ B N : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans hcard
      _ = (2 : ℝ) ^ B N := by norm_cast
      _ = (1 / 2 : ℝ) ^ (N.choose 2 - B N) * (2 : ℝ) ^ N.choose 2 := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle_B
            rw [hm, Nat.add_sub_cancel_left, pow_add ((2 : ℝ)), mul_comm ((2 : ℝ) ^ B N),
              ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

/-- The path graph `0 — 1 — … — (N-1)` on `Fin N`: a structured bounded-complexity family. -/
def pathGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Pure-`ℕ` encoding of `pathGraph N`, avoiding dependent `Fin N` in `Primrec` combinators. -/
def pathGraphBits (N : ℕ) : List Bool :=
  (List.range N).flatMap fun i =>
    ((List.range N).drop (i + 1)).map fun j => decide (i + 1 = j)

theorem encodeGraph_pathGraph_eq (N : ℕ) : encodeGraph (pathGraph N) = pathGraphBits N := by
  classical
  have hfin : (List.finRange N).map Fin.val = List.range N := List.map_coe_finRange_eq_range
  unfold encodeGraph pairsLtList pathGraphBits
  rw [← hfin, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [← List.map_drop, List.map_map, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  rw [List.getElem_drop, List.getElem_finRange]
  simp only [Function.comp_apply, pathGraph, Fin.val_cast]
  apply decide_eq_decide.2
  omega

theorem primrec_pathGraphBits : Primrec pathGraphBits := by
  unfold pathGraphBits
  refine Primrec.list_flatMap Primrec.list_range ?_
  have hdrop : Primrec fun ni : ℕ × ℕ => (List.range ni.1).drop (ni.2 + 1) :=
    Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) (Primrec.list_range.comp Primrec.fst)
  have hmap : Primrec fun ni : ℕ × ℕ =>
      ((List.range ni.1).drop (ni.2 + 1)).map fun j => decide (ni.2 + 1 = j) :=
    Primrec.list_map hdrop
      (Primrec.eq.decide.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  exact hmap.to₂

/-- **Structured graphs have `O(log N)` prefix Kolmogorov complexity**: on any optimal prefix
machine `V`, `KP(encodeGraph (pathGraph N)) ≤ log₂ N + 2 log₂ log₂ N + c`, exponentially smaller
than the `N.choose 2 - O(1) = Θ(N²)` complexity of typical maximal-variety graphs. -/
theorem KP_encodeGraph_pathGraph_le {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ N : ℕ, V.KP (encodeGraph (pathGraph N)) ≤ N.size + 2 * N.size.size + c := by
  obtain ⟨VN, hVN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨c₁, h₁⟩ := hV.KP_map_le VN primrec_pathGraphBits.to_comp
  obtain ⟨c₂, h₂⟩ := hVN.KP_nat_le_size_add_two_mul
  refine ⟨c₂ + c₁, fun N => ?_⟩
  rw [encodeGraph_pathGraph_eq]
  calc V.KP (pathGraphBits N) ≤ VN.KP N + c₁ := h₁ N
    _ ≤ (N.size + 2 * N.size.size + c₂) + c₁ := by gcongr; exact h₂ N
    _ = N.size + 2 * N.size.size + (c₂ + c₁ : ℕ) := by push_cast; ring

/-- Any graph with at least one 1-step distinguishable pair `i < j` has strictly positive variety. -/
theorem variety_pos_of_distinguishable {M : ℕ} {G : SimpleGraph (Fin M)} {i j : Fin M}
    (hij : i < j) (h : Distinguishable G 1 i j) : 0 < variety G := by
  unfold variety
  refine Finset.sum_pos' (fun p _ => distinguishability_nonneg G p.1 p.2) ⟨(i, j), ?_, ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
  · rw [(distinguishability_eq_one_iff G i j).2 h]
    exact zero_lt_one

/-- On `M ≥ 3` vertices, endpoint `0` (closed 1-neighbourhood of size `2`) and interior vertex `1`
(closed 1-neighbourhood of size `3`) of `pathGraph M` are 1-step distinguishable. -/
theorem distinguishable_pathGraph_zero_one {M : ℕ} (hM : 3 ≤ M) :
    Distinguishable (pathGraph M) 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let i0 : Fin M := ⟨0, by omega⟩
  let i1 : Fin M := ⟨1, by omega⟩
  let i2 : Fin M := ⟨2, by omega⟩
  refine ⟨fun e => ?_⟩
  have h0_mem : ∀ x ∈ nbhd (pathGraph M) i0 1, x = i0 ∨ x = i1 := by
    intro x hx
    rw [nbhd_one] at hx
    simp only [Set.mem_ofPred_eq, pathGraph, i0, i1, Fin.ext_iff] at hx ⊢
    omega
  have hm0 : i0 ∈ nbhd (pathGraph M) i1 1 := by
    rw [nbhd_one]; exact Or.inr (Or.inr rfl)
  have hm1 : i1 ∈ nbhd (pathGraph M) i1 1 := by
    rw [nbhd_one]; exact Or.inl rfl
  have hm2 : i2 ∈ nbhd (pathGraph M) i1 1 := by
    rw [nbhd_one]; exact Or.inr (Or.inl rfl)
  obtain ⟨y0, hy0⟩ := e.surjective ⟨i0, hm0⟩
  obtain ⟨y1, hy1⟩ := e.surjective ⟨i1, hm1⟩
  obtain ⟨y2, hy2⟩ := e.surjective ⟨i2, hm2⟩
  have hy01 : y0.1 ≠ y1.1 := fun h => by
    have heq : (⟨i0, hm0⟩ : nbhd (pathGraph M) i1 1) = ⟨i1, hm1⟩ := by
      rw [← hy0, ← hy1, Subtype.ext h]
    exact Nat.zero_ne_one (congrArg (fun z => z.1.val) heq)
  have hy02 : y0.1 ≠ y2.1 := fun h => by
    have heq : (⟨i0, hm0⟩ : nbhd (pathGraph M) i1 1) = ⟨i2, hm2⟩ := by
      rw [← hy0, ← hy2, Subtype.ext h]
    have hval : (0 : ℕ) = 2 := congrArg (fun z => z.1.val) heq
    omega
  have hy12 : y1.1 ≠ y2.1 := fun h => by
    have heq : (⟨i1, hm1⟩ : nbhd (pathGraph M) i1 1) = ⟨i2, hm2⟩ := by
      rw [← hy1, ← hy2, Subtype.ext h]
    have hval : (1 : ℕ) = 2 := congrArg (fun z => z.1.val) heq
    omega
  rcases h0_mem y0.1 y0.2 with h0 | h0 <;>
    rcases h0_mem y1.1 y1.2 with h1 | h1 <;>
    rcases h0_mem y2.1 y2.2 with h2 | h2
  · exact hy01 (h0.trans h1.symm)
  · exact hy01 (h0.trans h1.symm)
  · exact hy02 (h0.trans h2.symm)
  · exact hy12 (h1.trans h2.symm)
  · exact hy12 (h1.trans h2.symm)
  · exact hy02 (h0.trans h2.symm)
  · exact hy01 (h0.trans h1.symm)
  · exact hy01 (h0.trans h1.symm)

/-- On `N + 3` vertices (`N ≥ 0`), `pathGraph (N + 3)` has strictly positive variety (endpoint `0`
has closed 1-neighbourhood of size `2`, while interior vertex `1` has size `3`). -/
theorem variety_pathGraph_pos (N : ℕ) : 0 < variety (pathGraph (N + 3)) :=
  variety_pos_of_distinguishable (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) Nat.zero_lt_one
    (distinguishable_pathGraph_zero_one (by omega))

/-! #### Parameter-Free Koppel Sophistication of Graphs

Unlike `sophisticatedVariety`, which gates variety by an explicit user-chosen description budget `B`,
two-part Koppel sophistication (`SOA.Bounded.soph` and its typed `N`-graph ensemble refinement
`typedGraphSoph`) is **intrinsic and parameter-free**: it measures the minimal model complexity in a
`c`-optimal two-part description `(model, data)` at a fixed universal significance constant `c`
independent of `N`.

1. **Untyped string sophistication (`SOA.Bounded.soph`)**: `Nat.Partrec.Code.id` (`codeLen = 9`) is a
   total model over `List Bool`; whenever `KP(encodeGraph G) ≥ N.choose 2 - d` and `c ≥ d + 9`,
   `(Code.id, encodeGraph G)` is `c`-optimal, so `soph V c (encodeGraph G) ≤ 9` (`O(1) ≤ O(log N)`).
2. **Typed `N`-vertex graph ensemble sophistication (`typedGraphSoph`)**: requiring candidate models
   `p` to halt and output a valid `N`-vertex graph `encodeGraph G'` on *every* data string `d`
   (`IsTotalGraphModel N p`) rules out `Code.id` (`not_isTotalGraphModel_id`) and forces unbounded
   model complexity across `N ≥ 1` (`unbounded_KP_of_isTotalGraphModel`). Yet by Chaitin's counting
   theorem (`card_mul_two_pow_le`) combined with the computable uniform `N`-graph clamping model
   `unifGraphCode N` (`O(log N)` code bits + `N.choose 2` data bits), at a fixed `N`-independent
   significance `c ≥ d + c_base`, at least `1 - 2^{-d}` of all `N`-vertex graphs — and eventually
   more than `1 - 2 * 2^{-d}` of Barbour–Smolin **variety-maximizing** graphs — have
   `typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model = O(log N)`.
-/

/-- Generic fraction lower bound on `SimpleGraph (Fin N)` when the complement has `< 2^{N.choose 2 - d}`
graphs. -/
private theorem graph_fraction_ge_of_compl_card_lt {N d : ℕ}
    {P : SimpleGraph (Fin N) → Prop} [DecidablePred P]
    (hbad : (univ.filter fun G : SimpleGraph (Fin N) => ¬ P G).card < 2 ^ (N.choose 2 - d)) :
    1 - (2 : ℝ)⁻¹ ^ d ≤
      (((univ.filter P).card : ℝ) / (Fintype.card (SimpleGraph (Fin N)) : ℝ)) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (SimpleGraph (Fin N))))
    (p := P)
  rw [card_univ] at hsplit
  have hcomp : ((univ.filter fun G : SimpleGraph (Fin N) => ¬ P G).card : ℝ) ≤
      (2 : ℝ) ^ N.choose 2 * (2 : ℝ)⁻¹ ^ d := by
    rcases le_or_gt d (N.choose 2) with hd | hd
    · have hlt : ((univ.filter fun G : SimpleGraph (Fin N) => ¬ P G).card : ℝ) ≤
          (2 : ℝ) ^ (N.choose 2 - d) := by
        exact_mod_cast hbad.le
      refine hlt.trans_eq ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
      rw [hm, Nat.add_sub_cancel_left, pow_add, mul_comm ((2 : ℝ) ^ d), mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    · rw [Nat.sub_eq_zero_of_le hd.le, pow_zero, Nat.lt_one_iff] at hbad
      rw [hbad, Nat.cast_zero]
      positivity
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  rw [le_div_iff₀ hpos, card_simpleGraph_fin, Nat.cast_pow, Nat.cast_ofNat, sub_mul, one_mul]
  have hcast : ((univ.filter P).card : ℝ) +
      ((univ.filter fun G : SimpleGraph (Fin N) => ¬ P G).card : ℝ) =
      (2 : ℝ) ^ N.choose 2 := by
    rw [card_simpleGraph_fin] at hsplit
    exact_mod_cast hsplit
  linarith

open Classical in
/-- Generic asymptotic intersection bound combining `tendsto_maxVarietyFraction_one` with any graph
property holding on at least `1 - 2^{-d}` of `SimpleGraph (Fin N)`. -/
private theorem eventually_maxVariety_and_fraction_gt {d : ℕ} (_hd : 1 ≤ d)
    (P : ∀ N : ℕ, SimpleGraph (Fin N) → Prop) [∀ N, DecidablePred (P N)]
    (hP : ∀ N : ℕ, 1 - (2 : ℝ)⁻¹ ^ d ≤
      (((univ.filter (P N)).card : ℝ) / (Fintype.card (SimpleGraph (Fin N)) : ℝ))) :
    ∀ᶠ N in atTop,
      1 - 2 * (2 : ℝ)⁻¹ ^ d <
        (((univ.filter fun G : SimpleGraph (Fin N) =>
            variety G = N.choose 2 ∧ P N G).card : ℝ) /
          (Fintype.card (SimpleGraph (Fin N)) : ℝ)) := by
  have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
  have hlim : ∀ᶠ N in atTop, 1 - (2 : ℝ)⁻¹ ^ d < maxVarietyFraction N :=
    (tendsto_order.1 tendsto_maxVarietyFraction_one).1 (1 - (2 : ℝ)⁻¹ ^ d) (by linarith)
  filter_upwards [hlim] with N hN
  set A := univ.filter fun G : SimpleGraph (Fin N) => variety G = N.choose 2
  set B := univ.filter (P N)
  have hinter : A ∩ B = univ.filter fun G : SimpleGraph (Fin N) =>
      variety G = N.choose 2 ∧ P N G := by
    ext G; simp [A, B]
  have hcard_u : (A ∪ B).card ≤ Fintype.card (SimpleGraph (Fin N)) := by
    rw [← card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  have hmod := Finset.card_union_add_card_inter A B
  have hpos : (0 : ℝ) < Fintype.card (SimpleGraph (Fin N)) := by
    rw [card_simpleGraph_fin]; positivity
  rw [← hinter, lt_div_iff₀ hpos]
  have hA : (1 - (2 : ℝ)⁻¹ ^ d) * Fintype.card (SimpleGraph (Fin N)) < A.card :=
    (lt_div_iff₀ hpos).1 hN
  have hB : (1 - (2 : ℝ)⁻¹ ^ d) * Fintype.card (SimpleGraph (Fin N)) ≤ B.card :=
    (le_div_iff₀ hpos).1 (hP N)
  have hsum : (A.card : ℝ) + B.card ≤ Fintype.card (SimpleGraph (Fin N)) + (A ∩ B).card := by
    have : A.card + B.card ≤ Fintype.card (SimpleGraph (Fin N)) + (A ∩ B).card := by omega
    exact_mod_cast this
  nlinarith

/-- `Nat.Partrec.Code.id` (`codeLen = 9`) is a total two-part Koppel model over `List Bool`. -/
theorem isTotalModelCode_listBool_id :
    SOA.Bounded.IsTotalModelCode (List Bool) Nat.Partrec.Code.id := fun d =>
  ⟨d, by simp⟩

/-- **Incompressible graphs have `O(1)` untyped Koppel sophistication**: whenever
`KP(encodeGraph G) + d ≥ N.choose 2` and `d + 9 ≤ c`, the raw pass-through model `Code.id`
(`codeLen = 9`) plus `N.choose 2` verbatim edge bits is `c`-optimal, so
`soph V c (encodeGraph G) ≤ 9` (hence also `≤ N.size + 9`). -/
theorem soph_encodeGraph_le_nine_of_incompressible (V : PrefixMachine (List Bool))
    {N d c : ℕ} {G : SimpleGraph (Fin N)}
    (hinc : (N.choose 2 : ℕ∞) ≤ V.KP (encodeGraph G) + d) (hc : d + 9 ≤ c) :
    SOA.Bounded.soph V c (encodeGraph G) ≤ 9 := by
  have hid_len : SOA.Bounded.codeLen Nat.Partrec.Code.id = 9 := rfl
  have hs : SOA.Bounded.soph V c (encodeGraph G) ≤
      (SOA.Bounded.codeLen Nat.Partrec.Code.id : ℕ∞) := by
    unfold SOA.Bounded.soph
    refine sInf_le ⟨Nat.Partrec.Code.id, ⟨isTotalModelCode_listBool_id, encodeGraph G, by simp, ?_⟩,
      rfl⟩
    rw [hid_len, length_encodeGraph]
    calc ((9 + N.choose 2 : ℕ) : ℕ∞)
        = (N.choose 2 : ℕ∞) + 9 := by push_cast; rw [add_comm]
      _ ≤ (V.KP (encodeGraph G) + d) + 9 := add_le_add_right hinc 9
      _ = V.KP (encodeGraph G) + ((d + 9 : ℕ) : ℕ∞) := by push_cast; rw [add_assoc]
      _ ≤ V.KP (encodeGraph G) + c := add_le_add_left (Nat.cast_le.2 hc) _
  simpa [hid_len] using hs

open Classical in
/-- **Parameter-free low Koppel sophistication of random graphs (`low_soph_graph_fraction_ge`)**:
for every prefix machine `V`, slack `d`, significance `c ≥ d + 9`, and vertex count `N`, at least
`1 - 2^{-d}` of all labelled graphs on `Fin N` satisfy `soph V c (encodeGraph G) ≤ 9`. -/
theorem low_soph_graph_fraction_ge (V : PrefixMachine (List Bool)) {d c : ℕ} (hc : d + 9 ≤ c)
    (N : ℕ) :
    1 - (2 : ℝ)⁻¹ ^ d ≤
      (((univ.filter fun G : SimpleGraph (Fin N) =>
          SOA.Bounded.soph V c (encodeGraph G) ≤ 9).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin N)) : ℝ)) := by
  refine graph_fraction_ge_of_compl_card_lt ?_
  have hsub : (univ.filter fun G : SimpleGraph (Fin N) =>
      ¬ SOA.Bounded.soph V c (encodeGraph G) ≤ 9) ⊆
      univ.filter (fun G : SimpleGraph (Fin N) => V.KP (encodeGraph G) + d < N.choose 2) := by
    intro G hG
    have hnot := (Finset.mem_filter.1 hG).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 fun hinc => ?_⟩
    exact hnot (soph_encodeGraph_le_nine_of_incompressible V hinc hc)
  exact (Finset.card_le_card hsub).trans_lt (card_compressible_graphs_lt V d N)

open Classical in
/-- **Naive maximal variety selects lawless `O(1)`-sophistication noise (`eventually_maxVariety_low_soph_fraction_gt`)**:
without any user-chosen budget `B`, at fixed significance `c ≥ d + 9` (`d ≥ 1`), eventually more
than `1 - 2 * 2^{-d}` of all `N`-vertex graphs simultaneously achieve maximal Barbour–Smolin
variety `variety G = N.choose 2` and have `soph V c (encodeGraph G) ≤ 9`. -/
theorem eventually_maxVariety_low_soph_fraction_gt (V : PrefixMachine (List Bool))
    {d c : ℕ} (hd : 1 ≤ d) (hc : d + 9 ≤ c) :
    ∀ᶠ N in atTop,
      1 - 2 * (2 : ℝ)⁻¹ ^ d <
        (((univ.filter fun G : SimpleGraph (Fin N) =>
            variety G = N.choose 2 ∧ SOA.Bounded.soph V c (encodeGraph G) ≤ 9).card : ℝ) /
          (Fintype.card (SimpleGraph (Fin N)) : ℝ)) :=
  eventually_maxVariety_and_fraction_gt hd
    (fun _ G => SOA.Bounded.soph V c (encodeGraph G) ≤ 9)
    (fun N => low_soph_graph_fraction_ge V hc N)

/-- `encodeGraph` bijects `SimpleGraph (Fin N)` onto all binary strings of length `N.choose 2`. -/
theorem surjective_encodeGraph (N : ℕ) :
    ∀ w : List Bool, w.length = N.choose 2 → ∃ G : SimpleGraph (Fin N), encodeGraph G = w := by
  classical
  have hsub : (univ : Finset (SimpleGraph (Fin N))).image encodeGraph ⊆
      words Bool (N.choose 2) := by
    intro w hw
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 hw
    exact mem_words.2 (length_encodeGraph G)
  have hcard : (words Bool (N.choose 2)).card ≤
      ((univ : Finset (SimpleGraph (Fin N))).image encodeGraph).card := by
    rw [card_words, Fintype.card_bool,
      Finset.card_image_of_injective _ (encodeGraph_injective N),
      Finset.card_univ, card_simpleGraph_fin]
  have heq : (univ : Finset (SimpleGraph (Fin N))).image encodeGraph =
      words Bool (N.choose 2) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  intro w hw
  have hmem : w ∈ (univ : Finset (SimpleGraph (Fin N))).image encodeGraph := by
    rw [heq]
    exact mem_words.2 hw
  obtain ⟨G, -, hG⟩ := Finset.mem_image.1 hmem
  exact ⟨G, hG⟩

/-- A `Nat.Partrec.Code` `p` is a **total `N`-vertex graph ensemble model** if on *every* binary
data string `d : List Bool`, `p` halts and outputs `encode (encodeGraph G')` for some genuine
`N`-vertex graph `G' : SimpleGraph (Fin N)`. -/
def IsTotalGraphModel (N : ℕ) (p : Nat.Partrec.Code) : Prop :=
  ∀ d : List Bool, ∃ G : SimpleGraph (Fin N),
    Encodable.encode (encodeGraph G) ∈ Nat.Partrec.Code.eval p (Encodable.encode d)

/-- **Parameter-free typed `N`-graph Koppel sophistication**: minimal prefix-code description length
`M.KP p` of a total `N`-vertex graph ensemble model `p` (`IsTotalGraphModel N p`) participating in a
`c`-optimal two-part description `(p, d)` of `G`. -/
noncomputable def typedGraphSoph (M : PrefixMachine Nat.Partrec.Code)
    (V : PrefixMachine (List Bool)) (c : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ∞ :=
  sInf ((fun p : Nat.Partrec.Code => M.KP p) ''
    { p : Nat.Partrec.Code | IsTotalGraphModel N p ∧
      ∃ d : List Bool,
        Encodable.encode (encodeGraph G) ∈ Nat.Partrec.Code.eval p (Encodable.encode d) ∧
        M.KP p + d.length ≤ V.KP (encodeGraph G) + c })

/-- **Sharpness 1**: `Nat.Partrec.Code.id` is *never* a total `N`-vertex graph model, because raw
pass-through fails on inputs of length `N.choose 2 + 1`. -/
theorem not_isTotalGraphModel_id (N : ℕ) : ¬ IsTotalGraphModel N Nat.Partrec.Code.id := by
  intro h
  obtain ⟨G, hG⟩ := h (List.replicate (N.choose 2 + 1) false)
  rw [Nat.Partrec.Code.eval_id, Part.mem_some_iff] at hG
  have heq := Encodable.encode_injective hG
  have hlen := congrArg List.length heq
  rw [length_encodeGraph, List.length_replicate] at hlen
  omega

private theorem choose_two_strictMono_ge_one {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (hlt : n₁ < n₂) :
    n₁.choose 2 < n₂.choose 2 := by
  have hstep : ∀ k ≥ 1, k.choose 2 < (k + 1).choose 2 := by
    intro k hk
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    change k.choose 2 < k + k.choose 2
    omega
  induction hlt with
  | refl => exact hstep n₁ h₁
  | step hle ih =>
    exact lt_trans ih (hstep _ (by have := Nat.le_of_lt hle; omega))

/-- Disjointness of typed graph models across vertex counts `N ≥ 1`: a single `Code` cannot be a
total `N₁`-graph model and a total `N₂`-graph model for distinct `N₁, N₂ ≥ 1`. -/
theorem isTotalGraphModel_eq_of_ge_one {N₁ N₂ : ℕ} {p : Nat.Partrec.Code}
    (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂)
    (hm₁ : IsTotalGraphModel N₁ p) (hm₂ : IsTotalGraphModel N₂ p) : N₁ = N₂ := by
  obtain ⟨G₁, hG₁⟩ := hm₁ []
  obtain ⟨G₂, hG₂⟩ := hm₂ []
  have henc := Part.mem_unique hG₁ hG₂
  have heq := Encodable.encode_injective henc
  have hlen : N₁.choose 2 = N₂.choose 2 := by
    rw [← length_encodeGraph G₁, ← length_encodeGraph G₂, heq]
  rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
  · exact absurd hlen (choose_two_strictMono_ge_one h₁ hlt).ne
  · rfl
  · exact absurd hlen.symm (choose_two_strictMono_ge_one h₂ hgt).ne

/-- **Sharpness 2 (`unbounded_KP_of_isTotalGraphModel`)**: any family of total `N`-vertex graph
models `p : ℕ → Code` (`∀ N ≥ 1, IsTotalGraphModel N (p N)`) has unbounded prefix complexity as
`N → ∞`, showing that `O(log N)` typed graph sophistication cannot collapse to `O(1)`. -/
theorem unbounded_KP_of_isTotalGraphModel (M : PrefixMachine Nat.Partrec.Code)
    {p : ℕ → Nat.Partrec.Code} (hp : ∀ N ≥ 1, IsTotalGraphModel N (p N)) (B : ℕ) :
    ∃ N ≥ 1, (B : ℕ∞) < M.KP (p N) := by
  classical
  by_contra hcon
  push Not at hcon
  let dom : Finset ℕ := Finset.Icc 1 (2 ^ B + 1)
  let S : Finset Nat.Partrec.Code := dom.image p
  have hinj : Set.InjOn p (dom : Set ℕ) := by
    intro a ha b hb hab
    have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
    exact isTotalGraphModel_eq_of_ge_one ha1 hb1 (hp a ha1) (hab ▸ hp b hb1)
  have hS_card : S.card = 2 ^ B + 1 := by
    have hpow1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hS_le : S.card ≤ 2 ^ B := by
    refine M.card_le_two_pow_of_KP_le fun q hq => ?_
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 hq
    exact hcon N (Finset.mem_Icc.1 hN).1
  omega

/-- Clamp an arbitrary bitstring `d` to exact length `m` by zero-padding and truncating. -/
def clampWord (m : ℕ) (d : List Bool) : List Bool :=
  (d ++ (List.range m).map (fun _ => false)).take m

theorem length_clampWord (m : ℕ) (d : List Bool) : (clampWord m d).length = m := by
  simp [clampWord]

private theorem take_append_eq_self : ∀ (d r : List Bool), (d ++ r).take d.length = d
  | [], _ => rfl
  | a :: d, r => congrArg (a :: ·) (take_append_eq_self d r)

theorem clampWord_of_length_eq {m : ℕ} {d : List Bool} (hd : d.length = m) :
    clampWord m d = d := by
  subst hd
  exact take_append_eq_self d _

theorem primrec₂_clampWord : Primrec₂ clampWord :=
  Primrec.list_take.comp Primrec.fst
    (Primrec.list_append.comp Primrec.snd
      ((Primrec.list_map Primrec.list_range (Primrec.const false).to₂).comp Primrec.fst))

/-- Encoded `ℕ → ℕ` wrapper around `clampWord`. -/
def clampWordNat (x : ℕ) : ℕ :=
  Encodable.encode (clampWord x.unpair.1 ((Encodable.decode (α := List Bool) x.unpair.2).getD []))

theorem computable_clampWordNat : Computable clampWordNat := by
  have hm : Computable fun x : ℕ => x.unpair.1 := (Primrec.fst.comp Primrec.unpair).to_comp
  have hd : Computable fun x : ℕ => (Encodable.decode (α := List Bool) x.unpair.2).getD [] :=
    Computable.option_getD (Computable.decode.comp (Primrec.snd.comp Primrec.unpair).to_comp)
      (Computable.const [])
  exact Computable.encode.comp (primrec₂_clampWord.to_comp.comp hm hd)

/-- Fixed `Nat.Partrec.Code` implementing `clampWordNat`. -/
noncomputable def cClampWord : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.1
    (Partrec.nat_iff.1 computable_clampWordNat.partrec))

theorem eval_cClampWord (m : ℕ) (d : List Bool) :
    Nat.Partrec.Code.eval cClampWord (Nat.pair m (Encodable.encode d)) =
      Part.some (Encodable.encode (clampWord m d)) := by
  unfold cClampWord
  have h := Classical.choose_spec (Nat.Partrec.Code.exists_code.1
    (Partrec.nat_iff.1 computable_clampWordNat.partrec))
  have h1 := congrFun h (Nat.pair m (Encodable.encode d))
  simpa [clampWordNat, Nat.unpair_pair, Encodable.encodek] using h1

/-- Uniform `m`-bit word model currying `m` into `cClampWord`. -/
noncomputable def unifWordModel (m : ℕ) : Nat.Partrec.Code :=
  Nat.Partrec.Code.curry cClampWord m

theorem primrec_unifWordModel : Primrec unifWordModel :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cClampWord) Primrec.id

theorem eval_unifWordModel (m : ℕ) (d : List Bool) :
    Nat.Partrec.Code.eval (unifWordModel m) (Encodable.encode d) =
      Part.some (Encodable.encode (clampWord m d)) := by
  simp [unifWordModel, eval_cClampWord]

/-- Uniform `N`-vertex graph ensemble model (`O(log N)` prefix complexity + `N.choose 2` data bits). -/
noncomputable def unifGraphCode (N : ℕ) : Nat.Partrec.Code :=
  unifWordModel (N.choose 2)

theorem isTotalGraphModel_unifGraphCode (N : ℕ) : IsTotalGraphModel N (unifGraphCode N) := by
  intro d
  obtain ⟨G, hG⟩ := surjective_encodeGraph N (clampWord (N.choose 2) d) (length_clampWord _ _)
  refine ⟨G, ?_⟩
  rw [unifGraphCode, eval_unifWordModel, hG]
  exact Part.mem_some _

theorem eval_unifGraphCode_encodeGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    Encodable.encode (encodeGraph G) ∈
      Nat.Partrec.Code.eval (unifGraphCode N) (Encodable.encode (encodeGraph G)) := by
  rw [unifGraphCode, eval_unifWordModel, clampWord_of_length_eq (length_encodeGraph G)]
  exact Part.mem_some _

theorem primrec_choose_two : Primrec (fun N : ℕ => N.choose 2) :=
  (Primrec.nat_div.comp
    (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.const 2)).of_eq fun N => (Nat.choose_two_right N).symm

open Classical in
/-- **Parameter-free `O(log N)` typed Koppel sophistication of random & maximal-variety graphs**:
for any optimal model prefix machine `M : PrefixMachine Code` and any string prefix machine `V`,
there exist universal machine constants `c_base, C_model : ℕ` (independent of `N`, `d`, and free of
any user-chosen budget `B`) such that for every slack `d : ℕ` and fixed significance
`c ≥ d + c_base`:
1. at least `1 - 2^{-d}` of all `G : SimpleGraph (Fin N)` satisfy
   `typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model`; and
2. if `1 ≤ d`, eventually as `N → ∞`, strictly more than `1 - 2 * 2^{-d}` of all `N`-vertex graphs
   *simultaneously* achieve maximal Barbour–Smolin variety (`variety G = N.choose 2`) and satisfy
   `typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model`. -/
theorem eventually_maxVariety_low_typedGraphSoph_fraction_gt
    {M : PrefixMachine Nat.Partrec.Code} (hM : M.Optimal) (V : PrefixMachine (List Bool)) :
    ∃ c_base C_model : ℕ,
      (∀ (d c : ℕ), d + c_base ≤ c → ∀ N : ℕ,
        1 - (2 : ℝ)⁻¹ ^ d ≤
          (((univ.filter fun G : SimpleGraph (Fin N) =>
              typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model).card : ℝ) /
            (Fintype.card (SimpleGraph (Fin N)) : ℝ))) ∧
      (∀ (d c : ℕ), 1 ≤ d → d + c_base ≤ c →
        ∀ᶠ N in atTop,
          1 - 2 * (2 : ℝ)⁻¹ ^ d <
            (((univ.filter fun G : SimpleGraph (Fin N) =>
                variety G = N.choose 2 ∧
                  typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model).card : ℝ) /
              (Fintype.card (SimpleGraph (Fin N)) : ℝ))) := by
  obtain ⟨VN, hVN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨c₁, hc₁⟩ := hM.KP_map_le VN primrec_unifWordModel.to_comp
  obtain ⟨c₂, hc₂⟩ := hVN.KP_map_le VN primrec_choose_two.to_comp
  obtain ⟨c₃, hc₃⟩ := hVN.KP_nat_le_size_add_two_mul
  obtain ⟨c₀, hc₀⟩ := hVN.card_mul_two_pow_le V
  let c_base := c₀ + c₁
  let C_model := c₃ + c₂ + c₁
  have hmodel_le : ∀ N : ℕ,
      M.KP (unifGraphCode N) ≤ N.size + 2 * N.size.size + C_model := by
    intro N
    calc M.KP (unifGraphCode N)
        ≤ VN.KP (N.choose 2) + c₁ := hc₁ (N.choose 2)
      _ ≤ (VN.KP N + c₂) + c₁ := by gcongr; exact hc₂ N
      _ ≤ ((N.size + 2 * N.size.size + c₃) + c₂) + c₁ := by gcongr; exact hc₃ N
      _ = N.size + 2 * N.size.size + (C_model : ℕ∞) := by
          dsimp [C_model]; push_cast; ring
  have hfrac : ∀ (d c : ℕ), d + c_base ≤ c → ∀ N : ℕ,
      1 - (2 : ℝ)⁻¹ ^ d ≤
        (((univ.filter fun G : SimpleGraph (Fin N) =>
            typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model).card : ℝ) /
          (Fintype.card (SimpleGraph (Fin N)) : ℝ)) := by
    intro d c hc N
    refine graph_fraction_ge_of_compl_card_lt ?_
    set badG : Finset (SimpleGraph (Fin N)) := univ.filter fun G : SimpleGraph (Fin N) =>
      V.KP (encodeGraph G) + ((d + c₀ + 1 : ℕ) : ℕ∞) ≤ N.choose 2 + VN.KP (N.choose 2)
    have hsub_bad : (univ.filter fun G : SimpleGraph (Fin N) =>
        ¬ typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model) ⊆ badG := by
      intro G hG
      have hnot := (Finset.mem_filter.1 hG).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hgood
      rw [not_le] at hgood
      have hs : typedGraphSoph M V c G ≤ M.KP (unifGraphCode N) := by
        unfold typedGraphSoph
        refine sInf_le ⟨unifGraphCode N, ⟨isTotalGraphModel_unifGraphCode N, encodeGraph G,
          eval_unifGraphCode_encodeGraph G, ?_⟩, rfl⟩
        rw [length_encodeGraph]
        by_cases htop : V.KP (encodeGraph G) = ⊤
        · simp [htop]
        · have hfin_m : VN.KP (N.choose 2) ≠ ⊤ := (hVN.KP_lt_top _).ne
          lift V.KP (encodeGraph G) to ℕ using htop with Kx hKx
          lift VN.KP (N.choose 2) to ℕ using hfin_m with Km hKm
          have hlt_nat : N.choose 2 + Km < Kx + (d + c₀ + 1) := by exact_mod_cast hgood
          have hle_opt : (Km + c₁ + N.choose 2 : ℕ) ≤ Kx + c := by
            dsimp [c_base] at hc; omega
          calc M.KP (unifGraphCode N) + (N.choose 2 : ℕ∞)
              ≤ (Km + c₁ : ℕ∞) + N.choose 2 := add_le_add_right (hc₁ (N.choose 2)) _
            _ = ((Km + c₁ + N.choose 2 : ℕ) : ℕ∞) := by push_cast; ring
            _ ≤ ((Kx + c : ℕ) : ℕ∞) := Nat.cast_le.2 hle_opt
            _ = Kx + c := by push_cast; rfl
      exact hnot (hs.trans (hmodel_le N))
    refine (Finset.card_le_card hsub_bad).trans_lt ?_
    let img := badG.image encodeGraph
    have himg_card : img.card = badG.card :=
      Finset.card_image_of_injective _ (encodeGraph_injective N)
    have hmul := hc₀ (N.choose 2) (d + c₀ + 1) img fun x hx => by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨length_encodeGraph G, (Finset.mem_filter.1 hG).2⟩
    rw [himg_card] at hmul
    rcases le_or_gt d (N.choose 2) with hd_le | hd_gt
    · have h2 : badG.card * 2 ^ (d + c₀ + 1) < 2 ^ (N.choose 2 - d) * 2 ^ (d + c₀ + 1) := by
        refine hmul.trans_lt ?_
        rw [← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact Nat.lt_of_mul_lt_mul_right h2
    · rw [Nat.sub_eq_zero_of_le hd_gt.le, pow_zero]
      have hpow_lt : 2 ^ (N.choose 2 + c₀) < 2 ^ (d + c₀ + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      by_contra hge1
      have h1 : 1 * 2 ^ (d + c₀ + 1) ≤ badG.card * 2 ^ (d + c₀ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  refine ⟨c_base, C_model, hfrac, fun d c hd hc => ?_⟩
  exact eventually_maxVariety_and_fraction_gt hd
    (fun N G => typedGraphSoph M V c G ≤ N.size + 2 * N.size.size + C_model)
    (fun N => hfrac d c hc N)

end SophisticatedVariety

end SOA.Papers.Autodidactic

#print axioms SOA.Papers.Autodidactic.variety_eq_max_iff
#print axioms SOA.Papers.Autodidactic.isAsymmetric_of_variety_eq_max
#print axioms SOA.Papers.Autodidactic.tendsto_maxVarietyFraction_one
#print axioms SOA.Papers.Autodidactic.incompressible_graph_fraction_ge
#print axioms SOA.Papers.Autodidactic.eventually_maxVariety_incompressible_fraction_gt
#print axioms SOA.Papers.Autodidactic.tendsto_sophisticatedVariety_pos_fraction_zero
#print axioms SOA.Papers.Autodidactic.KP_encodeGraph_pathGraph_le
#print axioms SOA.Papers.Autodidactic.variety_pathGraph_pos
#print axioms SOA.Papers.Autodidactic.soph_encodeGraph_le_nine_of_incompressible
#print axioms SOA.Papers.Autodidactic.low_soph_graph_fraction_ge
#print axioms SOA.Papers.Autodidactic.eventually_maxVariety_low_soph_fraction_gt
#print axioms SOA.Papers.Autodidactic.not_isTotalGraphModel_id
#print axioms SOA.Papers.Autodidactic.unbounded_KP_of_isTotalGraphModel
#print axioms SOA.Papers.Autodidactic.eventually_maxVariety_low_typedGraphSoph_fraction_gt
