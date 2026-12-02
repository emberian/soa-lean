import SOA.Bell.Tsirelson
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option autoImplicit false

/-!
# Euclidean Geometry in the Asymptotic Spectrum of Multipartite Quantum Tensors

This module connects multipartite quantum entanglement, Quantum Darwinism (redundant broadcasting of
shared classical/pointer records across observer sites), and Wigner's-friend local coherent copying
with Strassen's asymptotic spectrum of tensors and Euclidean integral geometry, following Part I
(§§1.1, 2.1–2.2, 3.2, 5.1–5.2) of:

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026).

## Main Definitions and Theorems

### Section 1: Multipartite Tensors, Local Restrictions, Spectral Points, and Entanglement Cuts
* `PartyTensor K J`: multipartite tensors over a field `K` indexed by a finite party set `J`, with
  `zero`, `one`, `tensorProd` (`⊗`), `directSum` (`⊕`, placing summands in separate local blocks at
  every party), `sharedRecord S q` ($\Delta_S(q)$, the GHZ / Quantum-Darwinism shared classical
  record across $S \subseteq J$), and `wire a b q` ($E_{ab}(q) = \Delta_{\{a,b\}}(q)$, connected to
  `SOA.Bell.phiPlus` via `wire_twoQubit_expectation_eq_phiPlus`).
* `PartyTensor.Restricts X Y`: local linear transformations (`L : ∀ j, Matrix _ _ K`), proved to be
  a preorder satisfying teleportation/entanglement-swapping wire routing (`restricts_wire_trans`),
  subset marginalization (`restricts_wire_of_mem`), and Wigner's-friend coherent record broadcasting
  (`restricts_sharedRecord_insert`).
* `SpectralPoint K J`: Strassen's asymptotic spectrum points, proved non-vacuous via bipartite
  entanglement-cut matrix rank (`flatteningRank_isSpectralPoint`, backed by rectangular skeleton
  factorization `exists_rank_factorization`, `rank_kronecker`, and `rank_fromBlocks_zero`).
* **§1.1 Four-Site Square Counterexample**:
  * `cut_geomMean_not_additive`: the geometric mean of vertical and horizontal entanglement-cut
    ranks evaluates to $\sqrt{2} + \sqrt{2} = 2\sqrt{2}$ separately on horizontal and vertical Bell
    wires $U, V$, whereas on `directSum U V` it evaluates to $3 \neq 2\sqrt{2}$, failing Strassen
    branch additivity.
  * `cut_metric_violates_cat0`: the two-cut average entanglement distance violates the $\mathrm{CAT}(0)$
    four-point inequality (`2 > 1`).

### Section 2: Calculus of Spectral Prices and Exterior-Algebra CAR Operators
* `price`, `wireDist`, `recordPrice`: logarithmic spectral prices ($\log_2 F(T)$), shown to define
  a pseudometric (`wireDist_nonneg`, `wireDist_self`, `wireDist_comm`, `wireDist_triangle`) obeying
  the diameter and spanning-tree bounds (`wireDist_le_recordPrice`, `recordPrice_insert_le`,
  `recordPrice_le_sum_tree`) and alphabet scaling (`price_sharedRecord_eq`:
  $\operatorname{price}_F(\Delta_S(q)) = \delta_F(S)\log_2 q$).
* `extWedge` and `extContract`: integer matrices on `Finset (Fin Q)` realizing the exterior-algebra
  canonical anticommutation relations (`extContract_mul_extWedge_add`:
  $D_j L_i + L_i D_j = \delta_{ij} I$ over `ℤ`, hence valid in every characteristic including $2$).

### Section 3: Gaussian Mean Width and the Triangle Half-Perimeter Law
* `supportFun`, `projWidth`, `stdGaussian`, `meanWidth`: Gaussian mean width
  $W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[\max_{x \in S}\langle g, x\rangle]$,
  with symmetric projection-width integral (`meanWidth_eq_projWidth_integral`), translation
  invariance (`meanWidth_translate`), positive homogeneity (`meanWidth_smul_nonneg`), singleton
  vanishing (`meanWidth_singleton`), wire exactness (`meanWidth_pair`: $W(\{a,b\}) = \|a - b\|$),
  and **Triangle Half-Perimeter** (`meanWidth_triangle`:
  $W(\{a,b,c\}) = (\|a-b\| + \|b-c\| + \|c-a\|)/2$), strictly sandwiched between the longest wire
  and three independent Bell wires on any non-collinear triangle (`meanWidth_triangle_strict`).

### Section 4: Spectral Flat Rigidity and the Convex-Hull Duplication Dichotomy
* `IsFlatRecordCost`: axiomatization of homogeneous translation-invariant shared-record costs on
  $\mathbb{R}^D$ (satisfied by `meanWidth` via `meanWidth_isFlatRecordCost`), proving OpenAI's
  Minkowski segment additivity (`flatRecordCost_add_segment`: $\delta(K + \{0, v\}) = \delta(K) + \|v\|$)
  and triangle half-perimeter rigidity (`flatRecordCost_triangle_eq_half_perim` via $T + (-T)$).
* **Convex-Hull Observer-Duplication Dichotomy (`meanWidth_insert_eq_iff_mem_convexHull`)**:
  appending a redundant classical record copy at site $z$ incurs zero additional mean-width cost if
  and only if $z \in \operatorname{conv}(I)$.
-/

namespace SOA.Quantum

open Matrix Finset MeasureTheory
open scoped RealInnerProductSpace Kronecker NNReal ENNReal

/-!
## Section 1: Multipartite Tensors, Local Linear Restrictions, Spectral Points, and Entanglement Cuts
-/

/-- A multipartite tensor over scalar type `K` on party index type `J`, specifying a local Hilbert /
vector space dimension `dim j` at each party `j : J` and an array of coefficients `coeff` in the
computational product basis. -/
structure PartyTensor (K : Type*) (J : Type*) where
  /-- Local dimension at each party `j : J`. -/
  dim : J → ℕ
  /-- Tensor coefficients in the product basis `∀ j : J, Fin (dim j)`. -/
  coeff : (∀ j : J, Fin (dim j)) → K

namespace PartyTensor

section Operations

variable {K : Type*} {J : Type*}

/-- The zero tensor, with zero-dimensional local spaces at every party. -/
def zero [Zero K] : PartyTensor K J where
  dim _ := 0
  coeff _ := 0

/-- The unit scalar tensor, with one-dimensional local spaces and unit entry `1`. -/
def one [One K] : PartyTensor K J where
  dim _ := 1
  coeff _ := 1

@[simp]
lemma one_dim [One K] (j : J) : (one (K := K) (J := J)).dim j = 1 := rfl

/-- Tensor product `X ⊗ Y` of multipartite tensors, multiplying local dimensions at every party via
`finProdFinEquiv`. -/
def tensorProd [Mul K] (X Y : PartyTensor K J) : PartyTensor K J where
  dim j := X.dim j * Y.dim j
  coeff α :=
    X.coeff (fun j => (finProdFinEquiv.symm (α j)).1) *
      Y.coeff (fun j => (finProdFinEquiv.symm (α j)).2)

@[simp]
lemma tensorProd_dim [Mul K] (X Y : PartyTensor K J) (j : J) :
    (tensorProd X Y).dim j = X.dim j * Y.dim j := rfl

/-- Direct sum `X ⊕ Y` of multipartite tensors, placing `X` (indices `< X.dim j`, i.e.
`finSumFinEquiv ∘ Sum.inl`) and `Y` (indices `≥ X.dim j`, i.e. `finSumFinEquiv ∘ Sum.inr`) in
separate direct-sum blocks at every party. -/
def directSum [AddCommMonoid K] [Fintype J] [DecidableEq J]
    (X Y : PartyTensor K J) : PartyTensor K J where
  dim j := X.dim j + Y.dim j
  coeff α :=
    (if hL : ∀ j : J, (α j).1 < X.dim j then
      X.coeff (fun j => ⟨(α j).1, hL j⟩)
    else 0) +
    (if hR : ∀ j : J, X.dim j ≤ (α j).1 then
      Y.coeff (fun j => ⟨(α j).1 - X.dim j, Nat.sub_lt_left_of_lt_add (hR j) (α j).2⟩)
    else 0)

/-- `directSum` evaluates to `X` on the `finSumFinEquiv ∘ Sum.inl` block whenever `J` is nonempty. -/
theorem directSum_coeff_inl [AddCommMonoid K] [Fintype J] [DecidableEq J] [Nonempty J]
    (X Y : PartyTensor K J) (α : ∀ j : J, Fin (X.dim j)) :
    (directSum X Y).coeff (fun j => finSumFinEquiv (Sum.inl (α j))) = X.coeff α := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hL : ∀ j : J, (finSumFinEquiv (Sum.inl (α j)) : Fin (X.dim j + Y.dim j)).1 < X.dim j :=
    fun j => (α j).2
  have hnR : ¬ ∀ j : J, X.dim j ≤ (finSumFinEquiv (Sum.inl (α j)) : Fin (X.dim j + Y.dim j)).1 :=
    fun hR => Nat.not_lt_of_ge (hR j₀) (α j₀).2
  unfold directSum
  dsimp only
  split_ifs
  rw [add_zero]
  congr 1

/-- `directSum` evaluates to `Y` on the `finSumFinEquiv ∘ Sum.inr` block whenever `J` is nonempty. -/
theorem directSum_coeff_inr [AddCommMonoid K] [Fintype J] [DecidableEq J] [Nonempty J]
    (X Y : PartyTensor K J) (β : ∀ j : J, Fin (Y.dim j)) :
    (directSum X Y).coeff (fun j => finSumFinEquiv (Sum.inr (β j))) = Y.coeff β := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hnL : ¬ ∀ j : J, (finSumFinEquiv (Sum.inr (β j)) : Fin (X.dim j + Y.dim j)).1 < X.dim j := by
    intro hL
    have hge : X.dim j₀ ≤ (finSumFinEquiv (Sum.inr (β j₀)) : Fin (X.dim j₀ + Y.dim j₀)).1 := by
      simp
    exact Nat.not_lt_of_ge hge (hL j₀)
  have hR : ∀ j : J, X.dim j ≤ (finSumFinEquiv (Sum.inr (β j)) : Fin (X.dim j + Y.dim j)).1 := by
    intro j; simp
  unfold directSum
  dsimp only
  split_ifs
  rw [zero_add]
  congr 1
  funext j
  ext
  simp

/-- The GHZ / Quantum-Darwinism shared classical record tensor $\Delta_S(q) = \sum_{s < q}
\bigotimes_{j \in S} e_s$, with local dimension `q` on `S` and `1` off `S`. -/
def sharedRecord [CommSemiring K] [Fintype J] [DecidableEq J]
    (S : Finset J) (q : ℕ) : PartyTensor K J where
  dim j := if j ∈ S then q else 1
  coeff α :=
    ∑ s : Fin q, ∏ j : J,
      if _ : j ∈ S then (if (α j).1 = s.1 then (1 : K) else 0) else 1

lemma sharedRecord_coeff [CommSemiring K] [Fintype J] [DecidableEq J]
    (S : Finset J) (q : ℕ)
    (α : ∀ j : J, Fin ((sharedRecord (K := K) S q).dim j)) :
    (sharedRecord (K := K) S q).coeff α =
      ∑ s : Fin q, ∏ j : J,
        if _ : j ∈ S then (if (α j).1 = s.1 then (1 : K) else 0) else 1 := rfl

/-- Two-party $q$-level wire (maximally entangled unnormalized EPR/Bell pair) $E_{ab}(q) =
\Delta_{\{a,b\}}(q)$. When `a = b`, `{a, a} = {a}` gives a local vector at site `a`. -/
abbrev wire [CommSemiring K] [Fintype J] [DecidableEq J] (a b : J) (q : ℕ) : PartyTensor K J :=
  sharedRecord {a, b} q

lemma sharedRecord_coeff_eq_ite [CommSemiring K] [Fintype J] [DecidableEq J]
    {S : Finset J} (hS : S.Nonempty) {q : ℕ}
    (α : ∀ j : J, Fin ((sharedRecord (K := K) S q).dim j)) :
    (sharedRecord (K := K) S q).coeff α =
      if ∀ j₁ ∈ S, ∀ j₂ ∈ S, (α j₁).1 = (α j₂).1 then 1 else 0 := by
  obtain ⟨j₀, hj₀⟩ := hS
  have hj₀_lt : (α j₀).1 < q := by
    have hlt := (α j₀).2
    simpa [sharedRecord, hj₀] using hlt
  let s₀ : Fin q := ⟨(α j₀).1, hj₀_lt⟩
  unfold sharedRecord
  dsimp only
  split_ifs with hall
  · rw [Finset.sum_eq_single s₀]
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j ∈ S
      · have hval : (α j).1 = s₀.1 := hall j hj j₀ hj₀
        simp [hj, hval]
      · simp [hj]
    · intro s _ hs
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hne : (α j₀).1 ≠ s.1 := fun heq => hs (Fin.ext heq.symm)
      simp [hj₀, hne]
    · intro habs; exact absurd (Finset.mem_univ s₀) habs
  · refine Finset.sum_eq_zero fun s _ => ?_
    push Not at hall
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hall
    by_cases h1 : (α j₁).1 = s.1
    · have h2 : (α j₂).1 ≠ s.1 := fun h2 => hne (h1.trans h2.symm)
      exact Finset.prod_eq_zero (Finset.mem_univ j₂) (by simp [hj₂, h2])
    · exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hj₁, h1])

lemma wire_comm [CommSemiring K] [Fintype J] [DecidableEq J] (a b : J) (q : ℕ) :
    wire (K := K) a b q = wire (K := K) b a q := by
  simp [wire, Finset.pair_comm]

lemma wire_twoQubit_dim [CommSemiring K] (j : Fin 2) :
    (wire (K := K) (0 : Fin 2) (1 : Fin 2) 2).dim j = 2 := by
  fin_cases j <;> rfl

/-- Embed a pair of qubit indices `(x, y) : Fin 2 × Fin 2` into the basis index type of
`wire 0 1 2`. -/
def twoQubitIdx [CommSemiring K] (p : Fin 2 × Fin 2) (j : Fin 2) :
    Fin ((wire (K := K) (0 : Fin 2) (1 : Fin 2) 2).dim j) :=
  finCongr (wire_twoQubit_dim (K := K) j).symm (if j = 0 then p.1 else p.2)

/-- On `J = Fin 2` with `q = 2`, the binary wire `wire 0 1 2` has computational-basis coefficients
equal to the Kronecker delta `|00⟩ + |11⟩`. -/
theorem wire_twoQubit_coeff [CommSemiring K] (p : Fin 2 × Fin 2) :
    (wire (K := K) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p) =
      if p.1 = p.2 then 1 else 0 := by
  have hS : ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).Nonempty := by simp
  rw [sharedRecord_coeff_eq_ite hS]
  have h0 : (twoQubitIdx (K := K) p 0).1 = p.1.1 := rfl
  have h1 : (twoQubitIdx (K := K) p 1).1 = p.2.1 := rfl
  by_cases hp : p.1 = p.2
  · have hall : ∀ j₁ ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
        ∀ j₂ ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
        (twoQubitIdx (K := K) p j₁).1 = (twoQubitIdx (K := K) p j₂).1 := by
      intro j₁ _ j₂ _
      fin_cases j₁ <;> fin_cases j₂ <;> simp [h0, h1, hp]
    split_ifs <;> tauto
  · have hnall : ¬ ∀ j₁ ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
        ∀ j₂ ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)),
        (twoQubitIdx (K := K) p j₁).1 = (twoQubitIdx (K := K) p j₂).1 := by
      intro hall
      have heq := hall 0 (by simp) 1 (by simp)
      rw [h0, h1] at heq
      exact hp (Fin.ext heq)
    split_ifs <;> tauto

/-- Normalized complex state vector `(|00⟩ + |11⟩) / √2` obtained by scaling `wire 0 1 2` over `ℂ`. -/
noncomputable def bellStateVec (p : Fin 2 × Fin 2) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (wire (K := ℂ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p)

/-- `bellStateVec` is unit-normalized in $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
theorem bellStateVec_normSq_sum_eq_one :
    ∑ p : Fin 2 × Fin 2, Complex.normSq (bellStateVec p) = 1 := by
  simp only [bellStateVec, wire_twoQubit_coeff, Fintype.sum_prod_type, Fin.sum_univ_two,
    map_mul, Complex.normSq_ofReal]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  norm_num [hsq]

/-- **Bridge to `SOA.Bell.phiPlus`**: contracting a real two-qubit observable `M : SOA.Bell.Op4`
against the normalized binary wire `(1/√2) wire 0 1 2` reproduces the maximally entangled Bell state
functional `SOA.Bell.phiPlus M`. -/
theorem wire_twoQubit_expectation_eq_phiPlus (M : SOA.Bell.Op4) :
    (1 / 2 : ℝ) *
      (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
        (wire (K := ℝ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p) *
          M p q *
          (wire (K := ℝ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx q)) =
      SOA.Bell.phiPlus M := by
  simp only [wire_twoQubit_coeff, Fintype.sum_prod_type, Fin.sum_univ_two, SOA.Bell.phiPlus,
    LinearMap.coe_mk, AddHom.coe_mk]
  norm_num
  ring

end Operations

/-! ### Local Linear Restrictions -/

section Restrictions

variable {K : Type*} [CommSemiring K] {J : Type*} [Fintype J] [DecidableEq J]

/-- `Restricts X Y` ($X \le Y$ in Strassen's preorder) holds when local linear maps `L j` at each
party `j : J` transform `Y` into `X`. -/
def Restricts (X Y : PartyTensor K J) : Prop :=
  ∃ L : ∀ j : J, Matrix (Fin (X.dim j)) (Fin (Y.dim j)) K,
    ∀ α : ∀ j : J, Fin (X.dim j),
      X.coeff α = ∑ β : ∀ j : J, Fin (Y.dim j), (∏ j : J, L j (α j) (β j)) * Y.coeff β

theorem Restricts.refl (X : PartyTensor K J) : Restricts X X := by
  refine ⟨fun _ => 1, fun α => ?_⟩
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ β j := Function.ne_iff.mp hβα.symm
    have h0 : ∏ j' : J, (1 : Matrix (Fin (X.dim j')) (Fin (X.dim j')) K) (α j') (β j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [h0, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ α) habs

theorem Restricts.trans {X Y Z : PartyTensor K J}
    (hXY : Restricts X Y) (hYZ : Restricts Y Z) : Restricts X Z := by
  obtain ⟨L₁, hL₁⟩ := hXY
  obtain ⟨L₂, hL₂⟩ := hYZ
  refine ⟨fun j => L₁ j * L₂ j, fun α => ?_⟩
  rw [hL₁ α]
  simp_rw [hL₂, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j βj => L₁ j (α j) βj * L₂ j βj (γ j)).symm

/-- Reindexing local basis coordinates by equivalences `e j` yields a restriction. -/
theorem restricts_of_equiv {X Y : PartyTensor K J}
    (e : ∀ j : J, Fin (X.dim j) ≃ Fin (Y.dim j))
    (hcoeff : ∀ α, X.coeff α = Y.coeff (fun j => e j (α j))) : Restricts X Y := by
  refine ⟨fun j r c => if e j r = c then 1 else 0, fun α => ?_⟩
  rw [Finset.sum_eq_single (fun j => e j (α j))]
  · simp [hcoeff α]
  · intro β _ hβ
    obtain ⟨j, hj⟩ : ∃ j, e j (α j) ≠ β j := Function.ne_iff.mp hβ.symm
    have h0 : (∏ j' : J, if e j' (α j') = β j' then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [h0, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The unit tensor restricts from any nonempty shared classical record $\Delta_S(q)$ ($q \ge 1$),
even in positive characteristic dividing $q$. -/
theorem restricts_one_sharedRecord {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Restricts (one (K := K) (J := J)) (sharedRecord S q) := by
  have hpos : ∀ j : J, 0 < (sharedRecord (K := K) S q).dim j := fun j => by
    simp only [sharedRecord]; split_ifs <;> omega
  let β₀ : ∀ j : J, Fin ((sharedRecord (K := K) S q).dim j) := fun j => ⟨0, hpos j⟩
  refine ⟨fun _ _ c => if c.1 = 0 then 1 else 0, fun _ => ?_⟩
  rw [Finset.sum_eq_single β₀]
  · have hprod : (∏ j : J, if (β₀ j).1 = 0 then (1 : K) else 0) = 1 := by simp [β₀]
    have hc : (sharedRecord (K := K) S q).coeff β₀ = 1 := by
      rw [sharedRecord_coeff_eq_ite hS]
      simp [β₀]
    rw [hprod, hc, one_mul]
    rfl
  · intro β _ hβ
    obtain ⟨j, hj⟩ : ∃ j, β j ≠ β₀ j := Function.ne_iff.mp hβ
    have hj0 : (β j).1 ≠ 0 := fun h0 => hj (Fin.ext h0)
    have h0 : (∏ j' : J, if (β j').1 = 0 then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0])
    rw [h0, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ β₀) habs

/-- A singleton shared record $\Delta_{\{a\}}(q)$ is a local vector and restricts from `one`. -/
theorem restricts_singleton_sharedRecord_one (a : J) (q : ℕ) :
    Restricts (sharedRecord (K := K) {a} q) one := by
  refine ⟨fun _ _ _ => 1, fun α => ?_⟩
  let β₀ : ∀ j : J, Fin ((one (K := K) (J := J)).dim j) := fun _ => ⟨0, Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single β₀]
  · have hc : (sharedRecord (K := K) {a} q).coeff α = 1 := by
      rw [sharedRecord_coeff_eq_ite (Finset.singleton_nonempty a)]
      simp
    rw [hc]
    simp [one]
  · intro β _ hβ
    exfalso
    apply hβ
    funext j
    exact Fin.ext (by
      have hlt : (β j).1 < 1 := (β j).2
      simp only [β₀]
      omega)
  · intro habs; exact absurd (Finset.mem_univ β₀) habs

/-- **Subset marginalization**: if $\emptyset \neq S_1 \subseteq S_2$, discarding/summing out the
copies at $S_2 \setminus S_1$ restricts $\Delta_{S_2}(q)$ to $\Delta_{S_1}(q)$ in every
characteristic. -/
theorem restricts_sharedRecord_subset {S₁ S₂ : Finset J}
    (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (q : ℕ) :
    Restricts (sharedRecord (K := K) S₁ q) (sharedRecord (K := K) S₂ q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨a, ha⟩ := hS₁
    refine ⟨fun _ => 0, fun α => ?_⟩
    exact Fin.elim0 (by simpa [sharedRecord, ha] using α a)
  · obtain ⟨a, ha₁⟩ := hS₁
    have hS₁' : S₁.Nonempty := ⟨a, ha₁⟩
    have ha₂ : a ∈ S₂ := hsub ha₁
    have hS₂ : S₂.Nonempty := ⟨a, ha₂⟩
    refine ⟨fun j r c =>
      if _ : j ∈ S₁ then (if r.1 = c.1 then 1 else 0)
      else 1, fun α => ?_⟩
    rw [sharedRecord_coeff_eq_ite hS₁' α]
    split_ifs with hall
    · have hpos₂ : ∀ j : J, (if j ∈ S₂ then (α a).1 else 0) <
          (sharedRecord (K := K) S₂ q).dim j := by
        intro j
        simp only [sharedRecord]
        split_ifs with hj₂
        · have hlt := (α a).2
          simpa [sharedRecord, ha₁] using hlt
        · exact Nat.zero_lt_one
      let β₀ : ∀ j : J, Fin ((sharedRecord (K := K) S₂ q).dim j) :=
        fun j => ⟨if j ∈ S₂ then (α a).1 else 0, hpos₂ j⟩
      rw [Finset.sum_eq_single β₀]
      · have hprod : (∏ j : J,
            if _ : j ∈ S₁ then (if (α j).1 = (β₀ j).1 then (1 : K) else 0) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hj₁ : j ∈ S₁
          · have hj₂ : j ∈ S₂ := hsub hj₁
            have heq : (α j).1 = (β₀ j).1 := by simp [β₀, hj₂, hall j hj₁ a ha₁]
            simp [hj₁, heq]
          · simp [hj₁]
        have hc : (sharedRecord (K := K) S₂ q).coeff β₀ = 1 := by
          rw [sharedRecord_coeff_eq_ite hS₂]
          have hconst₀ : ∀ j₁ ∈ S₂, ∀ j₂ ∈ S₂, (β₀ j₁).1 = (β₀ j₂).1 := by
            intro j₁ hj₁ j₂ hj₂
            simp [β₀, hj₁, hj₂]
          split_ifs
          rfl
        rw [hprod, hc, mul_one]
      · intro β _ hβ
        by_cases hconst : ∀ j₁ ∈ S₂, ∀ j₂ ∈ S₂, (β j₁).1 = (β j₂).1
        · by_cases hmatch : (α a).1 = (β a).1
          · exfalso
            apply hβ
            funext j
            apply Fin.ext
            by_cases hj₂ : j ∈ S₂
            · simp [β₀, hj₂, hconst j hj₂ a ha₂, hmatch]
            · have hlt : (β j).1 < 1 := by simpa [sharedRecord, hj₂] using (β j).2
              simp [β₀, hj₂]
              omega
          · have h0 : (∏ j : J,
                if _ : j ∈ S₁ then (if (α j).1 = (β j).1 then (1 : K) else 0) else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha₁, hmatch])
            rw [h0, zero_mul]
        · have hc0 : (sharedRecord (K := K) S₂ q).coeff β = 0 := by
            rw [sharedRecord_coeff_eq_ite hS₂]
            simp [hconst]
          rw [hc0, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ β₀) habs
    · refine (Finset.sum_eq_zero fun β _ => ?_).symm
      push Not at hall
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := hall
      by_cases hconst : ∀ k₁ ∈ S₂, ∀ k₂ ∈ S₂, (β k₁).1 = (β k₂).1
      · by_cases h1 : (α j₁).1 = (β j₁).1
        · have h2 : (α j₂).1 ≠ (β j₂).1 := by
            intro h2
            exact hne ((h1.trans (hconst j₁ (hsub hj₁) j₂ (hsub hj₂))).trans h2.symm)
          have h0 : (∏ j : J,
              if _ : j ∈ S₁ then (if (α j).1 = (β j).1 then (1 : K) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₂) (by simp [hj₂, h2])
          rw [h0, zero_mul]
        · have h0 : (∏ j : J,
              if _ : j ∈ S₁ then (if (α j).1 = (β j).1 then (1 : K) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hj₁, h1])
          rw [h0, zero_mul]
      · have hc0 : (sharedRecord (K := K) S₂ q).coeff β = 0 := by
          rw [sharedRecord_coeff_eq_ite hS₂]
          simp [hconst]
        rw [hc0, mul_zero]

/-- **Marginal wire restriction**: for any two observers $a, b \in S$, the shared classical record
$\Delta_S(q)$ restricts locally to the wire $E_{ab}(q)$. -/
theorem restricts_wire_of_mem {S : Finset J} {a b : J}
    (ha : a ∈ S) (hb : b ∈ S) (q : ℕ) :
    Restricts (wire (K := K) a b q) (sharedRecord (K := K) S q) := by
  refine restricts_sharedRecord_subset (by simp) ?_ q
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- **Wigner's-friend / Quantum-Darwinism coherent record broadcasting**: if site $a \in S$ already
holds a copy of the $q$-valued record $\Delta_S(q)$, supplying a wire $E_{ab}(q)$ between $a$ and
$b$ and equating the two indices at $a$ ($|s\rangle\langle s, s|$, dual to local CNOT copying)
produces the extended shared record $\Delta_{S \cup \{b\}}(q)$. -/
theorem restricts_sharedRecord_insert {S : Finset J} {a : J}
    (ha : a ∈ S) (b : J) (q : ℕ) :
    Restricts (sharedRecord (K := K) (insert b S) q)
      (tensorProd (sharedRecord (K := K) S q) (wire (K := K) a b q)) := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨fun _ => 0, fun α => ?_⟩
    have ha' : a ∈ insert b S := Finset.mem_insert_of_mem ha
    exact Fin.elim0 (by simpa [sharedRecord, ha'] using α a)
  · have hS : S.Nonempty := ⟨a, ha⟩
    have hins : (insert b S).Nonempty := Finset.insert_nonempty b S
    have hwire : ({a, b} : Finset J).Nonempty := by simp
    by_cases hb : b ∈ S
    · have h_eq : insert b S = S := Finset.insert_eq_of_mem hb
      rw [h_eq]
      let X := sharedRecord (K := K) S q
      let W := sharedRecord (K := K) {a, b} q
      refine ⟨fun _ r c =>
        let p := finProdFinEquiv.symm c
        (if r = p.1 then 1 else 0) * (if p.2.1 = 0 then 1 else 0), fun α => ?_⟩
      have hposW : ∀ j : J, 0 < W.dim j := fun j => by
        simp only [W, sharedRecord]; split_ifs <;> omega
      let β₀ : ∀ j : J, Fin ((tensorProd X W).dim j) :=
        fun j => finProdFinEquiv (α j, ⟨0, hposW j⟩)
      rw [Finset.sum_eq_single β₀]
      · have hprod : (∏ j : J,
            (if α j = (finProdFinEquiv.symm (β₀ j)).1 then (1 : K) else 0) *
              (if (finProdFinEquiv.symm (β₀ j)).2.1 = 0 then 1 else 0)) = 1 := by
          simp [β₀]
        have hw0 : W.coeff (fun j => (finProdFinEquiv.symm (β₀ j)).2) = 1 := by
          rw [sharedRecord_coeff_eq_ite hwire]
          simp [β₀]
        have hx0 : X.coeff (fun j => (finProdFinEquiv.symm (β₀ j)).1) = X.coeff α := by
          congr 1; funext j; simp [β₀]
        dsimp only [tensorProd]
        rw [hprod, hx0, hw0, one_mul, mul_one]
      · intro β _ hβ
        have hnot : ¬ (∀ j, α j = (finProdFinEquiv.symm (β j)).1 ∧
            (finProdFinEquiv.symm (β j)).2.1 = 0) := by
          intro hall
          apply hβ
          funext j
          obtain ⟨h1, h2⟩ := hall j
          have hp : finProdFinEquiv.symm (β j) = (α j, ⟨0, hposW j⟩) :=
            Prod.ext h1.symm (Fin.ext h2)
          exact (finProdFinEquiv.apply_symm_apply (β j)).symm.trans (congrArg finProdFinEquiv hp)
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        have hfac0 :
            ((if α j = (finProdFinEquiv.symm (β j)).1 then (1 : K) else 0) *
              (if (finProdFinEquiv.symm (β j)).2.1 = 0 then 1 else 0)) = 0 := by
          by_cases h1 : α j = (finProdFinEquiv.symm (β j)).1
          · have h2 : (finProdFinEquiv.symm (β j)).2.1 ≠ 0 := hj h1
            simp [h1, h2]
          · simp [h1]
        have h0 : (∏ j' : J,
            (if α j' = (finProdFinEquiv.symm (β j')).1 then (1 : K) else 0) *
              (if (finProdFinEquiv.symm (β j')).2.1 = 0 then 1 else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hfac0
        dsimp only
        rw [h0, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ β₀) habs
    · let Z := sharedRecord (K := K) (insert b S) q
      let X := sharedRecord (K := K) S q
      let W := sharedRecord (K := K) {a, b} q
      let map₁ : ∀ j : J, Fin (Z.dim j) → Fin (X.dim j) := fun j r =>
        if hj : j ∈ S then
          ⟨r.1, by
            have hj' : j ∈ insert b S := Finset.mem_insert_of_mem hj
            simpa [Z, X, sharedRecord, hj, hj'] using r.2⟩
        else ⟨0, by simp [X, sharedRecord, hj]⟩
      let map₂ : ∀ j : J, Fin (Z.dim j) → Fin (W.dim j) := fun j r =>
        if hjw : j ∈ ({a, b} : Finset J) then
          ⟨r.1, by
            have hj' : j ∈ insert b S := by
              rcases Finset.mem_insert.mp hjw with hja | hjb
              · rw [hja]; exact Finset.mem_insert_of_mem ha
              · rw [Finset.mem_singleton.mp hjb]; exact Finset.mem_insert_self b S
            simpa [Z, W, sharedRecord, hjw, hj'] using r.2⟩
        else ⟨0, by simp [W, sharedRecord, hjw]⟩
      let pairTarget : ∀ j : J, Fin (Z.dim j) → Fin ((tensorProd X W).dim j) :=
        fun j r => finProdFinEquiv (map₁ j r, map₂ j r)
      refine ⟨fun j r c => if c = pairTarget j r then 1 else 0, fun α => ?_⟩
      let β₀ : ∀ j : J, Fin ((tensorProd X W).dim j) := fun j => pairTarget j (α j)
      rw [Finset.sum_eq_single β₀]
      · have hprod : (∏ j : J, if β₀ j = pairTarget j (α j) then (1 : K) else 0) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          split_ifs with heq
          · rfl
          · exact absurd rfl heq
        rw [hprod, one_mul]
        dsimp only [tensorProd]
        have hx : (fun j => (finProdFinEquiv.symm (β₀ j)).1) = fun j => map₁ j (α j) := by
          funext j; simp [β₀, pairTarget]
        have hw : (fun j => (finProdFinEquiv.symm (β₀ j)).2) = fun j => map₂ j (α j) := by
          funext j; simp [β₀, pairTarget]
        rw [hx, hw]
        rw [sharedRecord_coeff_eq_ite hins α,
          sharedRecord_coeff_eq_ite hS (fun j => map₁ j (α j)),
          sharedRecord_coeff_eq_ite hwire (fun j => map₂ j (α j))]
        have hiff_both : (∀ j₁ ∈ insert b S, ∀ j₂ ∈ insert b S, (α j₁).1 = (α j₂).1) ↔
            (∀ j₁ ∈ S, ∀ j₂ ∈ S, (map₁ j₁ (α j₁)).1 = (map₁ j₂ (α j₂)).1) ∧
            (∀ j₁ ∈ ({a, b} : Finset J), ∀ j₂ ∈ ({a, b} : Finset J),
              (map₂ j₁ (α j₁)).1 = (map₂ j₂ (α j₂)).1) := by
          constructor
          · intro hall
            refine ⟨fun j₁ hj₁ j₂ hj₂ => ?_, fun j₁ hj₁ j₂ hj₂ => ?_⟩
            · simp [map₁, hj₁, hj₂,
                hall j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂)]
            · have hj₁' : j₁ ∈ insert b S := by
                rcases Finset.mem_insert.mp hj₁ with h1 | h1
                · rw [h1]; exact Finset.mem_insert_of_mem ha
                · rw [Finset.mem_singleton.mp h1]; exact Finset.mem_insert_self b S
              have hj₂' : j₂ ∈ insert b S := by
                rcases Finset.mem_insert.mp hj₂ with h2 | h2
                · rw [h2]; exact Finset.mem_insert_of_mem ha
                · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_insert_self b S
              simp only [map₂, hj₁, hj₂, ↓reduceDIte]
              exact hall j₁ hj₁' j₂ hj₂'
          · rintro ⟨hallS, hallW⟩ j₁ hj₁ j₂ hj₂
            have hab : (α a).1 = (α b).1 := by
              have h := hallW a (by simp) b (by simp)
              simpa [map₂] using h
            have h_to_a : ∀ j ∈ insert b S, (α j).1 = (α a).1 := by
              intro j hj
              rcases Finset.mem_insert.mp hj with hj_b | hjS
              · rw [hj_b]; exact hab.symm
              · have h := hallS j hjS a ha
                simpa [map₁, hjS, ha] using h
            exact (h_to_a j₁ hj₁).trans (h_to_a j₂ hj₂).symm
        rw [ite_congr (propext hiff_both) (fun _ => rfl) (fun _ => rfl)]
        split_ifs <;> first | tauto | simp
      · intro β _ hβ
        obtain ⟨j, hj⟩ : ∃ j, β j ≠ β₀ j := Function.ne_iff.mp hβ
        have h0 : (∏ j' : J, if β j' = pairTarget j' (α j') then (1 : K) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          split_ifs with heq
          · exact absurd heq hj
          · rfl
        rw [h0, zero_mul]
      · intro habs; exact absurd (Finset.mem_univ β₀) habs

/-- **Teleportation / entanglement-swapping wire routing**: contracting two $q$-level wires
$E_{ab}(q)$ and $E_{bc}(q)$ at their shared endpoint $b$ produces the end-to-end wire $E_{ac}(q)$,
proved uniformly by coherent broadcasting onto $\{a, b, c\}$ followed by marginalizing $b$. -/
theorem restricts_wire_trans (a b c : J) (q : ℕ) :
    Restricts (wire (K := K) a c q)
      (tensorProd (wire (K := K) a b q) (wire (K := K) b c q)) := by
  have hb : b ∈ ({a, b} : Finset J) := by simp
  refine Restricts.trans
    (restricts_sharedRecord_subset (by simp) ?_ q)
    (restricts_sharedRecord_insert hb c q)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- Alphabet dimension monotonicity: for $q_1 \le q_2$ and nonempty $S$, projecting local basis
states onto the first $q_1$ levels restricts $\Delta_S(q_2)$ to $\Delta_S(q_1)$. -/
theorem restricts_sharedRecord_mono_dim {S : Finset J} (hS : S.Nonempty)
    {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) :
    Restricts (sharedRecord (K := K) S q₁) (sharedRecord (K := K) S q₂) := by
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁
  · obtain ⟨a, ha⟩ := hS
    refine ⟨fun _ => 0, fun α => ?_⟩
    exact Fin.elim0 (by simpa [sharedRecord, ha] using α a)
  · refine ⟨fun _ r c => if r.1 = c.1 then 1 else 0, fun α => ?_⟩
    have hlt₂ : ∀ j : J, (α j).1 < (sharedRecord (K := K) S q₂).dim j := by
      intro j
      have h := (α j).2
      simp only [sharedRecord] at h ⊢
      split_ifs with hj
      · simp only [hj, ↓reduceIte] at h
        exact lt_of_lt_of_le h hle
      · simp only [hj, ↓reduceIte] at h
        exact h
    let β₀ : ∀ j : J, Fin ((sharedRecord (K := K) S q₂).dim j) := fun j => ⟨(α j).1, hlt₂ j⟩
    rw [Finset.sum_eq_single β₀]
    · have hprod : (∏ j : J, if (α j).1 = (β₀ j).1 then (1 : K) else 0) = 1 := by simp [β₀]
      rw [hprod, one_mul, sharedRecord_coeff_eq_ite hS α, sharedRecord_coeff_eq_ite hS β₀]
    · intro β _ hβ
      obtain ⟨j, hj⟩ : ∃ j, β j ≠ β₀ j := Function.ne_iff.mp hβ
      have hjv : (α j).1 ≠ (β j).1 := fun heq => hj (Fin.ext heq.symm)
      have h0 : (∏ j' : J, if (α j').1 = (β j').1 then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjv])
      rw [h0, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ β₀) habs

private def sharedRecordMulEquiv (S : Finset J) (q₁ q₂ : ℕ) (j : J) :
    Fin ((sharedRecord (K := K) S (q₁ * q₂)).dim j) ≃
      Fin ((tensorProd (sharedRecord (K := K) S q₁) (sharedRecord (K := K) S q₂)).dim j) :=
  finCongr (by simp only [sharedRecord, tensorProd]; split_ifs <;> simp)

private lemma sharedRecord_mul_coeff_eq {S : Finset J} (hS : S.Nonempty) (q₁ q₂ : ℕ)
    (α : ∀ j : J, Fin ((sharedRecord (K := K) S (q₁ * q₂)).dim j)) :
    (sharedRecord (K := K) S (q₁ * q₂)).coeff α =
      (tensorProd (sharedRecord (K := K) S q₁) (sharedRecord (K := K) S q₂)).coeff
        (fun j => sharedRecordMulEquiv (K := K) S q₁ q₂ j (α j)) := by
  let β := fun j => sharedRecordMulEquiv (K := K) S q₁ q₂ j (α j)
  let β₁ := fun j => (finProdFinEquiv.symm (β j)).1
  let β₂ := fun j => (finProdFinEquiv.symm (β j)).2
  change (sharedRecord (K := K) S (q₁ * q₂)).coeff α =
    (sharedRecord (K := K) S q₁).coeff β₁ * (sharedRecord (K := K) S q₂).coeff β₂
  rw [sharedRecord_coeff_eq_ite hS α, sharedRecord_coeff_eq_ite hS β₁,
    sharedRecord_coeff_eq_ite hS β₂]
  have hdiv : ∀ j ∈ S, (β₁ j).1 = (α j).1 / q₂ := by
    intro j hj
    have hd2 : (sharedRecord (K := K) S q₂).dim j = q₂ := by simp [sharedRecord, hj]
    change ((β j).divNat).1 = (α j).1 / q₂
    simp only [Fin.divNat, hd2]
    rfl
  have hmod : ∀ j ∈ S, (β₂ j).1 = (α j).1 % q₂ := by
    intro j hj
    have hd2 : (sharedRecord (K := K) S q₂).dim j = q₂ := by simp [sharedRecord, hj]
    change ((β j).modNat).1 = (α j).1 % q₂
    simp only [Fin.modNat, hd2]
    rfl
  have heq_iff : (∀ j₁ ∈ S, ∀ j₂ ∈ S, (α j₁).1 = (α j₂).1) ↔
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, (β₁ j₁).1 = (β₁ j₂).1) ∧
      (∀ j₁ ∈ S, ∀ j₂ ∈ S, (β₂ j₁).1 = (β₂ j₂).1) := by
    constructor
    · intro hall
      refine ⟨fun j₁ hj₁ j₂ hj₂ => ?_, fun j₁ hj₁ j₂ hj₂ => ?_⟩
      · rw [hdiv j₁ hj₁, hdiv j₂ hj₂, hall j₁ hj₁ j₂ hj₂]
      · rw [hmod j₁ hj₁, hmod j₂ hj₂, hall j₁ hj₁ j₂ hj₂]
    · rintro ⟨h1, h2⟩ j₁ hj₁ j₂ hj₂
      have hd_eq : (α j₁).1 / q₂ = (α j₂).1 / q₂ := by
        rw [← hdiv j₁ hj₁, ← hdiv j₂ hj₂, h1 j₁ hj₁ j₂ hj₂]
      have hm_eq : (α j₁).1 % q₂ = (α j₂).1 % q₂ := by
        rw [← hmod j₁ hj₁, ← hmod j₂ hj₂, h2 j₁ hj₁ j₂ hj₂]
      calc (α j₁).1 = q₂ * ((α j₁).1 / q₂) + (α j₁).1 % q₂ := (Nat.div_add_mod _ _).symm
        _ = q₂ * ((α j₂).1 / q₂) + (α j₂).1 % q₂ := by rw [hd_eq, hm_eq]
        _ = (α j₂).1 := Nat.div_add_mod _ _
  rw [ite_congr (propext heq_iff) (fun _ => rfl) (fun _ => rfl)]
  split_ifs <;> first | tauto | simp

theorem restricts_sharedRecord_mul_tensorProd {S : Finset J} (hS : S.Nonempty) (q₁ q₂ : ℕ) :
    Restricts (sharedRecord (K := K) S (q₁ * q₂))
      (tensorProd (sharedRecord (K := K) S q₁) (sharedRecord (K := K) S q₂)) :=
  restricts_of_equiv (sharedRecordMulEquiv S q₁ q₂) (sharedRecord_mul_coeff_eq hS q₁ q₂)

theorem restricts_tensorProd_sharedRecord_mul {S : Finset J} (hS : S.Nonempty) (q₁ q₂ : ℕ) :
    Restricts (tensorProd (sharedRecord (K := K) S q₁) (sharedRecord (K := K) S q₂))
      (sharedRecord (K := K) S (q₁ * q₂)) := by
  refine restricts_of_equiv (fun j => (sharedRecordMulEquiv S q₁ q₂ j).symm) fun α => ?_
  have h := sharedRecord_mul_coeff_eq (K := K) hS q₁ q₂
    (fun j => (sharedRecordMulEquiv S q₁ q₂ j).symm (α j))
  have he : (fun j => sharedRecordMulEquiv (K := K) S q₁ q₂ j
      ((sharedRecordMulEquiv S q₁ q₂ j).symm (α j))) = α :=
    funext fun j => Equiv.apply_symm_apply _ _
  rw [he] at h
  exact h.symm

end Restrictions

end PartyTensor

/-! ### Strassen's Asymptotic Spectrum Points -/

/-- A point `F` in Strassen's asymptotic spectrum of multipartite tensors on party set `J` over
field `K`: a nonnegative monotone semiring homomorphism normalized on the full-party diagonal
$\Delta_J(r)$. -/
structure SpectralPoint (K : Type*) (J : Type*) [Field K] [Fintype J] [DecidableEq J] where
  /-- Underlying real-valued invariant on multipartite tensors. -/
  toFun : PartyTensor K J → ℝ
  nonneg : ∀ T, 0 ≤ toFun T
  map_zero : toFun PartyTensor.zero = 0
  map_one : toFun PartyTensor.one = 1
  mono : ∀ {X Y}, PartyTensor.Restricts X Y → toFun X ≤ toFun Y
  map_tensorProd : ∀ X Y, toFun (PartyTensor.tensorProd X Y) = toFun X * toFun Y
  map_directSum : ∀ X Y, toFun (PartyTensor.directSum X Y) = toFun X + toFun Y
  map_univ_diag : ∀ r : ℕ, toFun (PartyTensor.sharedRecord Finset.univ r) = r

instance {K J : Type*} [Field K] [Fintype J] [DecidableEq J] :
    CoeFun (SpectralPoint K J) (fun _ => PartyTensor K J → ℝ) :=
  ⟨SpectralPoint.toFun⟩

/-! ### Rectangular Matrix Skeleton Factorization and Entanglement-Cut Rank -/

section FlatteningRank

section MatrixRankHelpers

variable {K : Type*} [Field K]

/-- **Full-rank skeleton factorization** over any field `K`: every rectangular matrix
`A : Matrix m n K` factors through `Fin r` (`r = A.rank`) as `A = V * C` where `V` is
left-invertible (`L * V = 1`) and `C` is right-invertible (`C * R = 1`). -/
theorem exists_rank_factorization {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n K) :
    ∃ (r : ℕ) (_ : r = A.rank)
      (V : Matrix m (Fin r) K) (C : Matrix (Fin r) n K)
      (L : Matrix (Fin r) m K) (R : Matrix n (Fin r) K),
      A = V * C ∧ L * V = 1 ∧ C * R = 1 := by
  let W := LinearMap.range A.mulVecLin
  have hfin : Module.finrank K W = A.rank := rfl
  let b : Module.Basis (Fin A.rank) K W := (Module.finBasis K W).reindex (finCongr hfin)
  have hcol : ∀ j : n, A.col j ∈ W := fun j => ⟨Pi.single j 1, by simp⟩
  let V : Matrix m (Fin A.rank) K := fun i p => (b p).1 i
  let C : Matrix (Fin A.rank) n K := fun p j => b.repr ⟨A.col j, hcol j⟩ p
  have hVC : A = V * C := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum := congrArg (fun w : W => w.1 i) (b.sum_repr ⟨A.col j, hcol j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hsum
    simpa [V, C, mul_comm] using hsum.symm
  have hC_rank : C.rank = Fintype.card (Fin A.rank) := by
    apply le_antisymm (Matrix.rank_le_card_height C)
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (V * C).rank := by rw [← hVC]
      _ ≤ C.rank := Matrix.rank_mul_le_right V C
  have hC_surj : Function.Surjective C.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hC_rank
  let R : Matrix n (Fin A.rank) K := fun j q => Classical.choose (hC_surj (Pi.single q 1)) j
  have hCR : C * R = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    have hq := congrFun (Classical.choose_spec (hC_surj (Pi.single q 1))) p
    simpa [Matrix.mulVec, dotProduct, R, Matrix.one_apply, Pi.single_apply, eq_comm] using hq
  have hVT_rank : Vᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    apply le_antisymm (Matrix.rank_le_card_width V)
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (V * C).rank := by rw [← hVC]
      _ ≤ V.rank := Matrix.rank_mul_le_left V C
  have hVT_surj : Function.Surjective Vᵀ.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hVT_rank
  let L : Matrix (Fin A.rank) m K := fun q i => Classical.choose (hVT_surj (Pi.single q 1)) i
  have hLV : L * V = 1 := by
    ext q p
    rw [Matrix.mul_apply]
    have hq := congrFun (Classical.choose_spec (hVT_surj (Pi.single q 1))) p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] at hq
    calc ∑ i : m, L q i * V i p
        = ∑ i : m, V i p * Classical.choose (hVT_surj (Pi.single q 1)) i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = if p = q then 1 else 0 := hq
      _ = (1 : Matrix (Fin A.rank) (Fin A.rank) K) q p := by
          simp [Matrix.one_apply, eq_comm]
  exact ⟨A.rank, rfl, V, C, L, R, hVC, hLV, hCR⟩

/-- Matrix rank is multiplicative under Kronecker tensor product over any field. -/
theorem rank_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨rA, hrA, VA, CA, LA, RA, hA, hLA, hCA⟩ := exists_rank_factorization A
  obtain ⟨rB, hrB, VB, CB, LB, RB, hB, hLB, hCB⟩ := exists_rank_factorization B
  rw [← hrA, ← hrB]
  apply le_antisymm
  · have hfac : A ⊗ₖ B = (VA ⊗ₖ VB) * (CA ⊗ₖ CB) := by
      rw [hA, hB, Matrix.mul_kronecker_mul]
    calc (A ⊗ₖ B).rank = ((VA ⊗ₖ VB) * (CA ⊗ₖ CB)).rank := by rw [hfac]
      _ ≤ (VA ⊗ₖ VB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin rA × Fin rB) := Matrix.rank_le_card_width _
      _ = rA * rB := by simp
  · have hid : (LA ⊗ₖ LB) * (A ⊗ₖ B) * (RA ⊗ₖ RB) =
        (1 : Matrix (Fin rA × Fin rB) (Fin rA × Fin rB) K) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hB]
      have h1 : LA * (VA * CA) * RA = 1 := by
        calc LA * (VA * CA) * RA = (LA * VA) * (CA * RA) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLA, hCA, mul_one]
      have h2 : LB * (VB * CB) * RB = 1 := by
        calc LB * (VB * CB) * RB = (LB * VB) * (CB * RB) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLB, hCB, mul_one]
      rw [h1, h2, Matrix.one_kronecker_one]
    calc rA * rB
        = Fintype.card (Fin rA × Fin rB) := by simp
      _ = (1 : Matrix (Fin rA × Fin rB) (Fin rA × Fin rB) K).rank :=
          Matrix.rank_one.symm
      _ = ((LA ⊗ₖ LB) * (A ⊗ₖ B) * (RA ⊗ₖ RB)).rank := by rw [hid]
      _ ≤ ((LA ⊗ₖ LB) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- Matrix rank is additive on block-diagonal matrices `fromBlocks A 0 0 B` over any field. -/
theorem rank_fromBlocks_zero {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  obtain ⟨rA, hrA, VA, CA, LA, RA, hA, hLA, hCA⟩ := exists_rank_factorization A
  obtain ⟨rB, hrB, VB, CB, LB, RB, hB, hLB, hCB⟩ := exists_rank_factorization B
  rw [← hrA, ← hrB]
  apply le_antisymm
  · have hfac : Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks VA 0 0 VB * Matrix.fromBlocks CA 0 0 CB := by
      rw [hA, hB, Matrix.fromBlocks_multiply]
      simp
    calc (Matrix.fromBlocks A 0 0 B).rank
        = (Matrix.fromBlocks VA 0 0 VB * Matrix.fromBlocks CA 0 0 CB).rank := by rw [hfac]
      _ ≤ (Matrix.fromBlocks VA 0 0 VB).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin rA ⊕ Fin rB) := Matrix.rank_le_card_width _
      _ = rA + rB := by simp
  · have hid : Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks RA 0 0 RB =
        (1 : Matrix (Fin rA ⊕ Fin rB) (Fin rA ⊕ Fin rB) K) := by
      rw [hA, hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h1 : LA * (VA * CA) * RA = 1 := by
        calc LA * (VA * CA) * RA = (LA * VA) * (CA * RA) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLA, hCA, mul_one]
      have h2 : LB * (VB * CB) * RB = 1 := by
        calc LB * (VB * CB) * RB = (LB * VB) * (CB * RB) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLB, hCB, mul_one]
      simp [h1, h2, Matrix.fromBlocks_one]
    calc rA + rB
        = Fintype.card (Fin rA ⊕ Fin rB) := by simp
      _ = (1 : Matrix (Fin rA ⊕ Fin rB) (Fin rA ⊕ Fin rB) K).rank :=
          Matrix.rank_one.symm
      _ = (Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B *
            Matrix.fromBlocks RA 0 0 RB).rank := by rw [hid]
      _ ≤ (Matrix.fromBlocks LA 0 0 LB * Matrix.fromBlocks A 0 0 B).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.fromBlocks A 0 0 B).rank := Matrix.rank_mul_le_right _ _

end MatrixRankHelpers

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- Multi-indices restricted to a subset of parties `S : Finset J`. -/
abbrev CutIndex (S : Finset J) (d : J → ℕ) := ∀ j : S, Fin (d j.1)

/-- Complement of a party cut `C` in `Finset J`. -/
abbrev complCut (C : Finset J) : Finset J := Cᶜ

/-- Combine row multi-index `r` on `C` and column multi-index `c` on `complCut C` into a global
party multi-index. -/
def mergeCutIndex (C : Finset J) {d : J → ℕ}
    (r : CutIndex C d) (c : CutIndex (complCut C) d) (j : J) : Fin (d j) :=
  if h : j ∈ C then r ⟨j, h⟩ else c ⟨j, Finset.mem_compl.mpr h⟩

/-- Canonical bijection between split `(C, Cᶜ)` multi-indices and global multi-indices. -/
def cutEquiv (C : Finset J) (d : J → ℕ) :
    (CutIndex C d × CutIndex (complCut C) d) ≃ (∀ j : J, Fin (d j)) where
  toFun p := mergeCutIndex C p.1 p.2
  invFun α := (fun j => α j.1, fun j => α j.1)
  left_inv := fun ⟨r, c⟩ => by
    ext ⟨j, hj⟩
    · simp [mergeCutIndex, hj]
    · have hj' : j ∉ C := Finset.mem_compl.mp hj
      simp [mergeCutIndex, hj']
  right_inv α := by
    funext j
    by_cases hj : j ∈ C <;> simp [mergeCutIndex, hj]

/-- Bipartite entanglement-cut flattening matrix of `T` across `(C, Cᶜ)`. -/
def flatteningMatrix (C : Finset J) (T : PartyTensor K J) :
    Matrix (CutIndex C T.dim) (CutIndex (complCut C) T.dim) K :=
  fun r c => T.coeff (mergeCutIndex C r c)

/-- Entanglement-cut rank `rank(flatteningMatrix C T)` cast to `ℝ`. -/
noncomputable def flatteningRank (C : Finset J) (T : PartyTensor K J) : ℝ :=
  ((flatteningMatrix C T).rank : ℝ)

private def cutTensorEquiv (S : Finset J) (d₁ d₂ : J → ℕ) :
    (CutIndex S d₁ × CutIndex S d₂) ≃ CutIndex S (fun j => d₁ j * d₂ j) where
  toFun p j := finProdFinEquiv (p.1 j, p.2 j)
  invFun r := (fun j => (finProdFinEquiv.symm (r j)).1, fun j => (finProdFinEquiv.symm (r j)).2)
  left_inv := fun ⟨r₁, r₂⟩ => by ext j <;> simp
  right_inv r := by
    funext j
    exact finProdFinEquiv.apply_symm_apply (r j)

theorem flatteningRank_zero {C : Finset J} (hC : C.Nonempty) :
    flatteningRank (K := K) C PartyTensor.zero = 0 := by
  obtain ⟨j₀, hj₀⟩ := hC
  have hempty : IsEmpty (CutIndex C (PartyTensor.zero (K := K) (J := J)).dim) :=
    ⟨fun r => Fin.elim0 (r ⟨j₀, hj₀⟩)⟩
  have hle : (flatteningMatrix C (PartyTensor.zero (K := K) (J := J))).rank ≤ 0 := by
    calc (flatteningMatrix C (PartyTensor.zero (K := K) (J := J))).rank
        ≤ Fintype.card (CutIndex C (PartyTensor.zero (K := K) (J := J)).dim) :=
          Matrix.rank_le_card_height _
      _ = 0 := Fintype.card_eq_zero
  have hr0 : (flatteningMatrix C (PartyTensor.zero (K := K) (J := J))).rank = 0 :=
    Nat.eq_zero_of_le_zero hle
  simp [flatteningRank, hr0]

theorem flatteningRank_one (C : Finset J) :
    flatteningRank (K := K) C PartyTensor.one = 1 := by
  let eR : CutIndex C (PartyTensor.one (K := K) (J := J)).dim ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun r => funext fun j => Fin.ext (by
        have h : (r j).1 < 1 := (r j).2
        exact Nat.lt_one_iff.mp h |>.symm)
      right_inv := fun ⟨⟩ => rfl }
  let eC : CutIndex (complCut C) (PartyTensor.one (K := K) (J := J)).dim ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun c => funext fun j => Fin.ext (by
        have h : (c j).1 < 1 := (c j).2
        exact Nat.lt_one_iff.mp h |>.symm)
      right_inv := fun ⟨⟩ => rfl }
  have hre : Matrix.reindex eR eC (flatteningMatrix C (PartyTensor.one (K := K) (J := J))) =
      (1 : Matrix Unit Unit K) := by
    ext ⟨⟩ ⟨⟩
    rfl
  have hr : (flatteningMatrix C (PartyTensor.one (K := K) (J := J))).rank = 1 := by
    calc (flatteningMatrix C (PartyTensor.one (K := K) (J := J))).rank
        = (Matrix.reindex eR eC (flatteningMatrix C (PartyTensor.one (K := K) (J := J)))).rank :=
          (Matrix.rank_reindex eR eC _).symm
      _ = (1 : Matrix Unit Unit K).rank := by rw [hre]
      _ = 1 := by rw [Matrix.rank_one, Fintype.card_unit]
  simp [flatteningRank, hr]

theorem flatteningRank_mono (C : Finset J) {X Y : PartyTensor K J}
    (hXY : PartyTensor.Restricts X Y) :
    flatteningRank C X ≤ flatteningRank C Y := by
  obtain ⟨L, hL⟩ := hXY
  let LC : Matrix (CutIndex C X.dim) (CutIndex C Y.dim) K :=
    fun rX rY => ∏ j : C, L j.1 (rX j) (rY j)
  let LCc : Matrix (CutIndex (complCut C) X.dim) (CutIndex (complCut C) Y.dim) K :=
    fun cX cY => ∏ j : complCut C, L j.1 (cX j) (cY j)
  have hfac : flatteningMatrix C X = LC * flatteningMatrix C Y * LCcᵀ := by
    ext rX cX
    simp only [flatteningMatrix, hL (mergeCutIndex C rX cX), Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [← (cutEquiv C Y.dim).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cY _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun rY _ => ?_
    have hsplit : (∏ j : J, L j (mergeCutIndex C rX cX j) (cutEquiv C Y.dim (rY, cY) j)) =
        LC rX rY * LCc cX cY := by
      have hpart := (Finset.prod_compl_mul_prod C
        (fun j => L j (mergeCutIndex C rX cX j) (cutEquiv C Y.dim (rY, cY) j))).symm
      rw [mul_comm] at hpart
      rw [hpart]
      congr 1
      · rw [← Finset.prod_coe_sort C]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
        simp [cutEquiv, mergeCutIndex, hj]
      · rw [← Finset.prod_coe_sort (complCut C)]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        simp [cutEquiv, mergeCutIndex, hj']
    rw [hsplit]
    simp only [cutEquiv, Equiv.coe_fn_mk]
    ring
  have hr : (flatteningMatrix C X).rank ≤ (flatteningMatrix C Y).rank := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact Nat.cast_le.mpr hr

theorem flatteningRank_tensorProd (C : Finset J) (X Y : PartyTensor K J) :
    flatteningRank C (PartyTensor.tensorProd X Y) =
      flatteningRank C X * flatteningRank C Y := by
  let eR := cutTensorEquiv C X.dim Y.dim
  let eC := cutTensorEquiv (complCut C) X.dim Y.dim
  have hre : Matrix.reindex eR.symm eC.symm (flatteningMatrix C (PartyTensor.tensorProd X Y)) =
      flatteningMatrix C X ⊗ₖ flatteningMatrix C Y := by
    ext ⟨rX, rY⟩ ⟨cX, cY⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      flatteningMatrix, PartyTensor.tensorProd, Matrix.kroneckerMap_apply]
    congr 1
    · congr 1
      funext j
      by_cases hj : j ∈ C
      · simp [mergeCutIndex, hj, eR, cutTensorEquiv]
      · simp [mergeCutIndex, hj, eC, cutTensorEquiv]
    · congr 1
      funext j
      by_cases hj : j ∈ C
      · simp [mergeCutIndex, hj, eR, cutTensorEquiv]
      · simp [mergeCutIndex, hj, eC, cutTensorEquiv]
  have hr : (flatteningMatrix C (PartyTensor.tensorProd X Y)).rank =
      (flatteningMatrix C X).rank * (flatteningMatrix C Y).rank := by
    calc (flatteningMatrix C (PartyTensor.tensorProd X Y)).rank
        = (Matrix.reindex eR.symm eC.symm
            (flatteningMatrix C (PartyTensor.tensorProd X Y))).rank :=
          (Matrix.rank_reindex eR.symm eC.symm _).symm
      _ = (flatteningMatrix C X ⊗ₖ flatteningMatrix C Y).rank := by rw [hre]
      _ = (flatteningMatrix C X).rank * (flatteningMatrix C Y).rank := rank_kronecker _ _
  simp [flatteningRank, hr]

private def cutAllLeft {S : Finset J} {d₁ d₂ : J → ℕ}
    (r : CutIndex S (fun j => d₁ j + d₂ j)) : Prop :=
  ∀ j : S, (r j).1 < d₁ j.1

private def cutAllRight {S : Finset J} {d₁ d₂ : J → ℕ}
    (r : CutIndex S (fun j => d₁ j + d₂ j)) : Prop :=
  ∀ j : S, d₁ j.1 ≤ (r j).1

private def cutMixed {S : Finset J} {d₁ d₂ : J → ℕ}
    (r : CutIndex S (fun j => d₁ j + d₂ j)) : Prop :=
  ¬ cutAllLeft r ∧ ¬ cutAllRight r

private noncomputable def cutDirectSumEquiv {S : Finset J} (hS : S.Nonempty) (d₁ d₂ : J → ℕ) :
    ((CutIndex S d₁ ⊕ CutIndex S d₂) ⊕ {r : CutIndex S (fun j => d₁ j + d₂ j) // cutMixed r}) ≃
      CutIndex S (fun j => d₁ j + d₂ j) := by
  classical
  have hdisj : ∀ r : CutIndex S (fun j => d₁ j + d₂ j), ¬ (cutAllLeft r ∧ cutAllRight r) := by
    rintro r ⟨hL, hR⟩
    obtain ⟨j₀, hj₀⟩ := hS
    exact Nat.not_lt_of_ge (hR ⟨j₀, hj₀⟩) (hL ⟨j₀, hj₀⟩)
  refine
    { toFun := fun s =>
        match s with
        | Sum.inl (Sum.inl r₁) => fun j => ⟨(r₁ j).1, Nat.lt_add_right _ (r₁ j).2⟩
        | Sum.inl (Sum.inr r₂) => fun j => ⟨d₁ j.1 + (r₂ j).1, Nat.add_lt_add_left (r₂ j).2 _⟩
        | Sum.inr rm => rm.1
      invFun := fun r =>
        if hL : cutAllLeft r then
          Sum.inl (Sum.inl (fun j => ⟨(r j).1, hL j⟩))
        else if hR : cutAllRight r then
          Sum.inl (Sum.inr (fun j =>
            ⟨(r j).1 - d₁ j.1, Nat.sub_lt_left_of_lt_add (hR j) (r j).2⟩))
        else
          Sum.inr ⟨r, ⟨hL, hR⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ((r₁ | r₂) | ⟨rm, hrm⟩)
    · have hL : cutAllLeft (d₁ := d₁) (d₂ := d₂)
          (fun j : S => ⟨(r₁ j).1, Nat.lt_add_right _ (r₁ j).2⟩) := fun j => (r₁ j).2
      simp [hL]
    · have hR : cutAllRight (d₁ := d₁) (d₂ := d₂)
          (fun j : S => ⟨d₁ j.1 + (r₂ j).1, Nat.add_lt_add_left (r₂ j).2 _⟩) :=
        fun j => Nat.le_add_right _ _
      have hnL : ¬ cutAllLeft (d₁ := d₁) (d₂ := d₂)
          (fun j : S => ⟨d₁ j.1 + (r₂ j).1, Nat.add_lt_add_left (r₂ j).2 _⟩) :=
        fun hL => hdisj _ ⟨hL, hR⟩
      simp [hnL, hR]
    · simp [hrm.1, hrm.2]
  · intro r
    by_cases hL : cutAllLeft r
    · simp [hL]
    · by_cases hR : cutAllRight r
      · simp only [hL, hR, ↓reduceDIte]
        funext j
        ext
        exact Nat.add_sub_of_le (hR j)
      · simp [hL, hR]

theorem flatteningRank_directSum {C : Finset J} (hC : C.Nonempty) (hCc : Cᶜ.Nonempty)
    (X Y : PartyTensor K J) :
    flatteningRank C (PartyTensor.directSum X Y) =
      flatteningRank C X + flatteningRank C Y := by
  classical
  let dSum : J → ℕ := fun j => X.dim j + Y.dim j
  let eR := cutDirectSumEquiv hC X.dim Y.dim
  let eC := cutDirectSumEquiv (S := complCut C) hCc X.dim Y.dim
  let zeroMixed : Matrix
      {r : CutIndex C dSum // cutMixed r}
      {c : CutIndex (complCut C) dSum // cutMixed c} K := 0
  have hre : Matrix.reindex eR.symm eC.symm (flatteningMatrix C (PartyTensor.directSum X Y)) =
      Matrix.fromBlocks (Matrix.fromBlocks (flatteningMatrix C X) 0 0 (flatteningMatrix C Y))
        0 0 zeroMixed := by
    obtain ⟨jC, hjC⟩ := id hC
    obtain ⟨jCc, hjCc⟩ := id hCc
    have hjCc' : jCc ∉ C := Finset.mem_compl.mp hjCc
    ext row col
    rcases row with ((rX | rY) | ⟨rM, hrM⟩) <;> rcases col with ((cX | cY) | ⟨cM, hcM⟩)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, flatteningMatrix, PartyTensor.directSum]
      change (if gL : ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inl cX))) j).1 < X.dim j then _ else 0) +
        (if gR : ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inl cX))) j).1 then _ else 0) =
        X.coeff (mergeCutIndex C rX cX)
      have hL : ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inl cX))) j).1 < X.dim j := by
        intro j
        by_cases hj : j ∈ C <;> simp [mergeCutIndex, hj, eR, eC, cutDirectSumEquiv]
      have hnR : ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inl cX))) j).1 :=
        fun hR => Nat.not_lt_of_ge (hR jC) (hL jC)
      split_ifs
      rw [add_zero]
      congr 1
      funext j
      by_cases hj : j ∈ C <;> simp [mergeCutIndex, hj, eR, eC, cutDirectSumEquiv]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inr cY))) j).1 < X.dim j := by
        intro hL
        have hge : X.dim jCc ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
            (eC (Sum.inl (Sum.inr cY))) jCc).1 := by
          simp [mergeCutIndex, hjCc', eC, cutDirectSumEquiv]
        exact Nat.not_lt_of_ge hge (hL jCc)
      have hnR : ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inl (Sum.inr cY))) j).1 := by
        intro hR
        have hlt : (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
            (eC (Sum.inl (Sum.inr cY))) jC).1 < X.dim jC := by
          simp [mergeCutIndex, hjC, eR, cutDirectSumEquiv]
        exact Nat.not_lt_of_ge (hR jC) hlt
      split_ifs
      simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inr ⟨cM, hcM⟩)) j).1 < X.dim j := by
        intro hL
        apply hcM.1
        intro ⟨j, hj⟩
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        simpa [mergeCutIndex, hj', eC, cutDirectSumEquiv] using hL j
      have hnR : ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inl rX)))
          (eC (Sum.inr ⟨cM, hcM⟩)) j).1 := by
        intro hR
        apply hcM.2
        intro ⟨j, hj⟩
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        simpa [mergeCutIndex, hj', eC, cutDirectSumEquiv] using hR j
      split_ifs
      simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inl (Sum.inl cX))) j).1 < X.dim j := by
        intro hL
        have hge : X.dim jC ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
            (eC (Sum.inl (Sum.inl cX))) jC).1 := by
          simp [mergeCutIndex, hjC, eR, cutDirectSumEquiv]
        exact Nat.not_lt_of_ge hge (hL jC)
      have hnR : ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inl (Sum.inl cX))) j).1 := by
        intro hR
        have hlt : (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
            (eC (Sum.inl (Sum.inl cX))) jCc).1 < X.dim jCc := by
          simp [mergeCutIndex, hjCc', eC, cutDirectSumEquiv]
        exact Nat.not_lt_of_ge (hR jCc) hlt
      split_ifs
      simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inl (Sum.inr cY))) j).1 < X.dim j := by
        intro hL
        have hge : X.dim jC ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
            (eC (Sum.inl (Sum.inr cY))) jC).1 := by
          simp [mergeCutIndex, hjC, eR, cutDirectSumEquiv]
        exact Nat.not_lt_of_ge hge (hL jC)
      have hR : ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inl (Sum.inr cY))) j).1 := by
        intro j
        by_cases hj : j ∈ C <;> simp [mergeCutIndex, hj, eR, eC, cutDirectSumEquiv]
      split_ifs
      rw [zero_add]
      congr 1
      funext j
      ext
      by_cases hj : j ∈ C <;> simp [mergeCutIndex, hj, eR, eC, cutDirectSumEquiv]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inr ⟨cM, hcM⟩)) j).1 < X.dim j := by
        intro hL
        apply hcM.1
        intro ⟨j, hj⟩
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        simpa [mergeCutIndex, hj', eC, cutDirectSumEquiv] using hL j
      have hnR : ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inl (Sum.inr rY)))
          (eC (Sum.inr ⟨cM, hcM⟩)) j).1 := by
        intro hR
        apply hcM.2
        intro ⟨j, hj⟩
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        simpa [mergeCutIndex, hj', eC, cutDirectSumEquiv] using hR j
      split_ifs
      simp
    all_goals
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, zeroMixed, Matrix.zero_apply,
        flatteningMatrix, PartyTensor.directSum]
      have hnL : ∀ c : CutIndex (complCut C) dSum,
          ¬ ∀ j : J, (mergeCutIndex C (eR (Sum.inr ⟨rM, hrM⟩)) c j).1 < X.dim j := by
        intro c hL
        apply hrM.1
        intro ⟨j, hj⟩
        simpa [mergeCutIndex, hj, eR, cutDirectSumEquiv] using hL j
      have hnR : ∀ c : CutIndex (complCut C) dSum,
          ¬ ∀ j : J, X.dim j ≤ (mergeCutIndex C (eR (Sum.inr ⟨rM, hrM⟩)) c j).1 := by
        intro c hR
        apply hrM.2
        intro ⟨j, hj⟩
        simpa [mergeCutIndex, hj, eR, cutDirectSumEquiv] using hR j
      split_ifs <;>
        first
        | exact absurd ‹_› (hnL _)
        | exact absurd ‹_› (hnR _)
        | simp
  have hzero_rank : zeroMixed.rank = 0 := Matrix.rank_zero
  have hr : (flatteningMatrix C (PartyTensor.directSum X Y)).rank =
      (flatteningMatrix C X).rank + (flatteningMatrix C Y).rank := by
    calc (flatteningMatrix C (PartyTensor.directSum X Y)).rank
        = (Matrix.reindex eR.symm eC.symm
            (flatteningMatrix C (PartyTensor.directSum X Y))).rank :=
          (Matrix.rank_reindex eR.symm eC.symm _).symm
      _ = (Matrix.fromBlocks
            (Matrix.fromBlocks (flatteningMatrix C X) 0 0 (flatteningMatrix C Y))
              0 0 zeroMixed).rank := by
          rw [hre]
      _ = (flatteningMatrix C X).rank + (flatteningMatrix C Y).rank := by
          rw [rank_fromBlocks_zero, rank_fromBlocks_zero, hzero_rank, add_zero]
  simp [flatteningRank, hr]

theorem flatteningRank_univ_diag {C : Finset J} (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) (r : ℕ) :
    flatteningRank (K := K) C (PartyTensor.sharedRecord Finset.univ r) = r := by
  classical
  let d := (PartyTensor.sharedRecord (K := K) (Finset.univ : Finset J) r).dim
  have hd : ∀ j : J, d j = r := fun _ => by simp [d, PartyTensor.sharedRecord]
  let V : Matrix (CutIndex C d) (Fin r) K :=
    fun row s => if ∀ j : C, (row j).1 = s.1 then 1 else 0
  let W : Matrix (Fin r) (CutIndex (complCut C) d) K :=
    fun s col => if ∀ j : complCut C, (col j).1 = s.1 then 1 else 0
  have hVW : flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r) = V * W := by
    ext row col
    rw [Matrix.mul_apply, flatteningMatrix, PartyTensor.sharedRecord_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : ∀ j : C, (row j).1 = s.1
    · by_cases h2 : ∀ j : complCut C, (col j).1 = s.1
      · have hall : ∀ j : J, (mergeCutIndex C row col j).1 = s.1 := by
          intro j
          by_cases hj : j ∈ C
          · simpa [mergeCutIndex, hj] using h1 ⟨j, hj⟩
          · simpa [mergeCutIndex, hj] using h2 ⟨j, Finset.mem_compl.mpr hj⟩
        have hprod : (∏ j : J,
            if _ : j ∈ (Finset.univ : Finset J) then
              (if (mergeCutIndex C row col j).1 = s.1 then (1 : K) else 0) else 1) = 1 :=
          Finset.prod_eq_one fun j _ => by simp [hall j]
        rw [hprod]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
      · push Not at h2
        obtain ⟨⟨j, hj⟩, hne⟩ := h2
        have hj' : j ∉ C := Finset.mem_compl.mp hj
        have h0 : (∏ j' : J,
            if _ : j' ∈ (Finset.univ : Finset J) then
              (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hj', hne])
        have hn2 : ¬ ∀ j : complCut C, (col j).1 = s.1 := fun hall => hne (hall ⟨j, hj⟩)
        rw [h0]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
    · have hn1 : ¬ ∀ j : C, (row j).1 = s.1 := h1
      push Not at h1
      obtain ⟨⟨j, hj⟩, hne⟩ := h1
      have h0 : (∏ j' : J,
          if _ : j' ∈ (Finset.univ : Finset J) then
            (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hj, hne])
      rw [h0]
      dsimp only [V, W]
      split_ifs <;> first | tauto | simp
  let rowConst : Fin r → CutIndex C d := fun s j => ⟨s.1, by rw [hd]; exact s.2⟩
  let colConst : Fin r → CutIndex (complCut C) d := fun s j => ⟨s.1, by rw [hd]; exact s.2⟩
  let L : Matrix (Fin r) (CutIndex C d) K := fun s row => if row = rowConst s then 1 else 0
  let R : Matrix (CutIndex (complCut C) d) (Fin r) K :=
    fun col s => if col = colConst s then 1 else 0
  have hLV : L * V = 1 := by
    obtain ⟨j₀, hj₀⟩ := hC
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (rowConst s₁)]
    · simp only [L, V, ↓reduceIte, one_mul, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp [rowConst]
      · have hn : ¬ ∀ j : C, (rowConst s₁ j).1 = s₂.1 := fun hall =>
          hs (Fin.ext (hall ⟨j₀, hj₀⟩))
        split_ifs
        rfl
    · intro row _ hne
      simp [L, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hWR : W * R = 1 := by
    obtain ⟨j₀, hj₀⟩ := hCc
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (colConst s₂)]
    · simp only [W, R, ↓reduceIte, mul_one, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp [colConst]
      · have hn : ¬ ∀ j : complCut C, (colConst s₂ j).1 = s₁.1 := fun hall =>
          hs (Fin.ext (hall ⟨j₀, hj₀⟩).symm)
        split_ifs
        rfl
    · intro col _ hne
      simp [R, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hr : (flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r)).rank = r := by
    apply le_antisymm
    · calc (flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r)).rank
          = (V * W).rank := by rw [hVW]
        _ ≤ V.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
        _ = r := Fintype.card_fin r
    · have hid : L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r) * R = 1 := by
        rw [hVW]
        calc L * (V * W) * R = (L * V) * (W * R) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLV, hWR, mul_one]
      calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
        _ = (1 : Matrix (Fin r) (Fin r) K).rank := Matrix.rank_one.symm
        _ = (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r) * R).rank := by
            rw [hid]
        _ ≤ (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r)).rank :=
            Matrix.rank_mul_le_left _ _
        _ ≤ (flatteningMatrix C (PartyTensor.sharedRecord (K := K) Finset.univ r)).rank :=
            Matrix.rank_mul_le_right _ _
  simp [flatteningRank, hr]

/-- **Non-vacuity of `SpectralPoint`**: for every nontrivial bipartition `(C, Cᶜ)` (`C.Nonempty`
and `Cᶜ.Nonempty`), the entanglement-cut matrix rank `flatteningRank C` is a point of Strassen's
asymptotic spectrum `SpectralPoint K J`. -/
noncomputable def flatteningSpectralPoint (C : Finset J)
    (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) : SpectralPoint K J where
  toFun := flatteningRank C
  nonneg _ := Nat.cast_nonneg _
  map_zero := flatteningRank_zero hC
  map_one := flatteningRank_one C
  mono := flatteningRank_mono C
  map_tensorProd := flatteningRank_tensorProd C
  map_directSum := flatteningRank_directSum hC hCc
  map_univ_diag := flatteningRank_univ_diag hC hCc

theorem flatteningRank_isSpectralPoint {C : Finset J}
    (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    ∃ F : SpectralPoint K J, ∀ T, F T = flatteningRank C T :=
  ⟨flatteningSpectralPoint C hC hCc, fun _ => rfl⟩

/-- When a cut `C` separates endpoints `a ∈ C` and `b ∉ C`, the $q$-level wire `wire a b q` has
entanglement-cut rank `q`. -/
theorem flatteningRank_wire_of_sep_left {C : Finset J} {a b : J}
    (ha : a ∈ C) (hb : b ∉ C) (q : ℕ) :
    flatteningRank (K := K) C (PartyTensor.wire a b q) = q := by
  classical
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hbc : b ∈ complCut C := Finset.mem_compl.mpr hb
  let d := (PartyTensor.wire (K := K) a b q).dim
  have hda : d a = q := by simp [d, PartyTensor.wire, PartyTensor.sharedRecord]
  have hdb : d b = q := by simp [d, PartyTensor.wire, PartyTensor.sharedRecord]
  have hdoff : ∀ j : J, j ≠ a → j ≠ b → d j = 1 := fun j hja hjb => by
    simp [d, PartyTensor.wire, PartyTensor.sharedRecord, hja, hjb]
  let V : Matrix (CutIndex C d) (Fin q) K :=
    fun row s => if (row ⟨a, ha⟩).1 = s.1 then 1 else 0
  let W : Matrix (Fin q) (CutIndex (complCut C) d) K :=
    fun s col => if (col ⟨b, hbc⟩).1 = s.1 then 1 else 0
  have hVW : flatteningMatrix C (PartyTensor.wire (K := K) a b q) = V * W := by
    ext row col
    rw [Matrix.mul_apply]
    unfold flatteningMatrix
    rw [PartyTensor.sharedRecord_coeff_eq_ite (by simp)]
    have hpair : (∀ j₁ ∈ ({a, b} : Finset J), ∀ j₂ ∈ ({a, b} : Finset J),
        (mergeCutIndex C row col j₁).1 = (mergeCutIndex C row col j₂).1) ↔
        (row ⟨a, ha⟩).1 = (col ⟨b, hbc⟩).1 := by
      constructor
      · intro hall
        have h := hall a (by simp) b (by simp)
        simpa [mergeCutIndex, ha, hb] using h
      · intro heq j₁ hj₁ j₂ hj₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
        rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
        · rfl
        · simpa [mergeCutIndex, ha, hb] using heq
        · simpa [mergeCutIndex, ha, hb] using heq.symm
        · rfl
    simp only [hpair]
    by_cases heq : (row ⟨a, ha⟩).1 = (col ⟨b, hbc⟩).1
    · simp only [heq, ↓reduceIte]
      have hcol_lt : (col ⟨b, hbc⟩).1 < q := by
        have hlt : (col ⟨b, hbc⟩).1 < d b := (col ⟨b, hbc⟩).2
        rwa [hdb] at hlt
      let s₀ : Fin q := ⟨(col ⟨b, hbc⟩).1, hcol_lt⟩
      rw [Finset.sum_eq_single s₀]
      · simp [V, W, s₀, heq]
      · intro s _ hs
        have hne : (col ⟨b, hbc⟩).1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
        simp [W, hne]
      · intro habs; exact absurd (Finset.mem_univ s₀) habs
    · simp only [heq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : (row ⟨a, ha⟩).1 = s.1
      · have h2 : (col ⟨b, hbc⟩).1 ≠ s.1 := fun h2 => heq (h1.trans h2.symm)
        simp [V, W, h1, h2]
      · simp [V, h1]
  let rowPick : Fin q → CutIndex C d := fun s j =>
    if hj : j.1 = a then ⟨s.1, by rw [hj, hda]; exact s.2⟩
    else ⟨0, by
      have hjne_b : j.1 ≠ b := fun h => hb (h ▸ j.2)
      rw [hdoff j.1 hj hjne_b]
      exact Nat.zero_lt_one⟩
  let colPick : Fin q → CutIndex (complCut C) d := fun s j =>
    if hj : j.1 = b then ⟨s.1, by rw [hj, hdb]; exact s.2⟩
    else ⟨0, by
      have hjne_a : j.1 ≠ a := fun h => Finset.mem_compl.mp j.2 (h ▸ ha)
      rw [hdoff j.1 hjne_a hj]
      exact Nat.zero_lt_one⟩
  let L : Matrix (Fin q) (CutIndex C d) K := fun s row => if row = rowPick s then 1 else 0
  let R : Matrix (CutIndex (complCut C) d) (Fin q) K :=
    fun col s => if col = colPick s then 1 else 0
  have hLV : L * V = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (rowPick s₁)]
    · simp [L, V, rowPick, Matrix.one_apply, Fin.ext_iff]
    · intro row _ hne
      simp [L, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hWR : W * R = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (colPick s₂)]
    · simp [W, R, colPick, Matrix.one_apply, Fin.ext_iff, eq_comm]
    · intro col _ hne
      simp [R, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hr : (flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank = q := by
    apply le_antisymm
    · calc (flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank
          = (V * W).rank := by rw [hVW]
        _ ≤ V.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin q) := Matrix.rank_le_card_width _
        _ = q := Fintype.card_fin q
    · have hid : L * flatteningMatrix C (PartyTensor.wire (K := K) a b q) * R = 1 := by
        rw [hVW]
        calc L * (V * W) * R = (L * V) * (W * R) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLV, hWR, mul_one]
      calc q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
        _ = (1 : Matrix (Fin q) (Fin q) K).rank := Matrix.rank_one.symm
        _ = (L * flatteningMatrix C (PartyTensor.wire (K := K) a b q) * R).rank := by rw [hid]
        _ ≤ (L * flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank :=
            Matrix.rank_mul_le_left _ _
        _ ≤ (flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank :=
            Matrix.rank_mul_le_right _ _
  simp [flatteningRank, hr]

theorem flatteningRank_wire_of_sep_right {C : Finset J} {a b : J}
    (ha : a ∉ C) (hb : b ∈ C) (q : ℕ) :
    flatteningRank (K := K) C (PartyTensor.wire a b q) = q := by
  rw [PartyTensor.wire_comm]
  exact flatteningRank_wire_of_sep_left hb ha q

/-- When a nontrivial cut `(C, Cᶜ)` does not separate `a` and `b`, the $q$-level wire ($q \ge 1$)
has entanglement-cut rank `1`. -/
theorem flatteningRank_wire_of_unsep {C : Finset J} (_ : C.Nonempty) (_ : Cᶜ.Nonempty)
    {a b : J} (hunsep : (a ∈ C ∧ b ∈ C) ∨ (a ∉ C ∧ b ∉ C)) {q : ℕ} (hq : 1 ≤ q) :
    flatteningRank (K := K) C (PartyTensor.wire a b q) = 1 := by
  have hge : (1 : ℝ) ≤ flatteningRank (K := K) C (PartyTensor.wire a b q) := by
    rw [← flatteningRank_one (K := K) C]
    exact flatteningRank_mono C
      (PartyTensor.restricts_one_sharedRecord (by simp) hq)
  apply le_antisymm _ hge
  rcases hunsep with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hdim : ∀ j : complCut C, (PartyTensor.wire (K := K) a b q).dim j.1 = 1 := by
      rintro ⟨j, hj⟩
      have hj' : j ∉ C := Finset.mem_compl.mp hj
      have hja : j ≠ a := fun h => hj' (h ▸ ha)
      have hjb : j ≠ b := fun h => hj' (h ▸ hb)
      simp [PartyTensor.wire, PartyTensor.sharedRecord, hja, hjb]
    have hcard : Fintype.card (CutIndex (complCut C) (PartyTensor.wire (K := K) a b q).dim) = 1 := by
      rw [Fintype.card_pi]
      exact Finset.prod_eq_one fun j _ => by rw [Fintype.card_fin, hdim j]
    have hle : (flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank ≤ 1 :=
      (Matrix.rank_le_card_width _).trans hcard.le
    unfold flatteningRank
    exact_mod_cast hle
  · have hdim : ∀ j : C, (PartyTensor.wire (K := K) a b q).dim j.1 = 1 := by
      rintro ⟨j, hj⟩
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      have hjb : j ≠ b := fun h => hb (h ▸ hj)
      simp [PartyTensor.wire, PartyTensor.sharedRecord, hja, hjb]
    have hcard : Fintype.card (CutIndex C (PartyTensor.wire (K := K) a b q).dim) = 1 := by
      rw [Fintype.card_pi]
      exact Finset.prod_eq_one fun j _ => by rw [Fintype.card_fin, hdim j]
    have hle : (flatteningMatrix C (PartyTensor.wire (K := K) a b q)).rank ≤ 1 :=
      (Matrix.rank_le_card_height _).trans hcard.le
    unfold flatteningRank
    exact_mod_cast hle

end FlatteningRank

/-! ### §1.1 Four-Site Square Counterexample to Entanglement-Cut Averaging -/

section SquareCounterexample

/-- Four corners of the unit square $\{0, 1\} \times \{0, 1\}$. -/
abbrev SquareSite := Fin 2 × Fin 2

/-- Vertical midline cut separating $x_1 = 0$ from $x_1 = 1$. -/
def vertCut : Finset SquareSite := Finset.univ.filter fun p => p.1 = 0

/-- Horizontal midline cut separating $x_2 = 0$ from $x_2 = 1$. -/
def horizCut : Finset SquareSite := Finset.univ.filter fun p => p.2 = 0

lemma vertCut_nonempty : vertCut.Nonempty := ⟨(0, 0), by simp [vertCut]⟩
lemma vertCut_compl_nonempty : vertCutᶜ.Nonempty := ⟨(1, 0), by simp [vertCut]⟩
lemma horizCut_nonempty : horizCut.Nonempty := ⟨(0, 0), by simp [horizCut]⟩
lemma horizCut_compl_nonempty : horizCutᶜ.Nonempty := ⟨(0, 1), by simp [horizCut]⟩

/-- Two-cut wire entanglement distance averaging the log-ranks across `vertCut` and `horizCut`. -/
noncomputable def twoCutDist (K : Type*) [Field K] (p q : SquareSite) : ℝ :=
  (Real.logb 2 (flatteningRank vertCut (PartyTensor.wire (K := K) p q 2)) +
    Real.logb 2 (flatteningRank horizCut (PartyTensor.wire (K := K) p q 2))) / 2

/-- **OpenAI §1.1 Counterexample (Part 1 — Failure of Direct-Sum Branch Additivity)**:
for a horizontal wire $U = E_{(0,0),(1,0)}(2)$ and a vertical wire $V = E_{(0,0),(0,1)}(2)$ on the
four corners of a square, the geometric mean $\sqrt{\operatorname{rank}_{C_v}(T)
\operatorname{rank}_{C_h}(T)}$ sums to $\sqrt{2} + \sqrt{2} = 2\sqrt{2}$ on $U$ and $V$
individually, but equals $\sqrt{3 \cdot 3} = 3 \neq 2\sqrt{2}$ on their Strassen direct sum
`directSum U V`. -/
theorem cut_geomMean_not_additive (K : Type*) [Field K] :
    let U := PartyTensor.wire (K := K) ((0 : Fin 2), (0 : Fin 2)) (1, 0) 2
    let V := PartyTensor.wire (K := K) ((0 : Fin 2), (0 : Fin 2)) (0, 1) 2
    Real.sqrt (flatteningRank vertCut U * flatteningRank horizCut U) +
        Real.sqrt (flatteningRank vertCut V * flatteningRank horizCut V) = 2 * Real.sqrt 2 ∧
      Real.sqrt (flatteningRank vertCut (PartyTensor.directSum U V) *
        flatteningRank horizCut (PartyTensor.directSum U V)) = 3 ∧
      Real.sqrt (flatteningRank vertCut (PartyTensor.directSum U V) *
        flatteningRank horizCut (PartyTensor.directSum U V)) ≠
        Real.sqrt (flatteningRank vertCut U * flatteningRank horizCut U) +
          Real.sqrt (flatteningRank vertCut V * flatteningRank horizCut V) := by
  intro U V
  have hUv : flatteningRank vertCut U = 2 := by
    simpa using flatteningRank_wire_of_sep_left (K := K) (C := vertCut)
      (a := (0, 0)) (b := (1, 0)) (by simp [vertCut]) (by simp [vertCut]) 2
  have hUh : flatteningRank horizCut U = 1 :=
    flatteningRank_wire_of_unsep horizCut_nonempty horizCut_compl_nonempty
      (Or.inl ⟨by simp [horizCut], by simp [horizCut]⟩) (by omega)
  have hVv : flatteningRank vertCut V = 1 :=
    flatteningRank_wire_of_unsep vertCut_nonempty vertCut_compl_nonempty
      (Or.inl ⟨by simp [vertCut], by simp [vertCut]⟩) (by omega)
  have hVh : flatteningRank horizCut V = 2 := by
    simpa using flatteningRank_wire_of_sep_left (K := K) (C := horizCut)
      (a := (0, 0)) (b := (0, 1)) (by simp [horizCut]) (by simp [horizCut]) 2
  have hSumV : flatteningRank vertCut (PartyTensor.directSum U V) = 3 := by
    rw [flatteningRank_directSum vertCut_nonempty vertCut_compl_nonempty, hUv, hVv]
    norm_num
  have hSumH : flatteningRank horizCut (PartyTensor.directSum U V) = 3 := by
    rw [flatteningRank_directSum horizCut_nonempty horizCut_compl_nonempty, hUh, hVh]
    norm_num
  have h1 : Real.sqrt (flatteningRank vertCut U * flatteningRank horizCut U) +
      Real.sqrt (flatteningRank vertCut V * flatteningRank horizCut V) = 2 * Real.sqrt 2 := by
    rw [hUv, hUh, hVv, hVh]
    ring_nf
  have h2 : Real.sqrt (flatteningRank vertCut (PartyTensor.directSum U V) *
      flatteningRank horizCut (PartyTensor.directSum U V)) = 3 := by
    rw [hSumV, hSumH]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hsq : (3 : ℝ) ^ 2 = (2 * Real.sqrt 2) ^ 2 := congrArg (· ^ 2) heq
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **OpenAI §1.1 Counterexample (Part 2 — Failure of the $\mathrm{CAT}(0)$ Four-Point Inequality)**:
the wire distance `twoCutDist` obtained by averaging the vertical and horizontal entanglement cuts
satisfies $d((0,0),(1,1))^2 + d((1,0),(0,1))^2 = 2 > 1 = d((0,0),(1,0))^2 + d((1,0),(1,1))^2 +
d((1,1),(0,1))^2 + d((0,1),(0,0))^2$, violating the spectral $\mathrm{CAT}(0)$ inequality (Eq. 4.5). -/
theorem cut_metric_violates_cat0 (K : Type*) [Field K] :
    twoCutDist K (0, 0) (1, 1) ^ 2 + twoCutDist K (1, 0) (0, 1) ^ 2 = 2 ∧
    twoCutDist K (0, 0) (1, 0) ^ 2 + twoCutDist K (1, 0) (1, 1) ^ 2 +
      twoCutDist K (1, 1) (0, 1) ^ 2 + twoCutDist K (0, 1) (0, 0) ^ 2 = 1 ∧
    twoCutDist K (0, 0) (1, 1) ^ 2 + twoCutDist K (1, 0) (0, 1) ^ 2 >
      twoCutDist K (0, 0) (1, 0) ^ 2 + twoCutDist K (1, 0) (1, 1) ^ 2 +
        twoCutDist K (1, 1) (0, 1) ^ 2 + twoCutDist K (0, 1) (0, 0) ^ 2 := by
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog1 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  have hd1 : twoCutDist K (0, 0) (1, 1) = 1 := by
    unfold twoCutDist
    rw [show flatteningRank vertCut (PartyTensor.wire (K := K) (0, 0) (1, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_left (K := K) (C := vertCut)
            (by simp [vertCut]) (by simp [vertCut]) 2,
        show flatteningRank horizCut (PartyTensor.wire (K := K) (0, 0) (1, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_left (K := K) (C := horizCut)
            (by simp [horizCut]) (by simp [horizCut]) 2,
        hlog2]
    norm_num
  have hd2 : twoCutDist K (1, 0) (0, 1) = 1 := by
    unfold twoCutDist
    rw [show flatteningRank vertCut (PartyTensor.wire (K := K) (1, 0) (0, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_right (K := K) (C := vertCut)
            (by simp [vertCut]) (by simp [vertCut]) 2,
        show flatteningRank horizCut (PartyTensor.wire (K := K) (1, 0) (0, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_left (K := K) (C := horizCut)
            (by simp [horizCut]) (by simp [horizCut]) 2,
        hlog2]
    norm_num
  have he1 : twoCutDist K (0, 0) (1, 0) = 1 / 2 := by
    unfold twoCutDist
    rw [show flatteningRank vertCut (PartyTensor.wire (K := K) (0, 0) (1, 0) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_left (K := K) (C := vertCut)
            (by simp [vertCut]) (by simp [vertCut]) 2,
        flatteningRank_wire_of_unsep horizCut_nonempty horizCut_compl_nonempty
          (Or.inl ⟨by simp [horizCut], by simp [horizCut]⟩) (by omega),
        hlog2, hlog1]
    norm_num
  have he2 : twoCutDist K (1, 0) (1, 1) = 1 / 2 := by
    unfold twoCutDist
    rw [flatteningRank_wire_of_unsep vertCut_nonempty vertCut_compl_nonempty
          (Or.inr ⟨by simp [vertCut], by simp [vertCut]⟩) (by omega),
        show flatteningRank horizCut (PartyTensor.wire (K := K) (1, 0) (1, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_left (K := K) (C := horizCut)
            (by simp [horizCut]) (by simp [horizCut]) 2,
        hlog1, hlog2]
    norm_num
  have he3 : twoCutDist K (1, 1) (0, 1) = 1 / 2 := by
    unfold twoCutDist
    rw [show flatteningRank vertCut (PartyTensor.wire (K := K) (1, 1) (0, 1) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_right (K := K) (C := vertCut)
            (by simp [vertCut]) (by simp [vertCut]) 2,
        flatteningRank_wire_of_unsep horizCut_nonempty horizCut_compl_nonempty
          (Or.inr ⟨by simp [horizCut], by simp [horizCut]⟩) (by omega),
        hlog2, hlog1]
    norm_num
  have he4 : twoCutDist K (0, 1) (0, 0) = 1 / 2 := by
    unfold twoCutDist
    rw [flatteningRank_wire_of_unsep vertCut_nonempty vertCut_compl_nonempty
          (Or.inl ⟨by simp [vertCut], by simp [vertCut]⟩) (by omega),
        show flatteningRank horizCut (PartyTensor.wire (K := K) (0, 1) (0, 0) 2) = 2 by
          simpa using flatteningRank_wire_of_sep_right (K := K) (C := horizCut)
            (by simp [horizCut]) (by simp [horizCut]) 2,
        hlog1, hlog2]
    norm_num
  rw [hd1, hd2, he1, he2, he3, he4]
  norm_num

end SquareCounterexample

/-!
## Section 2: Calculus of Spectral Prices and Exterior-Algebra CAR Index Relocation
-/

section PriceCalculus

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- Base-$2$ logarithmic spectral price $H_F(T) = \log_2 F(T)$. -/
noncomputable def price (F : SpectralPoint K J) (T : PartyTensor K J) : ℝ :=
  Real.logb 2 (F T)

/-- Induced wire distance $d_F(a, b) = \log_2 F(E_{ab}(2))$ between parties $a$ and $b$. -/
noncomputable def wireDist (F : SpectralPoint K J) (a b : J) : ℝ :=
  price F (PartyTensor.wire a b 2)

/-- Price $\delta_F(S) = \log_2 F(\Delta_S(2))$ of sharing one common bit across $S \subseteq J$. -/
noncomputable def recordPrice (F : SpectralPoint K J) (S : Finset J) : ℝ :=
  price F (PartyTensor.sharedRecord S 2)

lemma one_le_spectral_sharedRecord (F : SpectralPoint K J) {S : Finset J}
    (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ F (PartyTensor.sharedRecord S q) := by
  rw [← F.map_one]
  exact F.mono (PartyTensor.restricts_one_sharedRecord hS hq)

lemma pos_spectral_sharedRecord (F : SpectralPoint K J) {S : Finset J}
    (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    0 < F (PartyTensor.sharedRecord S q) :=
  lt_of_lt_of_le zero_lt_one (one_le_spectral_sharedRecord F hS hq)

theorem recordPrice_nonneg (F : SpectralPoint K J) {S : Finset J} (hS : S.Nonempty) :
    0 ≤ recordPrice F S :=
  Real.logb_nonneg (by norm_num) (one_le_spectral_sharedRecord F hS (by omega))

theorem recordPrice_singleton (F : SpectralPoint K J) (a : J) :
    recordPrice F {a} = 0 := by
  have h1 : F (PartyTensor.sharedRecord {a} 2) = 1 := by
    apply le_antisymm
    · rw [← F.map_one]
      exact F.mono (PartyTensor.restricts_singleton_sharedRecord_one a 2)
    · exact one_le_spectral_sharedRecord F (Finset.singleton_nonempty a) (by omega)
  simp [recordPrice, price, h1]

theorem wireDist_nonneg (F : SpectralPoint K J) (a b : J) :
    0 ≤ wireDist F a b :=
  recordPrice_nonneg F (by simp)

@[simp]
theorem wireDist_self (F : SpectralPoint K J) (a : J) :
    wireDist F a a = 0 := by
  change recordPrice F {a, a} = 0
  rw [Finset.pair_eq_singleton]
  exact recordPrice_singleton F a

theorem wireDist_comm (F : SpectralPoint K J) (a b : J) :
    wireDist F a b = wireDist F b a := by
  simp [wireDist, PartyTensor.wire_comm]

/-- **Triangle inequality for spectral wire distance**: joining $E_{ab}(2)$ and $E_{bc}(2)$ by local
contraction at $b$ yields $d_F(a, c) \le d_F(a, b) + d_F(b, c)$. -/
theorem wireDist_triangle (F : SpectralPoint K J) (a b c : J) :
    wireDist F a c ≤ wireDist F a b + wireDist F b c := by
  have hac_pos : 0 < F (PartyTensor.wire a c 2) := pos_spectral_sharedRecord F (by simp) (by omega)
  have hab_pos : 0 < F (PartyTensor.wire a b 2) := pos_spectral_sharedRecord F (by simp) (by omega)
  have hbc_pos : 0 < F (PartyTensor.wire b c 2) := pos_spectral_sharedRecord F (by simp) (by omega)
  have hmono : F (PartyTensor.wire a c 2) ≤
      F (PartyTensor.wire a b 2) * F (PartyTensor.wire b c 2) := by
    rw [← F.map_tensorProd]
    exact F.mono (PartyTensor.restricts_wire_trans a b c 2)
  unfold wireDist price
  rw [← Real.logb_mul hab_pos.ne' hbc_pos.ne']
  exact (Real.logb_le_logb (b := 2) (by norm_num) hac_pos (mul_pos hab_pos hbc_pos)).mpr hmono

/-- **Diameter lower bound (OpenAI Eq. 2.1 left)**: the shared-bit price on $S$ is at least the wire
distance between any pair of observers $a, b \in S$. -/
theorem wireDist_le_recordPrice (F : SpectralPoint K J) {S : Finset J} {a b : J}
    (ha : a ∈ S) (hb : b ∈ S) :
    wireDist F a b ≤ recordPrice F S := by
  have hw_pos : 0 < F (PartyTensor.wire a b 2) := pos_spectral_sharedRecord F (by simp) (by omega)
  have hS_pos : 0 < F (PartyTensor.sharedRecord S 2) :=
    pos_spectral_sharedRecord F ⟨a, ha⟩ (by omega)
  have hmono : F (PartyTensor.wire a b 2) ≤ F (PartyTensor.sharedRecord S 2) :=
    F.mono (PartyTensor.restricts_wire_of_mem ha hb 2)
  exact (Real.logb_le_logb (b := 2) (by norm_num) hw_pos hS_pos).mpr hmono

/-- **Incremental leaf-broadcasting bound**: if $a \in S$, copying the shared bit to $b$ via wire
$E_{ab}(2)$ costs at most $d_F(a, b)$: $\delta_F(S \cup \{b\}) \le \delta_F(S) + d_F(a, b)$. -/
theorem recordPrice_insert_le (F : SpectralPoint K J) {S : Finset J} {a : J}
    (ha : a ∈ S) (b : J) :
    recordPrice F (insert b S) ≤ recordPrice F S + wireDist F a b := by
  have hins_pos : 0 < F (PartyTensor.sharedRecord (insert b S) 2) :=
    pos_spectral_sharedRecord F (Finset.insert_nonempty b S) (by omega)
  have hS_pos : 0 < F (PartyTensor.sharedRecord S 2) :=
    pos_spectral_sharedRecord F ⟨a, ha⟩ (by omega)
  have hw_pos : 0 < F (PartyTensor.wire a b 2) := pos_spectral_sharedRecord F (by simp) (by omega)
  have hmono : F (PartyTensor.sharedRecord (insert b S) 2) ≤
      F (PartyTensor.sharedRecord S 2) * F (PartyTensor.wire a b 2) := by
    rw [← F.map_tensorProd]
    exact F.mono (PartyTensor.restricts_sharedRecord_insert ha b 2)
  unfold recordPrice wireDist price
  rw [← Real.logb_mul hS_pos.ne' hw_pos.ne']
  exact (Real.logb_le_logb (b := 2) (by norm_num) hins_pos (mul_pos hS_pos hw_pos)).mpr hmono

/-- Inductive tree of directed edges growing from `root` by attaching each edge `(u, v)` at an
already-reached vertex `u`. -/
inductive IsBroadcastTree (root : J) : List (J × J) → Finset J → Prop
  | nil : IsBroadcastTree root [] {root}
  | snoc {edges : List (J × J)} {S : Finset J} {u v : J} :
      IsBroadcastTree root edges S → u ∈ S → IsBroadcastTree root (edges ++ [(u, v)]) (insert v S)

/-- **Spanning-tree upper bound (OpenAI Eq. 2.1 right)**: for any broadcast tree rooted in $S$,
$\delta_F(S)$ is bounded above by the sum of its edge wire distances. -/
theorem recordPrice_le_sum_tree (F : SpectralPoint K J) {root : J}
    {edges : List (J × J)} {S : Finset J} (htree : IsBroadcastTree root edges S) :
    recordPrice F S ≤ (edges.map fun e => wireDist F e.1 e.2).sum := by
  induction htree with
  | nil => simp [recordPrice_singleton]
  | @snoc edges S u v _ hu ih =>
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero]
      linarith [recordPrice_insert_le F hu v]

lemma spectral_sharedRecord_mul (F : SpectralPoint K J) {S : Finset J}
    (hS : S.Nonempty) (q₁ q₂ : ℕ) :
    F (PartyTensor.sharedRecord S (q₁ * q₂)) =
      F (PartyTensor.sharedRecord S q₁) * F (PartyTensor.sharedRecord S q₂) := by
  rw [← F.map_tensorProd]
  exact le_antisymm
    (F.mono (PartyTensor.restricts_sharedRecord_mul_tensorProd hS q₁ q₂))
    (F.mono (PartyTensor.restricts_tensorProd_sharedRecord_mul hS q₁ q₂))

lemma spectral_sharedRecord_pow (F : SpectralPoint K J) {S : Finset J}
    (hS : S.Nonempty) (q n : ℕ) :
    F (PartyTensor.sharedRecord S (q ^ n)) = F (PartyTensor.sharedRecord S q) ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero]
      apply le_antisymm
      · rw [← F.map_one]
        exact F.mono
          (PartyTensor.restricts_of_equiv
            (fun j => finCongr (by simp [PartyTensor.sharedRecord, PartyTensor.one]))
            fun α => by
              rw [PartyTensor.sharedRecord_coeff_eq_ite hS α]
              have h0 : ∀ j, (α j).1 = 0 := fun j => by
                have hlt := (α j).2
                simp [PartyTensor.sharedRecord] at hlt
                omega
              simp [h0, PartyTensor.one])
      · exact one_le_spectral_sharedRecord F hS (by omega)
  | succ n ih =>
      rw [pow_succ, spectral_sharedRecord_mul F hS, ih, pow_succ]

/-- **Shared-record alphabet scaling**: for every nonempty observer set $S \subseteq J$ and every
alphabet size $q \ge 1$, $\operatorname{price}_F(\Delta_S(q)) = \delta_F(S) \log_2 q$. -/
theorem price_sharedRecord_eq (F : SpectralPoint K J) {S : Finset J}
    (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    price F (PartyTensor.sharedRecord S q) = recordPrice F S * Real.logb 2 q := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have h1 : F (PartyTensor.sharedRecord S 1) = 1 := by
      simpa using spectral_sharedRecord_pow F hS 1 0
    simp [price, h1]
  · set x := price F (PartyTensor.sharedRecord S q)
    set y := recordPrice F S
    have hy_nonneg : 0 ≤ y := recordPrice_nonneg F hS
    have hq_pos : (0 : ℝ) < q := by positivity
    have hF2_pos : 0 < F (PartyTensor.sharedRecord S 2) :=
      pos_spectral_sharedRecord F hS (by omega)
    have hFq_pos : 0 < F (PartyTensor.sharedRecord S q) :=
      pos_spectral_sharedRecord F hS hq
    have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * |x - y * Real.logb 2 q| ≤ y := by
      intro n hn
      let m := Nat.log 2 (q ^ n)
      have hqn_pos : 0 < q ^ n := pow_pos (by omega) n
      have h2m_le : 2 ^ m ≤ q ^ n := Nat.pow_log_le_self 2 hqn_pos.ne'
      have hqn_le : q ^ n ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two (q ^ n)).le
      have hlog_low : (m : ℝ) ≤ (n : ℝ) * Real.logb 2 q := by
        have hcast : ((2 : ℝ) ^ m) ≤ (q : ℝ) ^ n := by exact_mod_cast h2m_le
        have hl := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity)
          (by positivity)).mpr hcast
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hl
      have hlog_high : (n : ℝ) * Real.logb 2 q ≤ (m : ℝ) + 1 := by
        have hcast : ((q : ℝ) ^ n) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hqn_le
        have hl := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity)
          (by positivity)).mpr hcast
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_add, Nat.cast_one] at hl
        exact hl
      have hx_low : (m : ℝ) * y ≤ (n : ℝ) * x := by
        have hmono : F (PartyTensor.sharedRecord S 2) ^ m ≤
            F (PartyTensor.sharedRecord S q) ^ n := by
          rw [← spectral_sharedRecord_pow F hS 2 m, ← spectral_sharedRecord_pow F hS q n]
          exact F.mono (PartyTensor.restricts_sharedRecord_mono_dim hS h2m_le)
        have hl := (Real.logb_le_logb (b := 2) (by norm_num) (pow_pos hF2_pos m)
          (pow_pos hFq_pos n)).mpr hmono
        simpa [Real.logb_pow, x, y, recordPrice, price] using hl
      have hx_high : (n : ℝ) * x ≤ ((m : ℝ) + 1) * y := by
        have hmono : F (PartyTensor.sharedRecord S q) ^ n ≤
            F (PartyTensor.sharedRecord S 2) ^ (m + 1) := by
          rw [← spectral_sharedRecord_pow F hS q n, ← spectral_sharedRecord_pow F hS 2 (m + 1)]
          exact F.mono (PartyTensor.restricts_sharedRecord_mono_dim hS hqn_le)
        have hl := (Real.logb_le_logb (b := 2) (by norm_num) (pow_pos hFq_pos n)
          (pow_pos hF2_pos (m + 1))).mpr hmono
        rw [Real.logb_pow, Real.logb_pow, Nat.cast_add, Nat.cast_one] at hl
        exact hl
      have hy_low : (m : ℝ) * y ≤ (n : ℝ) * (y * Real.logb 2 q) := by
        have h := mul_le_mul_of_nonneg_right hlog_low hy_nonneg
        linarith
      have hy_high : (n : ℝ) * (y * Real.logb 2 q) ≤ ((m : ℝ) + 1) * y := by
        have h := mul_le_mul_of_nonneg_right hlog_high hy_nonneg
        linarith
      have habs : |(n : ℝ) * x - (n : ℝ) * (y * Real.logb 2 q)| ≤ y :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hfac : (n : ℝ) * |x - y * Real.logb 2 q| =
          |(n : ℝ) * x - (n : ℝ) * (y * Real.logb 2 q)| := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [← mul_sub, abs_mul, _root_.abs_of_nonneg hn0]
      rwa [hfac]
    by_contra hne
    have hd_pos : 0 < |x - y * Real.logb 2 q| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (y / |x - y * Real.logb 2 q| + 1)
    have hn1 : 1 ≤ n := by
      have h0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h0)
    have hgt : y < (n : ℝ) * |x - y * Real.logb 2 q| := by
      have hn' : y / |x - y * Real.logb 2 q| < n := by linarith
      rwa [div_lt_iff₀ hd_pos] at hn'
    linarith [hbound n hn1]

end PriceCalculus

/-! ### Exterior-Algebra Fermionic CAR Operators (§3.2, Eq. 3.2) -/

section ExteriorCAR

/-- Number of elements of `s : Finset (Fin Q)` strictly preceding `i` (the Koszul inversion count). -/
def koszulCount {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) : ℕ :=
  (s.filter (· < i)).card

/-- Integer Koszul sign `(-1) ^ (s.filter (· < i)).card`. -/
def koszulSign {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) : ℤ :=
  (-1 : ℤ) ^ koszulCount i s

/-- Left exterior multiplication operator $L_i$ on the ordered-subset basis `Finset (Fin Q)` of
$\bigwedge \mathbb{Z}^Q$. -/
def extWedge {Q : ℕ} (i : Fin Q) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) ℤ :=
  fun t s => if i ∉ s ∧ t = insert i s then koszulSign i s else 0

/-- Dual interior contraction operator $D_j$ on the ordered-subset basis `Finset (Fin Q)` of
$\bigwedge \mathbb{Z}^Q$. -/
def extContract {Q : ℕ} (j : Fin Q) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) ℤ :=
  fun t s => if j ∈ s ∧ t = s.erase j then koszulSign j t else 0

@[simp]
lemma koszulSign_mul_self {Q : ℕ} (i : Fin Q) (s : Finset (Fin Q)) :
    koszulSign i s * koszulSign i s = 1 := by
  simp only [koszulSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma koszulCount_insert_of_lt {Q : ℕ} {i j : Fin Q} (hij : i < j)
    {r : Finset (Fin Q)} (hir : i ∉ r) :
    koszulCount j (insert i r) = koszulCount j r + 1 := by
  have hmem : i ∉ r.filter (· < j) := by simp [hir]
  simp [koszulCount, Finset.filter_insert, hij, Finset.card_insert_of_notMem hmem]

lemma koszulCount_insert_of_not_lt {Q : ℕ} {i j : Fin Q} (hij : ¬ i < j)
    (r : Finset (Fin Q)) :
    koszulCount j (insert i r) = koszulCount j r := by
  simp [koszulCount, Finset.filter_insert, hij]

/-- Interior contraction is the matrix transpose of left exterior multiplication in the subset basis. -/
theorem extContract_eq_transpose_extWedge {Q : ℕ} (j : Fin Q) :
    extContract j = (extWedge j)ᵀ := by
  ext t s
  simp only [extContract, extWedge, Matrix.transpose_apply]
  have hiff : (j ∈ s ∧ t = s.erase j) ↔ (j ∉ t ∧ s = insert j t) := by
    constructor
    · rintro ⟨hj, rfl⟩
      exact ⟨Finset.notMem_erase j s, (Finset.insert_erase hj).symm⟩
    · rintro ⟨hjt, rfl⟩
      exact ⟨Finset.mem_insert_self j t, (Finset.erase_insert hjt).symm⟩
  simp only [hiff]

/-- Nilpotency $L_i^2 = 0$ of exterior multiplication over `ℤ`. -/
theorem extWedge_sq_zero {Q : ℕ} (i : Fin Q) :
    extWedge i * extWedge i = 0 := by
  ext t s
  simp only [Matrix.mul_apply, extWedge, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases h1 : i ∉ s ∧ u = insert i s
  · obtain ⟨_, rfl⟩ := h1
    simp
  · simp [h1]

/-- Nilpotency $D_j^2 = 0$ of interior contraction over `ℤ`. -/
theorem extContract_sq_zero {Q : ℕ} (j : Fin Q) :
    extContract j * extContract j = 0 := by
  rw [extContract_eq_transpose_extWedge, ← Matrix.transpose_mul, extWedge_sq_zero,
    Matrix.transpose_zero]

/-- **OpenAI §3.2 Eq. (3.2) — Canonical Anticommutation Relation over `ℤ`**:
$D_j L_i + L_i D_j = \delta_{ij} I$ holds over the integers on the subset basis `Finset (Fin Q)`,
and therefore holds over every commutative ring and field (including characteristic $2$). -/
theorem extContract_mul_extWedge_add {Q : ℕ} (i j : Fin Q) :
    extContract j * extWedge i + extWedge i * extContract j =
      if i = j then 1 else 0 := by
  ext t s
  have hDL : (extContract j * extWedge i) t s =
      if i ∉ s ∧ j ∈ insert i s ∧ t = (insert i s).erase j then
        koszulSign j t * koszulSign i s
      else 0 := by
    simp only [Matrix.mul_apply, extContract, extWedge]
    rw [Finset.sum_eq_single (insert i s)]
    · by_cases his : i ∉ s
      · by_cases hjt : j ∈ insert i s ∧ t = (insert i s).erase j
        · simp [his, hjt]
        · split_ifs <;> first | tauto | simp
      · simp [his]
    · intro u _ hu
      have h0 : (if i ∉ s ∧ u = insert i s then koszulSign i s else 0) = 0 := by
        split_ifs with h <;> [exact absurd h.2 hu; rfl]
      rw [h0, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hLD : (extWedge i * extContract j) t s =
      if j ∈ s ∧ i ∉ s.erase j ∧ t = insert i (s.erase j) then
        koszulSign i (s.erase j) * koszulSign j (s.erase j)
      else 0 := by
    simp only [Matrix.mul_apply, extContract, extWedge]
    rw [Finset.sum_eq_single (s.erase j)]
    · by_cases hjs : j ∈ s
      · by_cases hit : i ∉ s.erase j ∧ t = insert i (s.erase j)
        · simp [hjs, hit]
        · split_ifs <;> first | tauto | simp
      · simp [hjs]
    · intro u _ hu
      have h0 : (if j ∈ s ∧ u = s.erase j then koszulSign j u else 0) = 0 := by
        split_ifs with h <;> [exact absurd h.2 hu; rfl]
      rw [h0, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp only [Matrix.add_apply, hDL, hLD]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply]
    by_cases his : i ∈ s
    · have h1 : ¬ (i ∉ s ∧ i ∈ insert i s ∧ t = (insert i s).erase i) := fun h => h.1 his
      have h2 : (i ∈ s ∧ i ∉ s.erase i ∧ t = insert i (s.erase i)) ↔ t = s := by
        simp [his, Finset.insert_erase his]
      simp only [h1, h2, ↓reduceIte, zero_add]
      split_ifs with hts
      · exact koszulSign_mul_self i (s.erase i)
      · rfl
    · have h1 : (i ∉ s ∧ i ∈ insert i s ∧ t = (insert i s).erase i) ↔ t = s := by
        simp [his, Finset.erase_insert his]
      have h2 : ¬ (i ∈ s ∧ i ∉ s.erase i ∧ t = insert i (s.erase i)) := fun h => his h.1
      simp only [h1, h2, ↓reduceIte, add_zero]
      split_ifs with hts
      · subst hts; exact koszulSign_mul_self i t
      · rfl
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    have herase : (insert i s).erase j = insert i (s.erase j) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hxs⟩
      · rintro (rfl | ⟨hxj, hxs⟩)
        · exact ⟨hij, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hxs⟩
    have hcond1 : (i ∉ s ∧ j ∈ insert i s ∧ t = (insert i s).erase j) ↔
        (i ∉ s ∧ j ∈ s ∧ t = insert i (s.erase j)) := by
      simp [Finset.mem_insert, Ne.symm hij, herase]
    have hcond2 : (j ∈ s ∧ i ∉ s.erase j ∧ t = insert i (s.erase j)) ↔
        (i ∉ s ∧ j ∈ s ∧ t = insert i (s.erase j)) := by
      simp [Finset.mem_erase, hij, and_left_comm]
    simp only [hcond1, hcond2]
    split_ifs with hc
    · obtain ⟨his, hjs, rfl⟩ := hc
      let r := s.erase j
      have hir : i ∉ r := by simp [r, Finset.mem_erase, his]
      have hs_eq : s = insert j r := (Finset.insert_erase hjs).symm
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hk1 : koszulCount j (insert i r) = koszulCount j r + 1 :=
          koszulCount_insert_of_lt hlt hir
        have hk2 : koszulCount i s = koszulCount i r := by
          rw [hs_eq]
          exact koszulCount_insert_of_not_lt (not_lt.mpr hlt.le) r
        change koszulSign j (insert i r) * koszulSign i s +
            koszulSign i r * koszulSign j r = 0
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
      · have hk1 : koszulCount j (insert i r) = koszulCount j r :=
          koszulCount_insert_of_not_lt (not_lt.mpr hgt.le) r
        have hk2 : koszulCount i s = koszulCount i r + 1 := by
          rw [hs_eq]
          have hjr : j ∉ r := Finset.notMem_erase j s
          exact koszulCount_insert_of_lt hgt hjr
        change koszulSign j (insert i r) * koszulSign i s +
            koszulSign i r * koszulSign j r = 0
        simp only [koszulSign, hk1, hk2, pow_succ]
        ring
    · rfl

/-- Scalar-extended CAR identity $D_j L_i + L_i D_j = \delta_{ij} I$ over any ring `R` (in
particular over `ZMod 2` / fields of characteristic $2$). -/
theorem extContract_mul_extWedge_add_ring (R : Type*) [Ring R] {Q : ℕ} (i j : Fin Q) :
    (extContract j).map (Int.castRingHom R) * (extWedge i).map (Int.castRingHom R) +
      (extWedge i).map (Int.castRingHom R) * (extContract j).map (Int.castRingHom R) =
      if i = j then 1 else 0 := by
  ext t s
  have h := congrFun (congrFun (extContract_mul_extWedge_add i j) t) s
  have hcast := congrArg (Int.castRingHom R) h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum,
    map_mul] at hcast ⊢
  rw [hcast]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

end ExteriorCAR

/-!
## Section 3: Gaussian Mean Width and Triangle Half-Perimeter on Euclidean Space (§5.2)
-/

section GaussianMeanWidth

/-- Support function $s_S(u) = \max_{x \in S} \langle u, x\rangle$ of a finite nonempty set
$S \subset \mathbb{R}^D$. -/
noncomputable def supportFun {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  S.sup' hS fun x => ⟪u, x⟫

/-- Directional projection width $w_S(u) = s_S(u) + s_S(-u) = \max_{x \in S}\langle u, x\rangle -
\min_{x \in S}\langle u, x\rangle$. -/
noncomputable def projWidth {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  supportFun S hS u + supportFun S hS (-u)

/-- Standard $D$-dimensional isotropic Gaussian measure $\mathcal{N}(0, I_D)$ on
`EuclideanSpace ℝ (Fin D)`, obtained by pushing forward the product of $D$ standard real Gaussians
along `(EuclideanSpace.equiv (Fin D) ℝ).symm`. -/
noncomputable def stdGaussian (D : ℕ) : Measure (EuclideanSpace ℝ (Fin D)) :=
  (Measure.pi fun _ : Fin D => ProbabilityTheory.gaussianReal 0 1).map
    (EuclideanSpace.equiv (Fin D) ℝ).symm

/-- Gaussian mean width $W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[s_S(g)]$,
normalized so that a Euclidean segment has mean width equal to its length. -/
noncomputable def meanWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, supportFun S hS g ∂(stdGaussian D)

lemma stdGaussian_eq_probStdGaussian (D : ℕ) :
    stdGaussian D = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D)) := by
  have heq : ((EuclideanSpace.equiv (Fin D) ℝ).symm : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) =
      WithLp.toLp 2 := rfl
  rw [stdGaussian, heq, ProbabilityTheory.map_pi_eq_stdGaussian]

instance isGaussian_stdGaussian (D : ℕ) : ProbabilityTheory.IsGaussian (stdGaussian D) := by
  rw [stdGaussian_eq_probStdGaussian]
  infer_instance

instance isOpenPosMeasure_stdGaussian (D : ℕ) : Measure.IsOpenPosMeasure (stdGaussian D) := by
  have h1 : Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.isOpenPosMeasure_map
    (EuclideanSpace.equiv (Fin D) ℝ).symm.surjective

theorem continuous_supportFun {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Continuous (supportFun S hS) :=
  Continuous.finset_sup'_apply hS fun _ _ => continuous_id.inner continuous_const

theorem continuous_projWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Continuous (projWidth S hS) :=
  (continuous_supportFun S hS).add ((continuous_supportFun S hS).comp continuous_neg)

lemma abs_supportFun_le {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) :
    |supportFun S hS u| ≤ (S.sup' hS fun x => ‖x‖) * ‖u‖ := by
  set M := S.sup' hS fun x => ‖x‖
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hS
    have hxM : ‖x₀‖ ≤ M := Finset.le_sup' (fun x => ‖x‖) hx₀
    have h1 : -(M * ‖u‖) ≤ -‖u‖ * ‖x₀‖ := by
      nlinarith [norm_nonneg u]
    have h2 : -‖u‖ * ‖x₀‖ ≤ ⟪u, x₀⟫ := by
      have h := abs_real_inner_le_norm u x₀
      linarith [(abs_le.mp h).1]
    exact h1.trans (h2.trans (Finset.le_sup' (fun x => ⟪u, x⟫) hx₀))
  · unfold supportFun
    rw [Finset.sup'_le_iff]
    intro x hx
    have hxM : ‖x‖ ≤ M := Finset.le_sup' (fun y => ‖y‖) hx
    calc ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
      _ ≤ ‖u‖ * M := mul_le_mul_of_nonneg_left hxM (norm_nonneg u)
      _ = M * ‖u‖ := mul_comm _ _

theorem integrable_supportFun {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Integrable (supportFun S hS) (stdGaussian D) := by
  have hid : Integrable (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (stdGaussian D) := ProbabilityTheory.IsGaussian.integrable_id
  have hnorm : Integrable (fun g : EuclideanSpace ℝ (Fin D) =>
      (S.sup' hS fun x => ‖x‖) * ‖g‖) (stdGaussian D) :=
    hid.norm.const_mul _
  refine hnorm.mono' (continuous_supportFun S hS).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs]
    exact abs_supportFun_le S hS g

theorem integrable_projWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Integrable (projWidth S hS) (stdGaussian D) := by
  have hneg_map : (stdGaussian D).map (fun g => -g) = stdGaussian D := by
    rw [stdGaussian_eq_probStdGaussian]
    exact ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hneg : Integrable (fun g => supportFun S hS (-g)) (stdGaussian D) := by
    have hi : Integrable (supportFun S hS) ((stdGaussian D).map (fun g => -g)) := by
      rw [hneg_map]; exact integrable_supportFun S hS
    exact hi.comp_measurable measurable_neg
  exact (integrable_supportFun S hS).add hneg

/-- **Symmetric projection-width representation of Gaussian mean width**:
by reflection symmetry $g \mapsto -g$ of $\mathcal{N}(0, I_D)$,
$W(S) = \sqrt{\pi / 2}\,\mathbb{E}[w_S(g)]$. -/
theorem meanWidth_eq_projWidth_integral {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    meanWidth S hS = Real.sqrt (Real.pi / 2) * ∫ g, projWidth S hS g ∂(stdGaussian D) := by
  have hneg_map : (stdGaussian D).map (fun g => -g) = stdGaussian D := by
    rw [stdGaussian_eq_probStdGaussian]
    exact ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hint_neg : ∫ g, supportFun S hS (-g) ∂(stdGaussian D) =
      ∫ g, supportFun S hS g ∂(stdGaussian D) := by
    have hm := integral_map (μ := stdGaussian D) (φ := fun g => -g)
      measurable_neg.aemeasurable
      (by rw [hneg_map]; exact (integrable_supportFun S hS).aestronglyMeasurable)
    rw [hneg_map] at hm
    exact hm.symm
  have hadd : ∫ g, projWidth S hS g ∂(stdGaussian D) =
      2 * ∫ g, supportFun S hS g ∂(stdGaussian D) := by
    unfold projWidth
    have hneg_int : Integrable (fun g => supportFun S hS (-g)) (stdGaussian D) := by
      have hi : Integrable (supportFun S hS) ((stdGaussian D).map (fun g => -g)) := by
        rw [hneg_map]; exact integrable_supportFun S hS
      exact hi.comp_measurable measurable_neg
    rw [integral_add (integrable_supportFun S hS) hneg_int, hint_neg, two_mul]
  unfold meanWidth
  rw [hadd, ← mul_assoc]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / 2) * 2 = Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    calc Real.sqrt (Real.pi / 2) * 2
        = Real.sqrt (Real.pi / 2) * Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt (Real.pi / 2 * 4) := (Real.sqrt_mul (by positivity) 4).symm
      _ = Real.sqrt (2 * Real.pi) := by congr 1; ring
  exact hsqrt.symm

/-- Pointwise translation invariance of `projWidth`: shifting all sites by `v` adds `⟪u, v⟫` to
`s_S(u)` and `-⟪u, v⟫` to `s_S(-u)`, leaving `projWidth` unchanged. -/
theorem projWidth_translate {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (v u : EuclideanSpace ℝ (Fin D)) :
    projWidth (S.image (· + v)) (hS.image _) u = projWidth S hS u := by
  have hsup : ∀ w : EuclideanSpace ℝ (Fin D),
      supportFun (S.image (· + v)) (hS.image _) w = supportFun S hS w + ⟪w, v⟫ := by
    intro w
    unfold supportFun
    rw [Finset.sup'_image]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx
      dsimp only [Function.comp_def]
      rw [inner_add_right]
      linarith [Finset.le_sup' (fun y => ⟪w, y⟫) hx]
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun y => ⟪w, y⟫)
      rw [hmax, ← inner_add_right]
      exact Finset.le_sup' (f := (fun y => ⟪w, y⟫) ∘ (· + v)) hx₀
  unfold projWidth
  rw [hsup u, hsup (-u), inner_neg_left]
  ring

/-- **Translation invariance of Gaussian mean width**: translating a configuration of sites by any
vector $v \in \mathbb{R}^D$ leaves its mean width unchanged. -/
theorem meanWidth_translate {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin D)) :
    meanWidth (S.image (· + v)) (hS.image _) = meanWidth S hS := by
  rw [meanWidth_eq_projWidth_integral, meanWidth_eq_projWidth_integral]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => projWidth_translate S hS v g)

/-- **Positive homogeneity of Gaussian mean width**: dilating a configuration by $t \ge 0$ scales
its mean width by $t$. -/
theorem meanWidth_smul_nonneg {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    meanWidth (S.image (t • ·)) (hS.image _) = t * meanWidth S hS := by
  have hsup : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (S.image (t • ·)) (hS.image _) g = t * supportFun S hS g := by
    intro g
    unfold supportFun
    rw [Finset.sup'_image]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx
      dsimp only [Function.comp_def]
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => ⟪g, y⟫) hx) ht
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun y => ⟪g, y⟫)
      rw [hmax, ← inner_smul_right]
      exact Finset.le_sup' (f := (fun y => ⟪g, y⟫) ∘ (t • ·)) hx₀
  unfold meanWidth
  simp_rw [hsup]
  rw [integral_const_mul]
  ring

/-- **Singleton vanishing**: a single observer site has Gaussian mean width zero. -/
@[simp]
theorem meanWidth_singleton {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a} (Finset.singleton_nonempty a) = 0 := by
  rw [meanWidth_eq_projWidth_integral]
  have h0 : ∀ g : EuclideanSpace ℝ (Fin D),
      projWidth {a} (Finset.singleton_nonempty a) g = 0 := by
    intro g
    simp [projWidth, supportFun]
  simp_rw [h0]
  rw [integral_zero, mul_zero]

/-! ### Exact Gaussian Absolute Moments, Segment Length, and Triangle Half-Perimeter -/

/-- Exact positive-part moment $\int \max(x, 0)\,d\mathcal{N}(0, 1) = (2\pi)^{-1/2}$ via the
fundamental theorem of calculus $\frac{d}{dx}(-e^{-x^2/2}) = x e^{-x^2/2}$ on $(0, \infty)$. -/
theorem integral_posPart_gaussianReal_zero_one :
    ∫ x : ℝ, max x 0 ∂(ProbabilityTheory.gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hind : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x * max x 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
        (x * Real.exp (-x ^ 2 / 2))) := by
    ext x
    by_cases hx : 0 < x
    · have hxmem : x ∈ Set.Ioi (0 : ℝ) := hx
      rw [Set.indicator_of_mem hxmem, max_eq_left hx.le,
        ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    · have hxmem : x ∉ Set.Ioi (0 : ℝ) := hx
      have hxle : x ≤ 0 := not_lt.mp hx
      rw [Set.indicator_of_notMem hxmem, max_eq_right hxle, mul_zero]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi, integral_const_mul]
  have hftc : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    let g : ℝ → ℝ := fun x => -Real.exp (-x ^ 2 / 2)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
          hasDerivAt_pow 2 x
        exact (hp.neg.div_const (2 : ℝ)).congr_deriv (by norm_num; ring)
      exact h1.exp.neg.congr_deriv (by ring)
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) :=
      fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
    have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by omega)
      have hdiv : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
        have hneg : Filter.Tendsto (fun x : ℝ => -(x ^ 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hsq
        simpa [neg_div] using hneg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      simpa [g] using hexp.neg
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa [g] using hint
  rw [hftc, mul_one]

/-- Exact absolute Gaussian moment $\int |x|\,d\mathcal{N}(0, 1) = \sqrt{2 / \pi}$. -/
theorem integral_abs_gaussianReal_zero_one :
    ∫ x : ℝ, |x| ∂(ProbabilityTheory.gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  have habs : ∀ x : ℝ, |x| = max x 0 + max (-x) 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · simp [_root_.abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [_root_.abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hint_id : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hint_pos : Integrable (fun x : ℝ => max x 0) (ProbabilityTheory.gaussianReal 0 1) := by
    refine hint_id.norm.mono' (continuous_id.max continuous_const).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, id_eq]
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, _root_.abs_of_nonneg hx]
      · simp [max_eq_right hx]
  have hneg_map : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hint_neg : Integrable (fun x : ℝ => max (-x) 0) (ProbabilityTheory.gaussianReal 0 1) := by
    have hi : Integrable (fun x : ℝ => max x 0)
        ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x)) := by
      rw [hneg_map]; exact hint_pos
    exact hi.comp_measurable measurable_neg
  have heq_neg : ∫ x : ℝ, max (-x) 0 ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ x : ℝ, max x 0 ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hm := integral_map (μ := ProbabilityTheory.gaussianReal 0 1) (φ := fun x : ℝ => -x)
      measurable_neg.aemeasurable
      (by rw [hneg_map]; exact hint_pos.aestronglyMeasurable)
    rw [hneg_map] at hm
    exact hm.symm
  simp_rw [habs]
  rw [integral_add hint_pos hint_neg, heq_neg, ← two_mul, integral_posPart_gaussianReal_zero_one]
  have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
  calc 2 * (Real.sqrt (2 * Real.pi))⁻¹
      = Real.sqrt 4 * Real.sqrt ((2 * Real.pi)⁻¹) := by rw [← h4, Real.sqrt_inv]
    _ = Real.sqrt (4 * (2 * Real.pi)⁻¹) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 / Real.pi) := by congr 1; field_simp; ring

/-- Rotational invariance of the first absolute Gaussian moment: for every $v \in \mathbb{R}^D$,
$\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[|\langle g, v\rangle|] = \|v\|\sqrt{2/\pi}$. -/
theorem integral_abs_inner_stdGaussian {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    ∫ g, |⟪g, v⟫| ∂(stdGaussian D) = ‖v‖ * Real.sqrt (2 / Real.pi) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin D)) := innerSL ℝ v
  have hL_apply : ∀ g : EuclideanSpace ℝ (Fin D), |⟪g, v⟫| = |L g| := by
    intro g; rw [real_inner_comm]; rfl
  have hL_norm : ‖L‖ = ‖v‖ := innerSL_apply_norm ℝ v
  have hmap : (stdGaussian D).map L =
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => ‖v‖ * x) := by
    rw [stdGaussian_eq_probStdGaussian, ProbabilityTheory.IsGaussian.map_eq_gaussianReal L,
      ProbabilityTheory.integral_strongDual_stdGaussian,
      ProbabilityTheory.variance_dual_stdGaussian, hL_norm,
      ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.coe_toNNReal']
  have hint_abs1 : Integrable (fun x : ℝ => |x|) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.IsGaussian.integrable_id (μ := ProbabilityTheory.gaussianReal 0 1)).norm
  have hint_abs_map : Integrable (fun y : ℝ => |y|) ((stdGaussian D).map L) := by
    rw [hmap]
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    have hcongr : ((fun y : ℝ => |y|) ∘ fun x : ℝ => ‖v‖ * x) =
        fun x : ℝ => ‖v‖ * |x| := by
      ext x; simp [abs_mul]
    rw [hcongr]
    exact hint_abs1.const_mul ‖v‖
  simp_rw [hL_apply]
  rw [← integral_map L.continuous.aemeasurable hint_abs_map.aestronglyMeasurable, hmap,
    integral_map (by fun_prop) (by rw [← hmap]; exact hint_abs_map.aestronglyMeasurable)]
  have hscale : ∀ x : ℝ, |‖v‖ * x| = ‖v‖ * |x| := fun x => by
    rw [abs_mul, _root_.abs_of_nonneg (norm_nonneg v)]
  simp_rw [hscale]
  rw [integral_const_mul, integral_abs_gaussianReal_zero_one]

theorem integrable_abs_inner_stdGaussian {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun g => |⟪g, v⟫|) (stdGaussian D) := by
  have hid : Integrable (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (stdGaussian D) := ProbabilityTheory.IsGaussian.integrable_id
  refine (hid.norm.const_mul ‖v‖).mono'
    (continuous_id.inner continuous_const).abs.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs, abs_abs, mul_comm]
    exact abs_real_inner_le_norm g v

/-- Exact projection width of a two-site pair: $w_{\{a,b\}}(u) = |\langle u, a - b\rangle|$. -/
theorem projWidth_pair {D : ℕ} (a b u : EuclideanSpace ℝ (Fin D)) :
    projWidth {a, b} (by simp) u = |⟪u, a - b⟫| := by
  have hmax : ∀ p q : ℝ, max p q + max (-p) (-q) = |p - q| := by
    intro p q
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  unfold projWidth supportFun
  simp only [Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
    inner_neg_left, inner_sub_right]
  exact hmax ⟪u, a⟫ ⟪u, b⟫

/-- **Wire / Segment Exactness (`meanWidth_pair`)**: the Gaussian mean width of a two-site set
$\{a, b\} \subset \mathbb{R}^D$ equals the Euclidean distance $\|a - b\|$. -/
theorem meanWidth_pair {D : ℕ} (a b : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a, b} (by simp) = ‖a - b‖ := by
  rw [meanWidth_eq_projWidth_integral]
  simp_rw [projWidth_pair]
  rw [integral_abs_inner_stdGaussian]
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  calc Real.sqrt (Real.pi / 2) * (‖a - b‖ * Real.sqrt (2 / Real.pi))
      = ‖a - b‖ * (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) := by ring
    _ = ‖a - b‖ := by rw [hprod, mul_one]

/-- **Pointwise Triangle Projection Identity**: for any three points $a, b, c \in \mathbb{R}^D$ and
any direction $u$, the projection width of $\{a, b, c\}$ equals half the sum of the absolute edge
projections. -/
theorem projWidth_triangle {D : ℕ} (a b c u : EuclideanSpace ℝ (Fin D)) :
    projWidth {a, b, c} (by simp) u =
      (|⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫|) / 2 := by
  have hreal : ∀ p q r : ℝ,
      max p (max q r) + max (-p) (max (-q) (-r)) = (|p - q| + |q - r| + |r - p|) / 2 := by
    intro p q r
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  unfold projWidth supportFun
  simp only [Finset.sup'_insert, Finset.insert_nonempty, Finset.singleton_nonempty,
    Finset.sup'_singleton, inner_neg_left, inner_sub_right]
  exact hreal ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫

/-- **Triangle Half-Perimeter Theorem (`meanWidth_triangle`, OpenAI §5.2 & Fig. 1)**:
for any three sites $a, b, c \in \mathbb{R}^D$, sharing one common bit across $\{a, b, c\}$ has
Gaussian mean width equal to half the perimeter of the triangle:
$W(\{a, b, c\}) = (\|a - b\| + \|b - c\| + \|c - a\|) / 2$. -/
theorem meanWidth_triangle {D : ℕ} (a b c : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a, b, c} (by simp) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  rw [meanWidth_eq_projWidth_integral]
  simp_rw [projWidth_triangle]
  have h1 := integrable_abs_inner_stdGaussian (a - b)
  have h2 := integrable_abs_inner_stdGaussian (b - c)
  have h3 := integrable_abs_inner_stdGaussian (c - a)
  have hint_sum : ∫ g, (|⟪g, a - b⟫| + |⟪g, b - c⟫| + |⟪g, c - a⟫|) ∂(stdGaussian D) =
      (∫ g, |⟪g, a - b⟫| ∂(stdGaussian D)) +
      (∫ g, |⟪g, b - c⟫| ∂(stdGaussian D)) +
      (∫ g, |⟪g, c - a⟫| ∂(stdGaussian D)) := by
    rw [integral_add (f := fun g => |⟪g, a - b⟫| + |⟪g, b - c⟫|) (g := fun g => |⟪g, c - a⟫|)
        (h1.add h2) h3,
      integral_add (f := fun g => |⟪g, a - b⟫|) (g := fun g => |⟪g, b - c⟫|) h1 h2]
  rw [integral_div, hint_sum,
    integral_abs_inner_stdGaussian, integral_abs_inner_stdGaussian,
    integral_abs_inner_stdGaussian]
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hp : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [hp, Real.sqrt_one]
  calc Real.sqrt (Real.pi / 2) *
        ((‖a - b‖ * Real.sqrt (2 / Real.pi) + ‖b - c‖ * Real.sqrt (2 / Real.pi) +
          ‖c - a‖ * Real.sqrt (2 / Real.pi)) / 2)
      = ((‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2) *
          (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) := by ring
    _ = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by rw [hprod, mul_one]

private lemma not_sameRay_of_not_collinear {D : ℕ}
    {a b c : EuclideanSpace ℝ (Fin D)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D)))) :
    ¬ SameRay ℝ (a - b) (b - c) := by
  intro hsr
  apply hnc
  have hb_mem : b ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D))) := by simp
  rw [collinear_iff_of_mem hb_mem]
  rcases hsr.exists_eq_smul with ⟨v, r₁, r₂, _, _, _, hab, hbc⟩
  refine ⟨v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hpa | hpb | hpc
  · rw [hpa]
    refine ⟨r₁, ?_⟩
    rw [vadd_eq_add, ← hab, sub_add_cancel]
  · rw [hpb]
    exact ⟨0, by simp⟩
  · rw [hpc]
    refine ⟨-r₂, ?_⟩
    rw [vadd_eq_add, neg_smul, ← hbc]
    abel

/-- **Strict Separation on Non-Collinear Triangles (OpenAI Fig. 1)**:
on any non-collinear triangle $\{a, b, c\} \subset \mathbb{R}^D$, the shared-record cost
$W(\{a, b, c\})$ is strictly greater than every pairwise wire length and strictly less than the sum
of the three independent edge wires $\|a - b\| + \|b - c\| + \|c - a\|$. -/
theorem meanWidth_triangle_strict {D : ℕ} {a b c : EuclideanSpace ℝ (Fin D)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D)))) :
    max (max ‖a - b‖ ‖b - c‖) ‖c - a‖ < meanWidth {a, b, c} (by simp) ∧
      meanWidth {a, b, c} (by simp) < ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
  have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set (EuclideanSpace ℝ (Fin D))) := by
    intro h
    apply hnc
    refine h.subset ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set (EuclideanSpace ℝ (Fin D))) := by
    intro h
    apply hnc
    refine h.subset ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hlt1 : ‖c - a‖ < ‖a - b‖ + ‖b - c‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  have hlt2 : ‖a - b‖ < ‖b - c‖ + ‖c - a‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc_bca)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  have hlt3 : ‖b - c‖ < ‖c - a‖ + ‖a - b‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc_cab)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  rw [meanWidth_triangle]
  refine ⟨?_, by linarith⟩
  rw [max_lt_iff, max_lt_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end GaussianMeanWidth

/-!
## Section 4: Spectral Flat Rigidity and the Convex-Hull Observer-Duplication Dichotomy (§5.1–5.2)
-/

section FlatRigidityAndConvexHull

/-- Minkowski sum $K + L = \{x + y \mid x \in K,\, y \in L\}$ of finite site sets in
$\mathbb{R}^D$. -/
noncomputable def minkowskiSum {D : ℕ}
    (K L : Finset (EuclideanSpace ℝ (Fin D))) : Finset (EuclideanSpace ℝ (Fin D)) :=
  (K ×ˢ L).image fun p => p.1 + p.2

@[simp]
lemma mem_minkowskiSum {D : ℕ}
    {K L : Finset (EuclideanSpace ℝ (Fin D))} {z : EuclideanSpace ℝ (Fin D)} :
    z ∈ minkowskiSum K L ↔ ∃ x ∈ K, ∃ y ∈ L, x + y = z := by
  simp only [minkowskiSum, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

lemma minkowskiSum_nonempty {D : ℕ}
    {K L : Finset (EuclideanSpace ℝ (Fin D))} (hK : K.Nonempty) (hL : L.Nonempty) :
    (minkowskiSum K L).Nonempty :=
  (hK.product hL).image _

lemma minkowskiSum_assoc {D : ℕ}
    (A B C : Finset (EuclideanSpace ℝ (Fin D))) :
    minkowskiSum (minkowskiSum A B) C = minkowskiSum A (minkowskiSum B C) := by
  ext z
  simp only [mem_minkowskiSum]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

/-- Axiomatization of a homogeneous, translation-invariant spectral shared-record cost $\delta$ on
a Euclidean flat $\mathbb{R}^D$ (capturing Lemma 5.1, Proposition 5.2, and §5.2 of OpenAI 2026). -/
structure IsFlatRecordCost {D : ℕ}
    (δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ) : Prop where
  /-- Invariance under common translation $S \mapsto S + v$. -/
  translate_inv : ∀ (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
      (v : EuclideanSpace ℝ (Fin D)),
      δ (S.image (· + v)) (hS.image _) = δ S hS
  /-- Positive homogeneity under dilation $S \mapsto t \cdot S$ for $t \ge 0$. -/
  homog_nonneg : ∀ (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
      {t : ℝ}, 0 ≤ t → δ (S.image (t • ·)) (hS.image _) = t * δ S hS
  /-- Wire exactness: a two-site binary wire costs the Euclidean distance between its endpoints. -/
  pair_eq_norm : ∀ a b : EuclideanSpace ℝ (Fin D), δ {a, b} (by simp) = ‖a - b‖
  /-- Monotonicity under subset inclusion (discarding observer copies cannot increase cost). -/
  mono : ∀ {A B : Finset (EuclideanSpace ℝ (Fin D))} (hA : A.Nonempty) (hB : B.Nonempty),
      A ⊆ B → δ A hA ≤ δ B hB
  /-- Intersecting submodularity (Proposition 5.2): $\delta(A \cup B) + \delta(A \cap B) \le
  \delta(A) + \delta(B)$ whenever $A \cap B \neq \emptyset$. -/
  submodular_inter : ∀ {A B : Finset (EuclideanSpace ℝ (Fin D))}
      (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty),
      δ (A ∪ B) (hA.mono Finset.subset_union_left) + δ (A ∩ B) hAB ≤ δ A hA + δ B hB
  /-- Minkowski subadditivity: $\delta(K + L) \le \delta(K) + \delta(L)$. -/
  minkowski_subadd : ∀ (K L : Finset (EuclideanSpace ℝ (Fin D)))
      (hK : K.Nonempty) (hL : L.Nonempty),
      δ (minkowskiSum K L) (minkowskiSum_nonempty hK hL) ≤ δ K hK + δ L hL
  /-- Triangle half-perimeter upper bound (from progression-free corner restriction). -/
  triangle_le : ∀ a b c : EuclideanSpace ℝ (Fin D),
      δ {a, b, c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2

/-- `meanWidth` is monotone under subset inclusion. -/
theorem meanWidth_mono {D : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsub : A ⊆ B) :
    meanWidth A hA ≤ meanWidth B hB := by
  unfold meanWidth
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine integral_mono (integrable_supportFun A hA) (integrable_supportFun B hB) fun g => ?_
  exact Finset.sup'_mono (fun x => ⟪g, x⟫) hsub hA

/-- `meanWidth` satisfies intersecting submodularity: $W(A \cup B) + W(A \cap B) \le W(A) + W(B)$
whenever $A \cap B \neq \emptyset$. -/
theorem meanWidth_submodular_inter {D : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty) :
    meanWidth (A ∪ B) (hA.mono Finset.subset_union_left) + meanWidth (A ∩ B) hAB ≤
      meanWidth A hA + meanWidth B hB := by
  have hpt : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g + supportFun (A ∩ B) hAB g ≤
        supportFun A hA g + supportFun B hB g := by
    intro g
    obtain ⟨x, hx, hxmax⟩ :=
      Finset.exists_mem_eq_sup' (hA.mono Finset.subset_union_left) (fun z => ⟪g, z⟫)
    obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_sup' hAB (fun z => ⟪g, z⟫)
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have h1 : supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g ≤ supportFun A hA g := by
        rw [supportFun, hxmax]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hxA
      have h2 : supportFun (A ∩ B) hAB g ≤ supportFun B hB g := by
        rw [supportFun, hymin]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hyB
      linarith
    · have h1 : supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g ≤ supportFun B hB g := by
        rw [supportFun, hxmax]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hxB
      have h2 : supportFun (A ∩ B) hAB g ≤ supportFun A hA g := by
        rw [supportFun, hymin]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hyA
      linarith
  unfold meanWidth
  rw [← mul_add, ← mul_add,
    ← integral_add (integrable_supportFun _ _) (integrable_supportFun _ _),
    ← integral_add (integrable_supportFun _ _) (integrable_supportFun _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact integral_mono
    ((integrable_supportFun _ _).add (integrable_supportFun _ _))
    ((integrable_supportFun _ _).add (integrable_supportFun _ _)) hpt

/-- `meanWidth` is exact-additive under Minkowski addition: $W(K + L) = W(K) + W(L)$. -/
theorem meanWidth_minkowskiSum {D : ℕ}
    (K L : Finset (EuclideanSpace ℝ (Fin D))) (hK : K.Nonempty) (hL : L.Nonempty) :
    meanWidth (minkowskiSum K L) (minkowskiSum_nonempty hK hL) =
      meanWidth K hK + meanWidth L hL := by
  have hsup : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (minkowskiSum K L) (minkowskiSum_nonempty hK hL) g =
        supportFun K hK g + supportFun L hL g := by
    intro g
    apply le_antisymm
    · unfold supportFun
      rw [Finset.sup'_le_iff]
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_minkowskiSum.mp hz
      rw [inner_add_right]
      exact add_le_add (Finset.le_sup' (fun u => ⟪g, u⟫) hx)
        (Finset.le_sup' (fun u => ⟪g, u⟫) hy)
    · obtain ⟨x₀, hx₀, hx_eq⟩ := Finset.exists_mem_eq_sup' hK (fun u => ⟪g, u⟫)
      obtain ⟨y₀, hy₀, hy_eq⟩ := Finset.exists_mem_eq_sup' hL (fun u => ⟪g, u⟫)
      have hmem : x₀ + y₀ ∈ minkowskiSum K L := mem_minkowskiSum.mpr ⟨x₀, hx₀, y₀, hy₀, rfl⟩
      unfold supportFun
      rw [hx_eq, hy_eq, ← inner_add_right]
      exact Finset.le_sup' (fun u => ⟪g, u⟫) hmem
  unfold meanWidth
  simp_rw [hsup]
  rw [integral_add (integrable_supportFun K hK) (integrable_supportFun L hL), mul_add]

/-- **Model witness (`meanWidth_isFlatRecordCost`)**: Gaussian mean width satisfies every axiom of
`IsFlatRecordCost` in every dimension $D$. -/
theorem meanWidth_isFlatRecordCost (D : ℕ) :
    IsFlatRecordCost (D := D) (fun S hS => meanWidth S hS) where
  translate_inv := meanWidth_translate
  homog_nonneg _ hS _ ht := meanWidth_smul_nonneg _ hS ht
  pair_eq_norm := meanWidth_pair
  mono hA hB hsub := meanWidth_mono hA hB hsub
  submodular_inter hA hB hAB := meanWidth_submodular_inter hA hB hAB
  minkowski_subadd K L hK hL := (meanWidth_minkowskiSum K L hK hL).le
  triangle_le a b c := (meanWidth_triangle a b c).le

/-- **OpenAI §5.2 Segment Additivity (`flatRecordCost_add_segment`)**:
for any `IsFlatRecordCost` $\delta$, any nonempty finite $K \subset \mathbb{R}^D$, and any vector
$v \in \mathbb{R}^D$, Minkowski addition of the segment $\{0, v\}$ increases $\delta$ by $\|v\|$:
$\delta(K + \{0, v\}) = \delta(K) + \|v\|$. -/
theorem flatRecordCost_add_segment {D : ℕ}
    {δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ}
    (hδ : IsFlatRecordCost δ)
    (K : Finset (EuclideanSpace ℝ (Fin D))) (hK : K.Nonempty)
    (v : EuclideanSpace ℝ (Fin D)) :
    δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) = δ K hK + ‖v‖ := by
  have hle : δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) ≤ δ K hK + ‖v‖ := by
    calc δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp))
        ≤ δ K hK + δ {0, v} (by simp) := hδ.minkowski_subadd K {0, v} hK (by simp)
      _ = δ K hK + ‖(0 : EuclideanSpace ℝ (Fin D)) - v‖ := by rw [hδ.pair_eq_norm]
      _ = δ K hK + ‖v‖ := by simp
  apply le_antisymm hle
  let chain : ℕ → Finset (EuclideanSpace ℝ (Fin D)) := fun m =>
    (Finset.range (m + 1)).biUnion fun j => K.image (· + (j : ℝ) • v)
  have hchain_ne : ∀ m : ℕ, (chain m).Nonempty := by
    intro m
    obtain ⟨x₀, hx₀⟩ := hK
    refine ⟨x₀, Finset.mem_biUnion.mpr ⟨0, by simp, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨x₀, hx₀, by simp⟩
  have htele : ∀ m : ℕ,
      δ (chain m) (hchain_ne m) ≤
        δ K hK + (m : ℝ) * (δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) - δ K hK) := by
    intro m
    induction m with
    | zero =>
        have hc0 : chain 0 = K := by
          ext z
          simp [chain]
        have heq : δ (chain 0) (hchain_ne 0) = δ K hK := by
          congr 1
        rw [heq]
        simp
    | succ m ih =>
        let Bm := (minkowskiSum K {0, v}).image (· + (m : ℝ) • v)
        have hBm_ne : Bm.Nonempty := (minkowskiSum_nonempty hK (by simp)).image _
        have hBm_cost : δ Bm hBm_ne =
            δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) :=
          hδ.translate_inv _ _ _
        let Km := K.image (· + (m : ℝ) • v)
        have hKm_ne : Km.Nonempty := hK.image _
        have hKm_cost : δ Km hKm_ne = δ K hK := hδ.translate_inv K hK ((m : ℝ) • v)
        have hKm_sub_chain : Km ⊆ chain m := by
          intro z hz
          exact Finset.mem_biUnion.mpr ⟨m, by simp, hz⟩
        have hKm_sub_Bm : Km ⊆ Bm := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          refine Finset.mem_image.mpr ⟨x + 0, ?_, by simp⟩
          exact mem_minkowskiSum.mpr ⟨x, hx, 0, by simp, rfl⟩
        have hKm_sub_inter : Km ⊆ chain m ∩ Bm :=
          Finset.subset_inter hKm_sub_chain hKm_sub_Bm
        have hinter_ne : (chain m ∩ Bm).Nonempty := hKm_ne.mono hKm_sub_inter
        have hunion_eq : chain m ∪ Bm = chain (m + 1) := by
          ext z
          simp only [Finset.mem_union, chain, Bm, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_image, mem_minkowskiSum]
          constructor
          · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩)
            · exact ⟨j, by omega, x, hx, rfl⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy0 | hyv
              · rw [hy0]; exact ⟨m, by omega, x, hx, by simp⟩
              · rw [hyv]
                refine ⟨m + 1, by omega, x, hx, ?_⟩
                push_cast
                rw [add_smul, one_smul]
                abel
          · rintro ⟨j, hj, x, hx, rfl⟩
            by_cases hjm : j < m + 1
            · exact Or.inl ⟨j, hjm, x, hx, rfl⟩
            · have hj_eq : j = m + 1 := by omega
              subst hj_eq
              refine Or.inr ⟨x + v, ⟨x, hx, v, by simp, rfl⟩, ?_⟩
              push_cast
              rw [add_smul, one_smul]
              abel
        have hsubmod := hδ.submodular_inter (hchain_ne m) hBm_ne hinter_ne
        have hinter_ge : δ K hK ≤ δ (chain m ∩ Bm) hinter_ne := by
          rw [← hKm_cost]
          exact hδ.mono hKm_ne hinter_ne hKm_sub_inter
        have hunion_cost : δ (chain (m + 1)) (hchain_ne (m + 1)) =
            δ (chain m ∪ Bm) ((hchain_ne m).mono Finset.subset_union_left) := by
          congr 1
          exact hunion_eq.symm
        rw [hunion_cost, Nat.cast_add, Nat.cast_one]
        linarith
  have hlower : ∀ m : ℕ, (m : ℝ) * ‖v‖ ≤ δ (chain m) (hchain_ne m) := by
    intro m
    obtain ⟨x₀, hx₀⟩ := hK
    have hsub : ({x₀, x₀ + (m : ℝ) • v} : Finset (EuclideanSpace ℝ (Fin D))) ⊆ chain m := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz1 | hz2
      · rw [hz1]
        exact Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_image.mpr ⟨x₀, hx₀, by simp⟩⟩
      · rw [hz2]
        exact Finset.mem_biUnion.mpr ⟨m, by simp, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
    calc (m : ℝ) * ‖v‖
        = ‖(m : ℝ) • v‖ := by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
      _ = ‖x₀ - (x₀ + (m : ℝ) • v)‖ := by rw [sub_add_cancel_left, norm_neg]
      _ = δ {x₀, x₀ + (m : ℝ) • v} (by simp) := (hδ.pair_eq_norm _ _).symm
      _ ≤ δ (chain m) (hchain_ne m) := hδ.mono (by simp) (hchain_ne m) hsub
  set d := δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) - δ K hK
  have harch : ∀ m : ℕ, (m : ℝ) * (‖v‖ - d) ≤ δ K hK := by
    intro m
    linarith [hlower m, htele m]
  by_contra hlt
  push Not at hlt
  have hgap : 0 < ‖v‖ - d := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (δ K hK / (‖v‖ - d))
  have hgt : δ K hK < (m : ℝ) * (‖v‖ - d) := (div_lt_iff₀ hgap).mp hm
  linarith [harch m]

private lemma triangle_plus_neg_eq_three_segments {D : ℕ}
    (a b c : EuclideanSpace ℝ (Fin D)) :
    minkowskiSum {a, b, c} {-a, -b, -c} =
      minkowskiSum (minkowskiSum {0, a - b} {0, b - c}) {0, c - a} := by
  ext z
  simp only [mem_minkowskiSum, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hxa | hxb | hxc, y, hya | hyb | hyc, rfl⟩
    · rw [hxa, hya]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxa, hyb]; exact ⟨a - b, ⟨a - b, Or.inr rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxa, hyc]; exact ⟨a - c, ⟨a - b, Or.inr rfl, b - c, Or.inr rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxb, hya]; exact ⟨b - c, ⟨0, Or.inl rfl, b - c, Or.inr rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxb, hyb]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxb, hyc]; exact ⟨b - c, ⟨0, Or.inl rfl, b - c, Or.inr rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxc, hya]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxc, hyb]; exact ⟨a - b, ⟨a - b, Or.inr rfl, 0, Or.inl rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxc, hyc]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
  · rintro ⟨_, ⟨u, hu0 | hu1, v, hv0 | hv1, rfl⟩, w, hw0 | hw1, rfl⟩
    · rw [hu0, hv0, hw0]; exact ⟨a, Or.inl rfl, -a, Or.inl rfl, by abel⟩
    · rw [hu0, hv0, hw1]; exact ⟨c, Or.inr (Or.inr rfl), -a, Or.inl rfl, by abel⟩
    · rw [hu0, hv1, hw0]; exact ⟨b, Or.inr (Or.inl rfl), -c, Or.inr (Or.inr rfl), by abel⟩
    · rw [hu0, hv1, hw1]; exact ⟨b, Or.inr (Or.inl rfl), -a, Or.inl rfl, by abel⟩
    · rw [hu1, hv0, hw0]; exact ⟨a, Or.inl rfl, -b, Or.inr (Or.inl rfl), by abel⟩
    · rw [hu1, hv0, hw1]; exact ⟨c, Or.inr (Or.inr rfl), -b, Or.inr (Or.inl rfl), by abel⟩
    · rw [hu1, hv1, hw0]; exact ⟨a, Or.inl rfl, -c, Or.inr (Or.inr rfl), by abel⟩
    · rw [hu1, hv1, hw1]; exact ⟨a, Or.inl rfl, -a, Or.inl rfl, by abel⟩

/-- **OpenAI §5.2 Triangle Half-Perimeter Rigidity (`flatRecordCost_triangle_eq_half_perim`)**:
every `IsFlatRecordCost` $\delta$ is uniquely forced on triangles to equal half the perimeter:
$\delta(\{a, b, c\}) = (\|a - b\| + \|b - c\| + \|c - a\|) / 2$, proved via the Minkowski
zonogon decomposition $T + (-T) = \{0, a - b\} + \{0, b - c\} + \{0, c - a\}$. -/
theorem flatRecordCost_triangle_eq_half_perim {D : ℕ}
    {δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ}
    (hδ : IsFlatRecordCost δ)
    (a b c : EuclideanSpace ℝ (Fin D)) :
    δ {a, b, c} (by simp) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  let S₁ : Finset (EuclideanSpace ℝ (Fin D)) := {0, a - b}
  let S₂ : Finset (EuclideanSpace ℝ (Fin D)) := minkowskiSum S₁ {0, b - c}
  let S₃ : Finset (EuclideanSpace ℝ (Fin D)) := minkowskiSum S₂ {0, c - a}
  have hS₁ : δ S₁ (by simp [S₁]) = ‖a - b‖ := by
    change δ {0, a - b} _ = ‖a - b‖
    rw [hδ.pair_eq_norm, zero_sub, norm_neg]
  have hS₂ : δ S₂ (minkowskiSum_nonempty (by simp [S₁]) (by simp)) = ‖a - b‖ + ‖b - c‖ := by
    rw [flatRecordCost_add_segment hδ S₁ (by simp [S₁]) (b - c), hS₁]
  have hS₃ : δ S₃ (minkowskiSum_nonempty (minkowskiSum_nonempty (by simp [S₁]) (by simp))
      (by simp)) = ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
    rw [flatRecordCost_add_segment hδ S₂ (minkowskiSum_nonempty (by simp [S₁]) (by simp)) (c - a),
      hS₂]
  have hsum_eq : δ (minkowskiSum {a, b, c} {-a, -b, -c})
      (minkowskiSum_nonempty (by simp) (by simp)) = ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
    have heq : minkowskiSum {a, b, c} {-a, -b, -c} = S₃ :=
      triangle_plus_neg_eq_three_segments a b c
    have hcongr : δ (minkowskiSum {a, b, c} {-a, -b, -c})
        (minkowskiSum_nonempty (by simp) (by simp)) =
        δ S₃ (minkowskiSum_nonempty (minkowskiSum_nonempty (by simp [S₁]) (by simp)) (by simp)) := by
      congr 1
    rw [hcongr, hS₃]
  have hsub : δ (minkowskiSum {a, b, c} {-a, -b, -c})
      (minkowskiSum_nonempty (by simp) (by simp)) ≤
      δ {a, b, c} (by simp) + δ {-a, -b, -c} (by simp) :=
    hδ.minkowski_subadd {a, b, c} {-a, -b, -c} (by simp) (by simp)
  have ht1 : δ {a, b, c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 :=
    hδ.triangle_le a b c
  have ht2 : δ {-a, -b, -c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
    have h := hδ.triangle_le (-a) (-b) (-c)
    have hn1 : ‖-a - -b‖ = ‖a - b‖ := by rw [show -a - -b = -(a - b) by abel, norm_neg]
    have hn2 : ‖-b - -c‖ = ‖b - c‖ := by rw [show -b - -c = -(b - c) by abel, norm_neg]
    have hn3 : ‖-c - -a‖ = ‖c - a‖ := by rw [show -c - -a = -(c - a) by abel, norm_neg]
    rwa [hn1, hn2, hn3] at h
  linarith

/-! ### The Convex-Hull Shared-Record Duplication Dichotomy -/

/-- Adding a new observer site $z \in \mathbb{R}^D$ never decreases the Gaussian mean width of an
existing nonempty observer set $I$. -/
theorem meanWidth_le_meanWidth_insert {D : ℕ}
    (I : Finset (EuclideanSpace ℝ (Fin D))) (hI : I.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    meanWidth I hI ≤ meanWidth (insert z I) (Finset.insert_nonempty z I) :=
  meanWidth_mono hI (Finset.insert_nonempty z I) (Finset.subset_insert z I)

/-- **Convex-Hull Observer-Duplication Dichotomy (`meanWidth_insert_eq_iff_mem_convexHull`)**:
for every dimension $D$, every nonempty finite set of observer sites $I \subset \mathbb{R}^D$, and
every candidate new observer site $z \in \mathbb{R}^D$, duplicating a shared classical record onto
$z$ incurs zero additional Gaussian mean-width cost if and only if $z$ lies in the convex hull of
$I$:
$$W(I \cup \{z\}) = W(I) \iff z \in \operatorname{conv}(I).$$ -/
theorem meanWidth_insert_eq_iff_mem_convexHull {D : ℕ}
    (I : Finset (EuclideanSpace ℝ (Fin D))) (hI : I.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    meanWidth (insert z I) (Finset.insert_nonempty z I) = meanWidth I hI ↔
      z ∈ convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D))) := by
  constructor
  · intro heq
    by_contra hz
    have hconv : Convex ℝ (convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D)))) :=
      convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D)))) :=
      (I.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hI_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hz
    let u₀ : EuclideanSpace ℝ (Fin D) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm f
    have hu₀_eval : ∀ x : EuclideanSpace ℝ (Fin D), ⟪u₀, x⟫ = f x :=
      fun _ => InnerProductSpace.toDual_symm_apply
    have hsup_lt : supportFun I hI u₀ < u := by
      unfold supportFun
      rw [Finset.sup'_lt_iff]
      intro x hx
      rw [hu₀_eval]
      exact hI_lt x (subset_convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D))) hx)
    have hz_gt : u < ⟪u₀, z⟫ := by rwa [hu₀_eval]
    have hins_ge : ⟪u₀, z⟫ ≤ supportFun (insert z I) (Finset.insert_nonempty z I) u₀ :=
      Finset.le_sup' (fun x => ⟪u₀, x⟫) (Finset.mem_insert_self z I)
    let φ : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun g => supportFun (insert z I) (Finset.insert_nonempty z I) g - supportFun I hI g
    have hφ_cont : Continuous φ :=
      (continuous_supportFun _ _).sub (continuous_supportFun _ _)
    have hφ_int : Integrable φ (stdGaussian D) :=
      (integrable_supportFun _ _).sub (integrable_supportFun _ _)
    have hφ_nonneg : 0 ≤ φ := fun g =>
      sub_nonneg.mpr (Finset.sup'_mono (fun x => ⟪g, x⟫) (Finset.subset_insert z I) hI)
    have hφ_pos_u₀ : φ u₀ ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le (hsup_lt.trans hz_gt) hins_ge)).ne'
    have hint_pos : 0 < ∫ g, φ g ∂(stdGaussian D) :=
      integral_pos_of_integrable_nonneg_ne_zero hφ_cont hφ_int hφ_nonneg hφ_pos_u₀
    have hdiff : meanWidth (insert z I) (Finset.insert_nonempty z I) - meanWidth I hI =
        Real.sqrt (2 * Real.pi) * ∫ g, φ g ∂(stdGaussian D) := by
      unfold meanWidth φ
      rw [integral_sub (integrable_supportFun _ _) (integrable_supportFun _ _), mul_sub]
    have hpos_mw : 0 < meanWidth (insert z I) (Finset.insert_nonempty z I) - meanWidth I hI := by
      rw [hdiff]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hint_pos
    linarith
  · intro hz
    have hsup_eq : ∀ g : EuclideanSpace ℝ (Fin D),
        supportFun (insert z I) (Finset.insert_nonempty z I) g = supportFun I hI g := by
      intro g
      let H : Set (EuclideanSpace ℝ (Fin D)) := {x | ⟪g, x⟫ ≤ supportFun I hI g}
      have hH_conv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change ⟪g, x⟫ ≤ supportFun I hI g at hx
        change ⟪g, y⟫ ≤ supportFun I hI g at hy
        change ⟪g, a • x + b • y⟫ ≤ supportFun I hI g
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * ⟪g, x⟫ + b * ⟪g, y⟫
            ≤ a * supportFun I hI g + b * supportFun I hI g :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = (a + b) * supportFun I hI g := by ring
          _ = supportFun I hI g := by rw [hab, one_mul]
      have hI_sub : (I : Set (EuclideanSpace ℝ (Fin D))) ⊆ H :=
        fun x hx => Finset.le_sup' (fun y => ⟪g, y⟫) hx
      have hz_le : ⟪g, z⟫ ≤ supportFun I hI g := convexHull_min hI_sub hH_conv hz
      unfold supportFun
      rw [Finset.sup'_insert]
      exact max_eq_right hz_le
    unfold meanWidth
    simp_rw [hsup_eq]

end FlatRigidityAndConvexHull

end SOA.Quantum

/-! ### Axiom Verification on Headline Theorems -/

#print axioms SOA.Quantum.PartyTensor.wire_twoQubit_expectation_eq_phiPlus
#print axioms SOA.Quantum.PartyTensor.restricts_wire_trans
#print axioms SOA.Quantum.PartyTensor.restricts_wire_of_mem
#print axioms SOA.Quantum.PartyTensor.restricts_sharedRecord_insert
#print axioms SOA.Quantum.flatteningRank_isSpectralPoint
#print axioms SOA.Quantum.cut_geomMean_not_additive
#print axioms SOA.Quantum.cut_metric_violates_cat0
#print axioms SOA.Quantum.wireDist_triangle
#print axioms SOA.Quantum.wireDist_le_recordPrice
#print axioms SOA.Quantum.recordPrice_insert_le
#print axioms SOA.Quantum.recordPrice_le_sum_tree
#print axioms SOA.Quantum.price_sharedRecord_eq
#print axioms SOA.Quantum.extContract_mul_extWedge_add
#print axioms SOA.Quantum.extContract_mul_extWedge_add_ring
#print axioms SOA.Quantum.meanWidth_eq_projWidth_integral
#print axioms SOA.Quantum.meanWidth_translate
#print axioms SOA.Quantum.meanWidth_smul_nonneg
#print axioms SOA.Quantum.meanWidth_singleton
#print axioms SOA.Quantum.meanWidth_pair
#print axioms SOA.Quantum.meanWidth_triangle
#print axioms SOA.Quantum.meanWidth_triangle_strict
#print axioms SOA.Quantum.meanWidth_isFlatRecordCost
#print axioms SOA.Quantum.flatRecordCost_add_segment
#print axioms SOA.Quantum.flatRecordCost_triangle_eq_half_perim
#print axioms SOA.Quantum.meanWidth_le_meanWidth_insert
#print axioms SOA.Quantum.meanWidth_insert_eq_iff_mem_convexHull
