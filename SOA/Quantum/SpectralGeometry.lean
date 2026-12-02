import SOA.Bell.Tsirelson
import SOA.LinearAlgebra.RankFactorization
import SOA.Quantum.QubitGates
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Asymptotic Spectrum of Multipartite Quantum Tensors and Entanglement-Cut Rank

Multipartite tensors, local linear restrictions, Strassen's asymptotic spectrum, bipartite
entanglement-cut matrix ranks, the four-site square counterexamples, and the calculus of
logarithmic spectral prices, following Part I (§§1.1, 2.1–2.2) of:

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026).

(Field-agnostic matrix rank factorization lives in `SOA.LinearAlgebra.RankFactorization`,
fermionic exterior-algebra CAR / Fock-space projectors live in `SOA.Quantum.FermionicFock`, and
Euclidean Gaussian mean width / convex-hull rigidity live in `SOA.Quantum.GaussianMeanWidth`.)

## Main Definitions and Theorems

* `PartyTensor K J`: multipartite tensors over a field `K` indexed by a finite party set `J`, with
  `zero`, `one`, `tensorProd` (`⊗`), `directSum` (`⊕`), `sharedRecord S q` ($\Delta_S(q)$), and
  `wire a b q` ($E_{ab}(q) = \Delta_{\{a,b\}}(q)$, connected to `phiPlusVec` and `SOA.Bell.phiPlus`
  via `wire_twoQubit_scaled_eq_phiPlusVec` and `wire_twoQubit_expectation_eq_phiPlus`).
* `PartyTensor.Restricts X Y`: local linear transformations (`L : ∀ j, Matrix _ _ K`), proved to be
  a preorder satisfying wire routing (`restricts_wire_trans`), subset marginalization
  (`restricts_wire_of_mem`), and coherent record broadcasting (`restricts_sharedRecord_insert`).
* `SpectralPoint K J`: Strassen's asymptotic spectrum points, proved non-vacuous via bipartite
  entanglement-cut matrix rank (`flatteningRank_isSpectralPoint`), with the general splitting rank
  theorem `flatteningRank_sharedRecord_of_split` specializing immediately to
  `flatteningRank_univ_diag` and `flatteningRank_wire_of_sep_left`.
* **§1.1 Four-Site Square Counterexamples**: `cut_geomMean_not_additive` and
  `cut_metric_violates_cat0`.
* **Calculus of Spectral Prices**: `price`, `wireDist`, `recordPrice`, pseudometric axioms
  (`wireDist_nonneg`, `wireDist_self`, `wireDist_comm`, `wireDist_triangle`), diameter and
  spanning-tree bounds (`wireDist_le_recordPrice`, `recordPrice_insert_le`,
  `recordPrice_le_sum_tree`), and alphabet scaling (`price_sharedRecord_eq`).
-/

namespace SOA.Quantum

open Matrix Finset
open scoped Kronecker

/-! ## Section 1: Multipartite Tensors, Local Linear Restrictions, and Spectral Points -/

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

/-- Scaling `wire 0 1 2` over `ℂ` by `1 / √2` equals the shared Bell state vector `phiPlusVec`. -/
theorem wire_twoQubit_scaled_eq_phiPlusVec (p : Fin 2 × Fin 2) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (wire (K := ℂ) (0 : Fin 2) (1 : Fin 2) 2).coeff (twoQubitIdx p) =
      phiPlusVec p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [wire_twoQubit_coeff, phiPlusVec, phiPlusVecReal]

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

/-! ### Entanglement-Cut Matrix Flattening and Rank -/

section FlatteningRank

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

/-- General entanglement-cut rank of `PartyTensor.sharedRecord S q` over any field `K`: whenever a
cut `C` splits `S` (`(S ∩ C).Nonempty` and `(S \ C).Nonempty`), `flatteningRank C` equals `q`. -/
theorem flatteningRank_sharedRecord_of_split {C S : Finset J}
    (hIn : (S ∩ C).Nonempty) (hOut : (S \ C).Nonempty) (q : ℕ) :
    flatteningRank (K := K) C (PartyTensor.sharedRecord S q) = q := by
  classical
  obtain ⟨j₁, hj₁⟩ := hIn
  obtain ⟨hj₁S, hj₁C⟩ := Finset.mem_inter.mp hj₁
  obtain ⟨j₂, hj₂⟩ := hOut
  obtain ⟨hj₂S, hj₂C⟩ := Finset.mem_sdiff.mp hj₂
  have hj₂Cc : j₂ ∈ complCut C := Finset.mem_compl.mpr hj₂C
  let d := (PartyTensor.sharedRecord (K := K) S q).dim
  have hd_mem : ∀ j ∈ S, d j = q := fun j hj => by simp [d, PartyTensor.sharedRecord, hj]
  have hd_notMem : ∀ j ∉ S, d j = 1 := fun j hj => by simp [d, PartyTensor.sharedRecord, hj]
  let V : Matrix (CutIndex C d) (Fin q) K :=
    fun row s => if ∀ j : C, j.1 ∈ S → (row j).1 = s.1 then 1 else 0
  let W : Matrix (Fin q) (CutIndex (complCut C) d) K :=
    fun s col => if ∀ j : complCut C, j.1 ∈ S → (col j).1 = s.1 then 1 else 0
  have hVW : flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) = V * W := by
    ext row col
    rw [Matrix.mul_apply, flatteningMatrix, PartyTensor.sharedRecord_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : ∀ j : C, j.1 ∈ S → (row j).1 = s.1
    · by_cases h2 : ∀ j : complCut C, j.1 ∈ S → (col j).1 = s.1
      · have hall : ∀ j ∈ S, (mergeCutIndex C row col j).1 = s.1 := by
          intro j hjS
          by_cases hjC : j ∈ C
          · simpa [mergeCutIndex, hjC] using h1 ⟨j, hjC⟩ hjS
          · simpa [mergeCutIndex, hjC] using h2 ⟨j, Finset.mem_compl.mpr hjC⟩ hjS
        have hprod : (∏ j : J,
            if _ : j ∈ S then
              (if (mergeCutIndex C row col j).1 = s.1 then (1 : K) else 0) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          by_cases hjS : j ∈ S <;> simp [hjS, hall j]
        rw [hprod]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
      · have h2' := h2
        push Not at h2'
        obtain ⟨⟨j, hjCc⟩, hjS, hne⟩ := h2'
        have hjC : j ∉ C := Finset.mem_compl.mp hjCc
        have h0 : (∏ j' : J,
            if _ : j' ∈ S then
              (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hjC, hjS, hne])
        rw [h0]
        dsimp only [V, W]
        split_ifs <;> first | tauto | simp
    · have h1' := h1
      push Not at h1'
      obtain ⟨⟨j, hjC⟩, hjS, hne⟩ := h1'
      have h0 : (∏ j' : J,
          if _ : j' ∈ S then
            (if (mergeCutIndex C row col j').1 = s.1 then (1 : K) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mergeCutIndex, hjC, hjS, hne])
      rw [h0]
      dsimp only [V]
      split_ifs <;> first | tauto | simp
  let rowPick : Fin q → CutIndex C d := fun s j =>
    if hjS : j.1 ∈ S then ⟨s.1, by rw [hd_mem j.1 hjS]; exact s.2⟩
    else ⟨0, by rw [hd_notMem j.1 hjS]; exact Nat.zero_lt_one⟩
  let colPick : Fin q → CutIndex (complCut C) d := fun s j =>
    if hjS : j.1 ∈ S then ⟨s.1, by rw [hd_mem j.1 hjS]; exact s.2⟩
    else ⟨0, by rw [hd_notMem j.1 hjS]; exact Nat.zero_lt_one⟩
  let L : Matrix (Fin q) (CutIndex C d) K := fun s row => if row = rowPick s then 1 else 0
  let R : Matrix (CutIndex (complCut C) d) (Fin q) K :=
    fun col s => if col = colPick s then 1 else 0
  have hLV : L * V = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (rowPick s₁)]
    · simp only [L, V, ↓reduceIte, one_mul, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        have hall : ∀ j : C, j.1 ∈ S → (rowPick s₁ j).1 = s₁.1 := fun j hj => by
          simp [rowPick, hj]
        split_ifs
        all_goals tauto
      · have hn : ¬ ∀ j : C, j.1 ∈ S → (rowPick s₁ j).1 = s₂.1 := fun hall =>
          hs (Fin.ext (by simpa [rowPick, hj₁S] using hall ⟨j₁, hj₁C⟩ hj₁S))
        split_ifs
        tauto
    · intro row _ hne; simp [L, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hWR : W * R = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (colPick s₂)]
    · simp only [W, R, ↓reduceIte, mul_one, Matrix.one_apply]
      by_cases hs : s₁ = s₂
      · subst hs
        have hall : ∀ j : complCut C, j.1 ∈ S → (colPick s₁ j).1 = s₁.1 := fun j hj => by
          simp [colPick, hj]
        split_ifs
        all_goals tauto
      · have hn : ¬ ∀ j : complCut C, j.1 ∈ S → (colPick s₂ j).1 = s₁.1 := fun hall =>
          hs (Fin.ext (by simpa [colPick, hj₂S] using (hall ⟨j₂, hj₂Cc⟩ hj₂S).symm))
        split_ifs
        tauto
    · intro col _ hne; simp [R, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hr : (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank = q := by
    apply le_antisymm
    · calc (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank
          = (V * W).rank := by rw [hVW]
        _ ≤ V.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin q) := Matrix.rank_le_card_width _
        _ = q := Fintype.card_fin q
    · have hid : L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) * R = 1 := by
        rw [hVW]
        calc L * (V * W) * R = (L * V) * (W * R) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hLV, hWR, mul_one]
      calc q = Fintype.card (Fin q) := (Fintype.card_fin q).symm
        _ = (1 : Matrix (Fin q) (Fin q) K).rank := Matrix.rank_one.symm
        _ = (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q) * R).rank := by
            rw [hid]
        _ ≤ (L * flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank :=
            Matrix.rank_mul_le_left _ _
        _ ≤ (flatteningMatrix C (PartyTensor.sharedRecord (K := K) S q)).rank :=
            Matrix.rank_mul_le_right _ _
  simp [flatteningRank, hr]

/-- Specialization of `flatteningRank_sharedRecord_of_split` to `S = Finset.univ`. -/
theorem flatteningRank_univ_diag {C : Finset J} (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) (r : ℕ) :
    flatteningRank (K := K) C (PartyTensor.sharedRecord Finset.univ r) = r := by
  obtain ⟨j, hj⟩ := hCc
  exact flatteningRank_sharedRecord_of_split (by simpa using hC)
    ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.mem_compl.mp hj⟩⟩ r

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
entanglement-cut rank `q` (corollary of `flatteningRank_sharedRecord_of_split` for `S = {a, b}`). -/
theorem flatteningRank_wire_of_sep_left {C : Finset J} {a b : J}
    (ha : a ∈ C) (hb : b ∉ C) (q : ℕ) :
    flatteningRank (K := K) C (PartyTensor.wire a b q) = q :=
  flatteningRank_sharedRecord_of_split
    ⟨a, Finset.mem_inter.mpr ⟨by simp, ha⟩⟩
    ⟨b, Finset.mem_sdiff.mpr ⟨by simp, hb⟩⟩ q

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

/-! ## Section 2: Calculus of Spectral Prices -/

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

end SOA.Quantum

#print axioms SOA.Quantum.PartyTensor.wire_twoQubit_scaled_eq_phiPlusVec
#print axioms SOA.Quantum.PartyTensor.wire_twoQubit_expectation_eq_phiPlus
#print axioms SOA.Quantum.PartyTensor.restricts_wire_trans
#print axioms SOA.Quantum.PartyTensor.restricts_wire_of_mem
#print axioms SOA.Quantum.PartyTensor.restricts_sharedRecord_insert
#print axioms SOA.Quantum.flatteningRank_sharedRecord_of_split
#print axioms SOA.Quantum.flatteningRank_isSpectralPoint
#print axioms SOA.Quantum.cut_geomMean_not_additive
#print axioms SOA.Quantum.cut_metric_violates_cat0
#print axioms SOA.Quantum.wireDist_triangle
#print axioms SOA.Quantum.wireDist_le_recordPrice
#print axioms SOA.Quantum.recordPrice_insert_le
#print axioms SOA.Quantum.recordPrice_le_sum_tree
#print axioms SOA.Quantum.price_sharedRecord_eq
