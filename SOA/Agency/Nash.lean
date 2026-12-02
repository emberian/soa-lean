import SOA.Topology.Brouwer
import Mathlib.Tactic.Push

set_option autoImplicit false

/-!
# Finite Normal-Form Games and Nash's Equilibrium Existence Theorem

Formalizes finite `n`-player normal-form games, mixed-strategy profiles, unilateral deviation
payoffs, Nash equilibria, and Nash's (1951) equilibrium existence theorem proved directly from
our combinatorial Kuhn–Brouwer theorem (`SOA.Topology.Brouwer`), depending only on
`SOA.Topology.Brouwer` and Mathlib.

## Main definitions

* `FiniteGame n Act`: an `n`-player normal-form game with pure action sets `Act i`.
* `IsMixedProfile σ`: a profile of probability distributions over each player's pure actions.
* `expectedPayoff G σ i`, `unilateralPayoff G σ i a_i`: expected and pure-deviation payoffs.
* `IsNashEquilibrium G σ`: no player can strictly improve expected payoff by unilateral deviation.

## Main results

* `expectedPayoff_eq_sum_unilateral`: linearity of expected payoff in player `i`'s mixed strategy.
* `isNashEquilibrium_iff_mixed`: equivalence between pure and mixed unilateral deviation conditions.
* `exists_nashEquilibrium`: **Nash's Theorem (1951)** — every finite `n`-player game with nonempty
  action sets admits a mixed-strategy Nash equilibrium.

## References

* J. F. Nash, *Non-Cooperative Games*, Annals of Mathematics 54(2) (1951), 286–295.
-/

open Finset

namespace SOA.Agency

open SOA.Topology

/-- A finite `n`-player normal-form game with pure strategy sets `Act i` and payoffs `payoff a i`. -/
structure FiniteGame (n : ℕ) (Act : Fin n → Type*) where
  payoff : (∀ i : Fin n, Act i) → Fin n → ℝ

/-- A mixed-strategy profile `σ` assigns a probability distribution on `Act i` to each player `i`. -/
def IsMixedProfile {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (σ : ∀ i : Fin n, Act i → ℝ) : Prop :=
  (∀ i a, 0 ≤ σ i a) ∧ (∀ i, ∑ a : Act i, σ i a = 1)

/-- Expected payoff `u_i(σ)` of player `i` under independent mixed-strategy profile `σ`. -/
noncomputable def expectedPayoff {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) (σ : ∀ i : Fin n, Act i → ℝ) (i : Fin n) : ℝ :=
  ∑ a : (∀ j : Fin n, Act j), (∏ j : Fin n, σ j (a j)) * G.payoff a i

/-- Expected payoff `u_i(a_i, σ_{-i})` when player `i` unilaterally deviates to pure action `a_i`. -/
noncomputable def unilateralPayoff {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) (σ : ∀ i : Fin n, Act i → ℝ) (i : Fin n) (a_i : Act i) : ℝ :=
  letI : DecidableEq (Act i) := Classical.decEq (Act i)
  expectedPayoff G (Function.update σ i (fun b => if b = a_i then 1 else 0)) i

theorem unilateralPayoff_eq_sum_erase {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) (σ : ∀ i : Fin n, Act i → ℝ) (i : Fin n) (a_i : Act i) :
    letI : DecidableEq (Act i) := Classical.decEq (Act i)
    unilateralPayoff G σ i a_i =
      ∑ a : (∀ j : Fin n, Act j),
        (if a i = a_i then 1 else 0) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.payoff a i := by
  let : DecidableEq (Act i) := Classical.decEq (Act i)
  simp only [unilateralPayoff, expectedPayoff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hup_i : Function.update σ i (fun b => if b = a_i then (1 : ℝ) else 0) i (a i) =
      if a i = a_i then 1 else 0 := by simp
  have hup_rest : ∏ j ∈ Finset.univ.erase i,
      Function.update σ i (fun b => if b = a_i then (1 : ℝ) else 0) j (a j) =
      ∏ j ∈ Finset.univ.erase i, σ j (a j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hup_i, hup_rest]

theorem expectedPayoff_eq_sum_unilateral {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) (σ : ∀ i : Fin n, Act i → ℝ) (i : Fin n) :
    expectedPayoff G σ i = ∑ a_i : Act i, σ i a_i * unilateralPayoff G σ i a_i := by
  let : DecidableEq (Act i) := Classical.decEq (Act i)
  simp only [unilateralPayoff_eq_sum_erase, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [expectedPayoff]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∑ x : Act i,
      σ i x * ((if a i = x then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.payoff a i) =
      σ i (a i) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.payoff a i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a i))]
    have h0 : ∀ x ∈ Finset.univ.erase (a i),
        σ i x * ((if a i = x then (1 : ℝ) else 0) *
          (∏ j ∈ Finset.univ.erase i, σ j (a j)) * G.payoff a i) = 0 := by
      intro x hx
      have hne : a i ≠ x := (Finset.ne_of_mem_erase hx).symm
      simp [hne]
    rw [Finset.sum_eq_zero h0, add_zero]
    simp [mul_assoc]
  rw [hterm, Finset.mul_prod_erase Finset.univ (fun j => σ j (a j)) (Finset.mem_univ i)]

/-- **Nash Equilibrium** of a finite `n`-player game: a mixed profile `σ` in which no player `i` can
strictly improve expected payoff by unilaterally deviating to any pure action `a_i : Act i`. -/
def IsNashEquilibrium {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) (σ : ∀ i : Fin n, Act i → ℝ) : Prop :=
  IsMixedProfile σ ∧
    ∀ (i : Fin n) (a_i : Act i), unilateralPayoff G σ i a_i ≤ expectedPayoff G σ i

/-- Characterization of Nash equilibrium against arbitrary mixed deviations `τ_i`. -/
theorem isNashEquilibrium_iff_mixed {n : ℕ} {Act : Fin n → Type*} [∀ i, Fintype (Act i)]
    (G : FiniteGame n Act) {σ : ∀ i : Fin n, Act i → ℝ} (hσ : IsMixedProfile σ) :
    IsNashEquilibrium G σ ↔
      ∀ (i : Fin n) (τ_i : Act i → ℝ),
        (∀ a, 0 ≤ τ_i a) → ∑ a, τ_i a = 1 →
        expectedPayoff G (Function.update σ i τ_i) i ≤ expectedPayoff G σ i := by
  have hunil_upd : ∀ (i : Fin n) (τ_i : Act i → ℝ) (a_i : Act i),
      unilateralPayoff G (Function.update σ i τ_i) i a_i = unilateralPayoff G σ i a_i := by
    intro i τ_i a_i
    simp [unilateralPayoff]
  constructor
  · rintro ⟨_, hpure⟩ i τ_i hτ0 hτ1
    rw [expectedPayoff_eq_sum_unilateral G (Function.update σ i τ_i) i]
    simp only [Function.update_self, hunil_upd]
    calc ∑ a_i : Act i, τ_i a_i * unilateralPayoff G σ i a_i
        ≤ ∑ a_i : Act i, τ_i a_i * expectedPayoff G σ i :=
          Finset.sum_le_sum fun a_i _ => mul_le_mul_of_nonneg_left (hpure i a_i) (hτ0 a_i)
      _ = expectedPayoff G σ i := by rw [← Finset.sum_mul, hτ1, one_mul]
  · intro hmix
    refine ⟨hσ, fun i a_i => ?_⟩
    let : DecidableEq (Act i) := Classical.decEq (Act i)
    exact hmix i (fun b => if b = a_i then 1 else 0)
      (fun b => by split_ifs <;> norm_num)
      (by simp)

/-- **Nash's Theorem (`exists_nashEquilibrium`, Nash 1951)**: every finite `n`-player game with
nonempty action sets admits a mixed-strategy Nash equilibrium, proved directly from our
combinatorial Kuhn–Brouwer theorem (`exists_fixedPoint_pi_icc` + `cubeToSimplex_retract`). -/
theorem exists_nashEquilibrium {n : ℕ} {Act : Fin n → Type*}
    [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)] (G : FiniteGame n Act) :
    ∃ σ : ∀ i : Fin n, Act i → ℝ, IsNashEquilibrium G σ := by
  classical
  let ι := Σ i : Fin n, Act i
  let a₀ : ∀ i : Fin n, Act i := fun i => Classical.arbitrary (Act i)
  let profOf : (ι → Set.Icc (0 : ℝ) 1) → (∀ i : Fin n, Act i → ℝ) :=
    fun x i a => (cubeToSimplex (a₀ i) (fun b => x ⟨i, b⟩) a : ℝ)
  have hprof_cont : ∀ (i : Fin n) (a : Act i), Continuous (fun x => profOf x i a) := by
    intro i a
    have hslice : Continuous (fun x : ι → Set.Icc (0 : ℝ) 1 => fun b : Act i => x ⟨i, b⟩) :=
      continuous_pi fun b => continuous_apply (⟨i, b⟩ : ι)
    exact continuous_subtype_val.comp ((continuous_apply a).comp
      ((continuous_cubeToSimplex (a₀ i)).comp hslice))
  have hexp_cont : ∀ (i : Fin n), Continuous (fun x => expectedPayoff G (profOf x) i) := by
    intro i
    refine continuous_finsetSum _ fun a _ => ?_
    exact (continuous_finsetProd _ fun j _ => hprof_cont j (a j)).mul continuous_const
  have hunil_cont : ∀ (i : Fin n) (a_i : Act i),
      Continuous (fun x => unilateralPayoff G (profOf x) i a_i) := by
    intro i a_i
    simp only [unilateralPayoff_eq_sum_erase]
    refine continuous_finsetSum _ fun a _ => ?_
    exact (continuous_const.mul (continuous_finsetProd _ fun j _ => hprof_cont j (a j))).mul
      continuous_const
  let gain : (ι → Set.Icc (0 : ℝ) 1) → ∀ i : Fin n, Act i → ℝ :=
    fun x i a => max 0 (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i)
  have hgain_nn : ∀ x i a, 0 ≤ gain x i a := fun _ _ _ => le_max_left 0 _
  have hgain_cont : ∀ i a, Continuous (fun x => gain x i a) := fun i a =>
    continuous_const.max ((hunil_cont i a).sub (hexp_cont i))
  have hprof_nn : ∀ x i a, 0 ≤ profOf x i a :=
    fun x i a => (cubeToSimplex (a₀ i) (fun b => x ⟨i, b⟩) a).2.1
  have hprof_sum : ∀ x i, ∑ a : Act i, profOf x i a = 1 :=
    fun x i => sum_cubeToSimplex (a₀ i) (fun b => x ⟨i, b⟩)
  let nashMap : (ι → Set.Icc (0 : ℝ) 1) → (ι → Set.Icc (0 : ℝ) 1) :=
    fun x ⟨i, a⟩ =>
      let num := profOf x i a + gain x i a
      let den := 1 + ∑ b : Act i, gain x i b
      have hden_pos : 0 < den :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun b _ => hgain_nn x i b)
      have hnum_le : num ≤ den := by
        have h1 : profOf x i a ≤ 1 :=
          (cubeToSimplex (a₀ i) (fun b => x ⟨i, b⟩) a).2.2
        have h2 : gain x i a ≤ ∑ b : Act i, gain x i b :=
          Finset.single_le_sum (fun b _ => hgain_nn x i b) (Finset.mem_univ a)
        linarith
      ⟨num / den, div_nonneg (add_nonneg (hprof_nn x i a) (hgain_nn x i a)) hden_pos.le,
        (div_le_one hden_pos).2 hnum_le⟩
  have hnash_cont : Continuous nashMap := by
    refine continuous_pi fun ⟨i, a⟩ => continuous_iff_continuousAt.2 fun x => tendsto_subtype_rng.2 ?_
    have hnum_c : Continuous (fun y => profOf y i a + gain y i a) :=
      (hprof_cont i a).add (hgain_cont i a)
    have hden_c : Continuous (fun y => (1 : ℝ) + ∑ b : Act i, gain y i b) :=
      continuous_const.add (continuous_finsetSum _ fun b _ => hgain_cont i b)
    have hden_ne : ∀ y, (1 : ℝ) + ∑ b : Act i, gain y i b ≠ 0 := fun y =>
      (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun b _ => hgain_nn y i b)).ne'
    exact (hnum_c.div hden_c hden_ne).tendsto x
  obtain ⟨x, hx⟩ := exists_fixedPoint_pi_icc nashMap hnash_cont
  have hx_sum : ∀ i : Fin n, ∑ a : Act i, (x ⟨i, a⟩ : ℝ) = 1 := by
    intro i
    have hfix_a : ∀ a : Act i, (x ⟨i, a⟩ : ℝ) =
        (profOf x i a + gain x i a) / (1 + ∑ b : Act i, gain x i b) := by
      intro a
      exact (congrArg (fun z : ι → Set.Icc (0 : ℝ) 1 => (z ⟨i, a⟩ : ℝ)) hx).symm
    simp only [hfix_a, ← Finset.sum_div, Finset.sum_add_distrib, hprof_sum x i]
    have hden_ne : (1 : ℝ) + ∑ b : Act i, gain x i b ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun b _ => hgain_nn x i b)).ne'
    exact div_self hden_ne
  have hprof_eq : ∀ (i : Fin n) (a : Act i), profOf x i a = (x ⟨i, a⟩ : ℝ) := by
    intro i a
    have hret := cubeToSimplex_retract (a₀ i) (hx_sum i)
    exact congrArg (fun z : Act i → Set.Icc (0 : ℝ) 1 => (z a : ℝ)) hret
  refine ⟨profOf x, ⟨fun i a => hprof_nn x i a, fun i => hprof_sum x i⟩, fun i a_i => ?_⟩
  set S := ∑ b : Act i, gain x i b
  have hgain_eq : ∀ a : Act i, gain x i a = profOf x i a * S := by
    intro a
    have h := congrArg (fun z : ι → Set.Icc (0 : ℝ) 1 => (z ⟨i, a⟩ : ℝ)) hx
    change (profOf x i a + gain x i a) / (1 + S) = (x ⟨i, a⟩ : ℝ) at h
    rw [← hprof_eq i a] at h
    have hden_pos : 0 < 1 + S :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun b _ => hgain_nn x i b)
    have hmul := (div_eq_iff hden_pos.ne').1 h
    linarith
  have hS_zero : S = 0 := by
    by_contra hSne
    have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun b _ => hgain_nn x i b) (Ne.symm hSne)
    have hw_zero : ∑ a : Act i,
        profOf x i a * (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← expectedPayoff_eq_sum_unilateral,
        ← Finset.sum_mul, hprof_sum x i, one_mul, sub_self]
    have hterm_nn : ∀ a : Act i,
        0 ≤ profOf x i a * (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i) := by
      intro a
      rcases (hprof_nn x i a).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · have hg_pos : 0 < gain x i a := by rw [hgain_eq a]; exact mul_pos hpos hS_pos
        have hdiff_pos : 0 < unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i := by
          dsimp [gain] at hg_pos
          rcases max_cases (0 : ℝ)
            (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · linarith
        exact mul_nonneg hpos.le hdiff_pos.le
    obtain ⟨a_pos, _, ha_pos⟩ : ∃ a ∈ (Finset.univ : Finset (Act i)), 0 < profOf x i a := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ a : Act i, profOf x i a ≤ 0 :=
        (Finset.sum_le_sum hall).trans (by simp)
      linarith [hprof_sum x i]
    have hg_pos : 0 < gain x i a_pos := by rw [hgain_eq a_pos]; exact mul_pos ha_pos hS_pos
    have hdiff_pos : 0 < unilateralPayoff G (profOf x) i a_pos - expectedPayoff G (profOf x) i := by
      dsimp [gain] at hg_pos
      rcases max_cases (0 : ℝ)
        (unilateralPayoff G (profOf x) i a_pos - expectedPayoff G (profOf x) i) with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    have hsum_pos : 0 < ∑ a : Act i,
        profOf x i a * (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i) :=
      Finset.sum_pos' (fun a _ => hterm_nn a) ⟨a_pos, Finset.mem_univ _, mul_pos ha_pos hdiff_pos⟩
    linarith
  have hg0 : gain x i a_i = 0 := by rw [hgain_eq a_i, hS_zero, mul_zero]
  have hle : unilateralPayoff G (profOf x) i a_i - expectedPayoff G (profOf x) i ≤ gain x i a_i :=
    le_max_right 0 _
  linarith

end SOA.Agency
