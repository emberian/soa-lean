import SOA.Agency.Chronological
import SOA.Solomonoff.Convergence
import SOA.Solomonoff.Merging.Semimeasure

/-!
# Reflective Oracles, Reflective Solomonoff Induction, and Grain-of-Truth Equilibria

Classical game theory and Universal Artificial Intelligence face a shared self-referential barrier:
when embedded decision-makers can simulate or model one another as ordinary parts of their
environment, deterministic prediction triggers Kleene-type liar and Matching Pennies
diagonalizations, while classical Solomonoff induction `M U` cannot belong to the computable
hypothesis class it dominates.

This module develops the formal resolution via **reflective oracles**:

1. **Combinatorial Kuhn–Sperner Lemma and `m`-Dimensional Brouwer Fixed-Point Theorem**
   (`odd_card_panchromatic_kuhnSimplex`, `exists_panchromatic_kuhnSimplex`,
   `exists_fixedPoint_iccCube`, `exists_fixedPoint_pi_icc`, `cubeToSimplex_retract`):
   A self-contained combinatorial parity proof of Kuhn's cubical Sperner lemma on subdivided grids
   `(Fin m → Fin (N + 1))`, yielding the `m`-dimensional Brouwer fixed-point theorem on `[0, 1]^m`
   and on finite products of probability simplices without external fixed-point axioms.
2. **Probabilistic Oracle Machines and Fallenstein–Taylor Reflective Oracles**
   (`OracleCmd`, `acceptProb`, `rejectProb`, `IsReflectiveOracle`, `reflective_liar_eq_half`,
   `no_deterministic_reflective_oracle`, `exists_reflectiveOracleOn_extending`,
   `exists_reflectiveOracle`):
   Turing-complete probabilistic oracle machines driven by `Nat.Partrec.Code`, Kleene diagonal
   impossibility for `{0, 1}`-valued deterministic oracles, forced `1 / 2` randomization on the
   self-referential liar query, and unconditional existence of reflective oracles via finite-subset
   Brouwer fixed points and Tychonoff compactness on `Query → Set.Icc (0 : ℝ) 1`.
3. **Reflective Completion and Reflective Solomonoff Induction**
   (`completedProb`, `completedMeasure`, `reflectiveM`, `reflectiveChronM`,
   `reflectiveM_dominates_completed`, `reflectiveM_dominates_semimeasure`,
   `ae_mergesAlong_reflectiveM`, `sum_expectedSqError_reflectiveM_le`,
   `sum_expectedSqBlockDist_reflectiveM_le`, `sum_expectedSqIntervalDist_le`):
   Binary-search reflective completion turning arbitrary probabilistic oracle machines into proper
   measures, universal dominance of the reflective mixture `reflectiveM O` over all `O`-oracle
   environments (including environments containing reflective agents), Blackwell–Dubins multi-step
   merging, `k`-step Pinsker regret bounds, and Kusum's incomplete-model interval projection bound.
4. **Reflective Causal Decision Theory, Nash Equilibria, and Multi-Agent Grain of Truth**
   (`no_pure_matching_pennies_nash`, `no_computable_matching_pennies_best_responder`,
   `no_computable_symmetric_grain_of_truth`,
   `no_deterministic_repeated_matching_pennies_equilibrium`, `exists_nashEquilibrium`,
   `reflective_cdt_optimal`, `reflective_agents_play_nash`, `exists_reflective_nash`,
   `reflective_matching_pennies_eq_half`, `grain_of_truth_in_reflectiveM`,
   `isChronMeasure_subjEnv`, `dual_subjEnv_eq_marginal`, `reflectiveGrainPrior`,
   `grain_of_truth_in_reflectiveGrainPrior`, `kalai_lehrer_repeated_game_regret_le`,
   `sum_prob_not_epsBestResponse_le`, `reflective_grain_of_truth`,
   `ae_mergesAlong_reflective_game`):
   Classical deterministic/computable Matching Pennies obstructions, general finite-game Nash
   existence via Nash's (1951) map, Fallenstein–Taylor embedded reflective Nash equilibria via
   mutually quined `Code` agents, and Leike–Taylor–Fallenstein's reflective grain-of-truth priors
   with quantitative `ε`-Nash regret bounds and almost-sure Blackwell–Dubins merging along play.

## References

* B. Fallenstein, J. Taylor, P. F. Christiano, *Reflective Oracles: A Foundation for Classical
  Game Theory*, arXiv:1508.04145 (2015).
* J. Leike, J. Taylor, B. Fallenstein, *A Formal Solution to the Grain of Truth Problem*, UAI 2016,
  arXiv:1609.05058 (2016).
* D. Kusum, *Solomonoff Induction with Reflective Oracles*, arXiv:2611.14454 (2026).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-! ## 1. Cubical Kuhn–Sperner Lemma and `m`-Dimensional Brouwer Fixed-Point Theorem -/

section KuhnBrouwer

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  suffices h : ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even t.card from
    h s.card s rfl hmem hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hcard htmem htinv htne
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := f x
      have hy : y ∈ t := htmem x hx
      have hyx : y ≠ x := htne x hx
      set t' := (t.erase y).erase x
      have hx_er : x ∈ t.erase y := Finset.mem_erase.2 ⟨hyx.symm, hx⟩
      have hcard' : t'.card + 2 = t.card := by
        have h1 : (t.erase y).card + 1 = t.card := Finset.card_erase_add_one hy
        have h2 : t'.card + 1 = (t.erase y).card := Finset.card_erase_add_one hx_er
        omega
      have ht'mem : ∀ z ∈ t', f z ∈ t' := by
        intro z hz
        have hz1 : z ≠ x := (Finset.mem_erase.1 hz).1
        have hz2 : z ≠ y := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
        have hzt : z ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hfz_ne_x : f z ≠ x := by
          intro heq
          have : z = y := by rw [← htinv z hzt, heq]
          exact hz2 this
        have hfz_ne_y : f z ≠ y := by
          intro heq
          have : z = x := by rw [← htinv z hzt, heq, htinv x hx]
          exact hz1 this
        exact Finset.mem_erase.2 ⟨hfz_ne_x, Finset.mem_erase.2 ⟨hfz_ne_y, htmem z hzt⟩⟩
      have hsub : ∀ z ∈ t', z ∈ t := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have heven' : Even t'.card :=
        ih t'.card (by omega) t' rfl ht'mem (fun z hz => htinv z (hsub z hz))
          (fun z hz => htne z (hsub z hz))
      rw [← hcard']
      exact heven'.add (by decide)

/-- Index `k : Fin (m + 1)` is a door of `g : Fin (m + 1) → Fin (m + 1)` when the `m` values
`g (k.succAbove r)` cover `{0, …, m - 1}` (`Set.range Fin.castSucc`). -/
def IsLocalDoor {m : ℕ} (g : Fin (m + 1) → Fin (m + 1)) (k : Fin (m + 1)) : Prop :=
  ∀ c : Fin m, ∃ r : Fin m, g (k.succAbove r) = c.castSucc

instance {m : ℕ} (g : Fin (m + 1) → Fin (m + 1)) : DecidablePred (IsLocalDoor g) := by
  unfold IsLocalDoor; infer_instance

/-- If `g : Fin (m + 1) → Fin (m + 1)` is surjective, it has a unique door. -/
theorem card_localDoor_eq_one_of_surjective {m : ℕ} {g : Fin (m + 1) → Fin (m + 1)}
    (hsurj : Function.Surjective g) :
    (Finset.univ.filter (IsLocalDoor g)).card = 1 := by
  obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last m)
  have hmem₀ : IsLocalDoor g k₀ := by
    intro c
    obtain ⟨j, hj⟩ := hsurj c.castSucc
    have hne : j ≠ k₀ := by
      rintro rfl
      exact Fin.castSucc_ne_last c (hj.symm.trans hk₀)
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨r, hj⟩
  have huniq : ∀ k, IsLocalDoor g k → k = k₀ := by
    intro k hk
    by_contra hne
    obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have himg : Finset.univ ⊆ Finset.univ.image (fun r : Fin m => g (k.succAbove r)) := by
      intro y _
      refine Fin.lastCases ?_ ?_ y
      · exact Finset.mem_image.2 ⟨r₀, Finset.mem_univ _, by rw [hr₀, hk₀]⟩
      · intro c
        obtain ⟨r, hr⟩ := hk c
        exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
    have h1 : m + 1 ≤ (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card := by
      simpa using Finset.card_le_card himg
    have h2 : (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card ≤ m := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun r : Fin m => g (k.succAbove r))
    omega
  have heq : Finset.univ.filter (IsLocalDoor g) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq k, fun h => h ▸ hmem₀⟩
  rw [heq, Finset.card_singleton]

/-- If `g : Fin (m + 1) → Fin (m + 1)` is not surjective, its number of doors is even. -/
theorem even_card_localDoor_of_not_surjective {m : ℕ} {g : Fin (m + 1) → Fin (m + 1)}
    (hnsurj : ¬ Function.Surjective g) :
    Even (Finset.univ.filter (IsLocalDoor g)).card := by
  classical
  have hex_partner : ∀ k, IsLocalDoor g k → ∃! j : Fin (m + 1), j ≠ k ∧ g j = g k := by
    intro k hk
    have hne_last : g k ≠ Fin.last m := by
      intro hlast
      apply hnsurj
      intro y
      refine Fin.lastCases ?_ ?_ y
      · exact ⟨k, hlast⟩
      · intro c
        obtain ⟨r, hr⟩ := hk c
        exact ⟨k.succAbove r, hr⟩
    have hex_cast : ∃ d : Fin m, g k = d.castSucc := by
      have hlt : (g k).val < m :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (g k).isLt) (Fin.val_ne_of_ne hne_last)
      exact ⟨⟨(g k).val, hlt⟩, by ext; rfl⟩
    obtain ⟨d, hd⟩ := hex_cast
    have hsub : Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1)) ⊆
        Finset.univ.image (fun r : Fin m => g (k.succAbove r)) := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨r, hr⟩ := hk c
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
    have hcard_cast : (Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1))).card = m := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), Finset.card_fin]
    have hcard_eq : (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card =
        (Finset.univ : Finset (Fin m)).card := by
      apply le_antisymm Finset.card_image_le
      have hle := Finset.card_le_card hsub
      rw [Finset.card_fin]
      omega
    have hinj_r : Function.Injective (fun r : Fin m => g (k.succAbove r)) := by
      have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
      intro r₁ r₂ heq
      exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) heq
    obtain ⟨r₀, hr₀⟩ := hk d
    refine ⟨k.succAbove r₀, ⟨Fin.succAbove_ne k r₀, hr₀.trans hd.symm⟩, ?_⟩
    rintro j ⟨hjk, hjg⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
    congr 1
    exact hinj_r (hjg.trans (hd.trans hr₀.symm))
  let partner : Fin (m + 1) → Fin (m + 1) := fun k =>
    if hk : IsLocalDoor g k then Classical.choose (hex_partner k hk) else k
  have hspec : ∀ {k}, (hk : IsLocalDoor g k) →
      partner k ≠ k ∧ g (partner k) = g k ∧
      ∀ j, j ≠ k → g j = g k → j = partner k := by
    intro k hk
    have h := Classical.choose_spec (hex_partner k hk)
    simp only [partner, dite_eq_left hk]
    exact ⟨h.1.1, h.1.2, fun j hj1 hj2 => h.2 j ⟨hj1, hj2⟩⟩
  refine even_card_of_involution (Finset.univ.filter (IsLocalDoor g)) partner ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
    obtain ⟨r, hr⟩ := hk.2 c
    by_cases heq : k.succAbove r = partner k
    · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_k.symm
      exact ⟨r', by rw [hr', ← hgk, ← heq, hr]⟩
    · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq heq
      exact ⟨r', by rw [hr', hr]⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk' : IsLocalDoor g (partner k) := by
      obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
      intro c
      obtain ⟨r, hr⟩ := hk.2 c
      by_cases heq : k.succAbove r = partner k
      · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_k.symm
        exact ⟨r', by rw [hr', ← hgk, ← heq, hr]⟩
      · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq heq
        exact ⟨r', by rw [hr', hr]⟩
    obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
    obtain ⟨_, _, huniq'⟩ := hspec hk'
    exact (huniq' k hne_k.symm hgk.symm).symm
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact (hspec hk.2).1

/-- A Kuhn `m`-simplex in `{0, …, N}^m` (`Fin m → Fin (N + 1)`). -/
abbrev KuhnSimplex (m N : ℕ) := (Fin m → Fin N) × Equiv.Perm (Fin m)

/-- The `k`-th vertex (`k : Fin (m + 1)`) of a Kuhn `m`-simplex `(base, σ)`. -/
def kuhnVert {m N : ℕ} (s : KuhnSimplex m N) (k : Fin (m + 1)) (i : Fin m) : Fin (N + 1) :=
  ⟨(s.1 i).val + if (s.2.symm i).val < k.val then 1 else 0, by
    have := (s.1 i).isLt
    split_ifs <;> omega⟩

/-- Cubical Kuhn boundary conditions on a grid labeling `L`. -/
structure IsKuhnLabeling {m : ℕ} (N : ℕ) (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) : Prop where
  zero_face : ∀ (v : Fin m → Fin (N + 1)) (i : Fin m), (v i).val = 0 → L v ≠ i.castSucc
  last_face : ∀ (v : Fin m → Fin (N + 1)) (i : Fin m), (v i).val = N → L v ≤ i.castSucc

/-- A Kuhn `m`-simplex is panchromatic when its `m + 1` vertices carry all `m + 1` colors. -/
def IsPanchromatic {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1))
    (s : KuhnSimplex m N) : Prop :=
  Function.Surjective (fun k : Fin (m + 1) => L (kuhnVert s k))

instance {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) :
    DecidablePred (IsPanchromatic L) := by
  intro s
  unfold IsPanchromatic Function.Surjective
  infer_instance

/-- A pair `(s, k)` is a global Kuhn door when `k` is a local door of `j ↦ L (kuhnVert s j)`. -/
def IsKuhnDoor {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1))
    (p : KuhnSimplex m N × Fin (m + 1)) : Prop :=
  IsLocalDoor (fun j => L (kuhnVert p.1 j)) p.2

instance {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) :
    DecidablePred (IsKuhnDoor L) := by
  unfold IsKuhnDoor; infer_instance

/-- Whether `(s, k)` in dimension `m' + 1` is an interior facet. -/
def IsInteriorFacet {m' N : ℕ} (p : KuhnSimplex (m' + 1) N × Fin (m' + 2)) : Prop :=
  (0 < p.2.val ∧ p.2.val < m' + 1) ∨
  (p.2 = 0 ∧ (p.1.1 (p.1.2 0)).val + 1 < N) ∨
  (p.2 = Fin.last (m' + 1) ∧ 0 < (p.1.1 (p.1.2 (Fin.last m'))).val)

instance {m' N : ℕ} : DecidablePred (@IsInteriorFacet m' N) := by
  unfold IsInteriorFacet; infer_instance

/-- Total forward shift across facet `k = 0` (`N ≥ 1`), clamping at `N - 1`. -/
def shiftFwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N) : KuhnSimplex (m' + 1) N :=
  (fun i => if i = s.2 0 then ⟨min ((s.1 i).val + 1) (N - 1), by omega⟩ else s.1 i,
   (finRotate (m' + 1)).trans s.2)

/-- Total backward shift across facet `k = last`. -/
def shiftBwd {m' N : ℕ} (s : KuhnSimplex (m' + 1) N) : KuhnSimplex (m' + 1) N :=
  (fun i => if i = s.2 (Fin.last m') then
      ⟨(s.1 i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s.1 i).isLt⟩
    else s.1 i,
   (finRotate (m' + 1)).symm.trans s.2)

private theorem shiftFwd_verts {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) (r : Fin (m' + 1)) :
    kuhnVert (shiftFwd hN s) ((Fin.last (m' + 1)).succAbove r) =
      kuhnVert s ((0 : Fin (m' + 2)).succAbove r) := by
  ext i
  rw [Fin.succAbove_last, Fin.succAbove_zero]
  simp only [kuhnVert, shiftFwd, Equiv.symm_trans_apply]
  by_cases hi : i = s.2 0
  · subst hi
    simp only [↓reduceIte, Equiv.symm_apply_apply]
    have hrot0 : ((finRotate (m' + 1)).symm 0).val = m' := by
      have heq : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
        (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
      exact congrArg Fin.val heq
    have hmin : min ((s.1 (s.2 0)).val + 1) (N - 1) = (s.1 (s.2 0)).val + 1 := by omega
    have hr : ¬ m' < r.val := by have := r.isLt; omega
    simp only [hrot0, hmin, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, hr, ↓reduceIte,
      Nat.zero_lt_succ]
  · simp only [ite_eq_right hi]
    have hu0 : s.2.symm i ≠ 0 := fun hu => hi ((Equiv.symm_apply_eq s.2).1 hu)
    have hu_pos : 0 < (s.2.symm i).val := Fin.pos_iff_ne_zero.2 hu0
    have hrot_u : ((finRotate (m' + 1)).symm (s.2.symm i)).val = (s.2.symm i).val - 1 := by
      have heq : (finRotate (m' + 1)).symm (s.2.symm i) = ⟨(s.2.symm i).val - 1, by omega⟩ := by
        apply (Equiv.symm_apply_eq _).2
        have hlt : (s.2.symm i).val - 1 < m' := by omega
        have hstep := finRotate_of_lt (n := m') hlt
        convert hstep.symm using 1
        ext; dsimp; omega
      exact congrArg Fin.val heq
    simp only [hrot_u, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

private theorem shiftBwd_shiftFwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) :
    shiftBwd (shiftFwd hN s) = s := by
  rcases s with ⟨base, σ⟩
  have hlast : ((finRotate (m' + 1)).trans σ) (Fin.last m') = σ 0 := by
    change σ (finRotate (m' + 1) (Fin.last m')) = σ 0
    rw [finRotate_last]
  refine Prod.ext ?_ ?_
  · funext i
    ext
    simp only [shiftBwd, shiftFwd, hlast]
    by_cases hi : i = σ 0
    · subst hi
      simp only [↓reduceIte]
      dsimp at h
      omega
    · simp [hi]
  · ext i
    exact congrArg (fun x => (σ x).val) ((finRotate (m' + 1)).apply_symm_apply i)

private theorem shiftFwd_shiftBwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : 0 < (s.1 (s.2 (Fin.last m'))).val) :
    shiftFwd hN (shiftBwd s) = s := by
  rcases s with ⟨base, σ⟩
  have hzero : ((finRotate (m' + 1)).symm.trans σ) 0 = σ (Fin.last m') := by
    have hrot0 : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
      (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
    change σ ((finRotate (m' + 1)).symm 0) = σ (Fin.last m')
    rw [hrot0]
  refine Prod.ext ?_ ?_
  · funext i
    ext
    simp only [shiftFwd, shiftBwd, hzero]
    by_cases hi : i = σ (Fin.last m')
    · subst hi
      simp only [↓reduceIte]
      dsimp at h
      have hlt := (base (σ (Fin.last m'))).isLt
      omega
    · simp [hi]
  · ext i
    exact congrArg (fun x => (σ x).val) ((finRotate (m' + 1)).symm_apply_apply i)

/-- Involution pairing interior facets `(s, k)` in dimension `m' + 1`. -/
def kuhnNeighbor {m' N : ℕ} (hN : 1 ≤ N) (p : KuhnSimplex (m' + 1) N × Fin (m' + 2)) :
    KuhnSimplex (m' + 1) N × Fin (m' + 2) :=
  if hmid : 0 < p.2.val ∧ p.2.val < m' + 1 then
    let a : Fin (m' + 1) := ⟨p.2.val - 1, by omega⟩
    let b : Fin (m' + 1) := ⟨p.2.val, by omega⟩
    ((p.1.1, (Equiv.swap a b).trans p.1.2), p.2)
  else if p.2 = 0 ∧ (p.1.1 (p.1.2 0)).val + 1 < N then
    (shiftFwd hN p.1, Fin.last (m' + 1))
  else if p.2 = Fin.last (m' + 1) ∧ 0 < (p.1.1 (p.1.2 (Fin.last m'))).val then
    (shiftBwd p.1, 0)
  else p

private theorem kuhnNeighbor_verts {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) (r : Fin (m' + 1)) :
    kuhnVert (kuhnNeighbor hN p).1 ((kuhnNeighbor hN p).2.succAbove r) =
      kuhnVert p.1 (p.2.succAbove r) := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  by_cases hmid : 0 < k.val ∧ k.val < m' + 1
  · simp only [kuhnNeighbor, dite_eq_left hmid]
    ext i
    simp only [kuhnVert, Equiv.symm_trans_apply, Equiv.symm_swap]
    set a : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
    set b : Fin (m' + 1) := ⟨k.val, by omega⟩
    have hne : (k.succAbove r).val ≠ k.val := Fin.val_ne_of_ne (Fin.succAbove_ne k r)
    by_cases hua : σ.symm i = a
    · have hsw : (Equiv.swap a b (σ.symm i)).val = k.val := by
        rw [hua, Equiv.swap_apply_left]
      have huval : (σ.symm i).val = k.val - 1 := congrArg Fin.val hua
      simp only [hsw, huval]
      split_ifs <;> omega
    · by_cases hub : σ.symm i = b
      · have hsw : (Equiv.swap a b (σ.symm i)).val = k.val - 1 := by
          rw [hub, Equiv.swap_apply_right]
        have huval : (σ.symm i).val = k.val := congrArg Fin.val hub
        simp only [hsw, huval]
        split_ifs <;> omega
      · have hsw : Equiv.swap a b (σ.symm i) = σ.symm i :=
          Equiv.swap_apply_of_ne_of_ne hua hub
        simp only [hsw]
  · by_cases h0 : k = 0 ∧ (base (σ 0)).val + 1 < N
    · obtain ⟨rfl, h0lt⟩ := h0
      have hnb : kuhnNeighbor hN ((base, σ), 0) = (shiftFwd hN (base, σ), Fin.last (m' + 1)) := by
        unfold kuhnNeighbor
        rw [dite_eq_right hmid, ite_eq_left ⟨rfl, h0lt⟩]
      rw [hnb]
      exact shiftFwd_verts hN (base, σ) h0lt r
    · have hl : k = Fin.last (m' + 1) ∧ 0 < (base (σ (Fin.last m'))).val := by
        rcases hp with hm | h0' | hl'
        · exact absurd hm hmid
        · exact absurd h0' h0
        · exact hl'
      obtain ⟨rfl, hpos⟩ := hl
      have hnb : kuhnNeighbor hN ((base, σ), Fin.last (m' + 1)) = (shiftBwd (base, σ), 0) := by
        unfold kuhnNeighbor
        rw [dite_eq_right hmid, ite_eq_right h0, ite_eq_left ⟨rfl, hpos⟩]
      rw [hnb]
      have hf : ((shiftBwd (base, σ)).1 ((shiftBwd (base, σ)).2 0)).val + 1 < N := by
        have hzero : ((finRotate (m' + 1)).symm.trans σ) 0 = σ (Fin.last m') := by
          have hrot0 : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
            (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
          change σ ((finRotate (m' + 1)).symm 0) = σ (Fin.last m')
          rw [hrot0]
        simp only [shiftBwd, hzero, ↓reduceIte]
        have := (base (σ (Fin.last m'))).isLt
        omega
      have heq := shiftFwd_verts hN (shiftBwd (base, σ)) hf r
      rw [shiftFwd_shiftBwd hN (base, σ) hpos] at heq
      exact heq.symm

private theorem kuhnNeighbor_interior {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) :
    IsInteriorFacet (kuhnNeighbor hN p) ∧
    kuhnNeighbor hN (kuhnNeighbor hN p) = p ∧
    kuhnNeighbor hN p ≠ p := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  by_cases hmid : 0 < k.val ∧ k.val < m' + 1
  · simp only [kuhnNeighbor, dite_eq_left hmid]
    set a : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
    set b : Fin (m' + 1) := ⟨k.val, by omega⟩
    refine ⟨.inl hmid, ?_, ?_⟩
    · refine Prod.ext (Prod.ext rfl ?_) rfl
      ext i
      exact congrArg (fun x => (σ x).val) (Equiv.swap_apply_self a b i)
    · intro heq
      have hperm : (Equiv.swap a b).trans σ = σ := (Prod.mk.inj (Prod.mk.inj heq).1).2
      have hswap : Equiv.swap a b a = a := by
        have := congrArg (fun e : Equiv.Perm (Fin (m' + 1)) => σ.symm (e a)) hperm
        simpa using this
      rw [Equiv.swap_apply_left] at hswap
      have : b.val = a.val := congrArg Fin.val hswap
      dsimp [a, b] at this
      omega
  · by_cases h0 : k = 0 ∧ (base (σ 0)).val + 1 < N
    · obtain ⟨rfl, h0lt⟩ := h0
      have hnb1 : kuhnNeighbor hN ((base, σ), 0) = (shiftFwd hN (base, σ), Fin.last (m' + 1)) := by
        unfold kuhnNeighbor
        rw [dite_eq_right hmid, ite_eq_left ⟨rfl, h0lt⟩]
      rw [hnb1]
      have hlast_not_mid : ¬ (0 < (Fin.last (m' + 1)).val ∧ (Fin.last (m' + 1)).val < m' + 1) := by
        simp [Fin.last]
      have hlast_ne_zero : (Fin.last (m' + 1)) ≠ 0 := Fin.last_pos.ne'
      have h0_neg : ¬ (Fin.last (m' + 1) = 0 ∧
          ((shiftFwd hN (base, σ)).1 ((shiftFwd hN (base, σ)).2 0)).val + 1 < N) :=
        fun hc => hlast_ne_zero hc.1
      have hpos : 0 < ((shiftFwd hN (base, σ)).1
          ((shiftFwd hN (base, σ)).2 (Fin.last m'))).val := by
        have hlast : ((finRotate (m' + 1)).trans σ) (Fin.last m') = σ 0 := by
          change σ (finRotate (m' + 1) (Fin.last m')) = σ 0
          rw [finRotate_last]
        simp only [shiftFwd, hlast, ↓reduceIte]
        omega
      have hl' : Fin.last (m' + 1) = Fin.last (m' + 1) ∧
          0 < ((shiftFwd hN (base, σ)).1 ((shiftFwd hN (base, σ)).2 (Fin.last m'))).val :=
        ⟨rfl, hpos⟩
      refine ⟨.inr (.inr hl'), ?_, ?_⟩
      · unfold kuhnNeighbor
        rw [dite_eq_right hlast_not_mid, ite_eq_right h0_neg, ite_eq_left hl',
          shiftBwd_shiftFwd hN (base, σ) h0lt]
      · intro heq
        exact hlast_ne_zero (Prod.mk.inj heq).2
    · have hl : k = Fin.last (m' + 1) ∧ 0 < (base (σ (Fin.last m'))).val := by
        rcases hp with hm | h0' | hl'
        · exact absurd hm hmid
        · exact absurd h0' h0
        · exact hl'
      obtain ⟨rfl, hpos⟩ := hl
      have hnb1 : kuhnNeighbor hN ((base, σ), Fin.last (m' + 1)) = (shiftBwd (base, σ), 0) := by
        unfold kuhnNeighbor
        rw [dite_eq_right hmid, ite_eq_right h0, ite_eq_left ⟨rfl, hpos⟩]
      rw [hnb1]
      have h0_not_mid : ¬ (0 < (0 : Fin (m' + 2)).val ∧ (0 : Fin (m' + 2)).val < m' + 1) := by simp
      have hf : ((shiftBwd (base, σ)).1 ((shiftBwd (base, σ)).2 0)).val + 1 < N := by
        have hzero : ((finRotate (m' + 1)).symm.trans σ) 0 = σ (Fin.last m') := by
          have hrot0 : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
            (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
          change σ ((finRotate (m' + 1)).symm 0) = σ (Fin.last m')
          rw [hrot0]
        simp only [shiftBwd, hzero, ↓reduceIte]
        have := (base (σ (Fin.last m'))).isLt
        omega
      have h0' : (0 : Fin (m' + 2)) = 0 ∧
          ((shiftBwd (base, σ)).1 ((shiftBwd (base, σ)).2 0)).val + 1 < N := ⟨rfl, hf⟩
      refine ⟨.inr (.inl h0'), ?_, ?_⟩
      · unfold kuhnNeighbor
        rw [dite_eq_right h0_not_mid, ite_eq_left h0',
          shiftFwd_shiftBwd hN (base, σ) hpos]
      · intro heq
        exact Fin.last_pos.ne' (Prod.mk.inj heq).2.symm

/-- Restriction of a `(m' + 1)`-dimensional Kuhn labeling `L` to the top face `v (last m') = N`. -/
def restrictKuhnLabeling {m' N : ℕ} {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) (w : Fin m' → Fin (N + 1)) : Fin (m' + 1) :=
  let v : Fin (m' + 1) → Fin (N + 1) := Fin.snoc w (Fin.last N)
  have hv : (v (Fin.last m')).val = N := by simp [v, Fin.snoc_last]
  have hle : L v ≤ (Fin.last m').castSucc := hL.last_face v (Fin.last m') hv
  ⟨(L v).val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hle)⟩

private theorem castSucc_restrictKuhnLabeling {m' N : ℕ}
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) (w : Fin m' → Fin (N + 1)) :
    (restrictKuhnLabeling hL w).castSucc = L (Fin.snoc w (Fin.last N)) := by
  ext; rfl

private theorem isKuhnLabeling_restrict {m' N : ℕ}
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) :
    IsKuhnLabeling N (restrictKuhnLabeling hL) where
  zero_face w j hj := by
    intro heq
    have hv0 : (Fin.snoc (α := fun _ => Fin (N + 1)) w (Fin.last N) j.castSucc).val = 0 := by
      simpa [Fin.snoc_castSucc] using hj
    have hneq := hL.zero_face (Fin.snoc w (Fin.last N)) j.castSucc hv0
    rw [← castSucc_restrictKuhnLabeling hL w, heq] at hneq
    exact hneq rfl
  last_face w j hj := by
    have hvN : (Fin.snoc (α := fun _ => Fin (N + 1)) w (Fin.last N) j.castSucc).val = N := by
      simpa [Fin.snoc_castSucc] using hj
    have hle := hL.last_face (Fin.snoc w (Fin.last N)) j.castSucc hvN
    rw [← castSucc_restrictKuhnLabeling hL w] at hle
    exact Fin.castSucc_le_castSucc_iff.1 hle

/-- Embed a permutation of `Fin m'` into `Equiv.Perm (Fin (m' + 1))` sending `0 ↦ Fin.last m'`
and `r.succ ↦ (σ₀ r).castSucc`. -/
def liftPermTop {m' : ℕ} (σ₀ : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m' + 1)) where
  toFun := Fin.cases (Fin.last m') (fun r => (σ₀ r).castSucc)
  invFun := Fin.lastCases 0 (fun j => (σ₀.symm j).succ)
  left_inv k := by
    refine Fin.cases ?_ ?_ k
    · simp [Fin.lastCases_last]
    · intro r
      simp [Fin.lastCases_castSucc]
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.lastCases_castSucc]

private theorem liftTopSimplex_verts {m' N : ℕ} (hN : 1 ≤ N) (s₀ : KuhnSimplex m' N)
    (r : Fin (m' + 1)) :
    kuhnVert (Fin.snoc s₀.1 ⟨N - 1, by omega⟩, liftPermTop s₀.2) r.succ =
      Fin.snoc (kuhnVert s₀ r) (Fin.last N) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    simp only [kuhnVert, Fin.snoc_last, liftPermTop, Equiv.coe_fn_symm_mk, Fin.lastCases_last,
      Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
    change N - 1 + 1 = N
    omega
  · intro j
    simp only [kuhnVert, Fin.snoc_castSucc, liftPermTop, Equiv.coe_fn_symm_mk,
      Fin.lastCases_castSucc, Fin.val_succ, Nat.succ_lt_succ_iff]

/-- **Cubical Kuhn–Sperner Parity Theorem**: for every `N ≥ 1` and every Kuhn-admissible labeling
`L` on `Fin m → Fin (N + 1)`, the number of panchromatic Kuhn `m`-simplices is odd. -/
theorem odd_card_panchromatic_kuhnSimplex {N : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ) (L : (Fin m → Fin (N + 1)) → Fin (m + 1)),
      IsKuhnLabeling N L → Odd (Finset.univ.filter (IsPanchromatic L)).card
  | 0, L, _ => by
    have hpan : ∀ s : KuhnSimplex 0 N, IsPanchromatic L s := by
      intro s c
      exact ⟨0, by ext; omega⟩
    have hfilt : Finset.univ.filter (IsPanchromatic L) = (Finset.univ : Finset (KuhnSimplex 0 N)) :=
      Finset.filter_eq_self.2 fun s _ => hpan s
    rw [hfilt, Finset.card_univ]
    have hcard : Fintype.card (KuhnSimplex 0 N) = 1 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]
      simp
    rw [hcard]
    exact odd_one
  | m' + 1, L, hL => by
    classical
    let allDoors : Finset (KuhnSimplex (m' + 1) N × Fin (m' + 2)) :=
      Finset.univ.filter (IsKuhnDoor L)
    have hsum_doors : allDoors.card =
        ∑ s : KuhnSimplex (m' + 1) N,
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card := by
      change (Finset.univ.filter (IsKuhnDoor L)).card = _
      rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rfl
    have hmod_lhs : allDoors.card % 2 = (Finset.univ.filter (IsPanchromatic L)).card % 2 := by
      rw [hsum_doors]
      set pan := Finset.univ.filter (IsPanchromatic L)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsPanchromatic L)]
      have hpan_sum : ∑ s ∈ pan,
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card = pan.card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun s hs => ?_
        exact card_localDoor_eq_one_of_surjective (Finset.mem_filter.1 hs).2
      have hnpan_even : Even (∑ s ∈ Finset.univ.filter (fun s => ¬ IsPanchromatic L s),
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card) := by
        refine Finset.even_sum _ fun s hs => ?_
        exact even_card_localDoor_of_not_surjective (Finset.mem_filter.1 hs).2
      rw [hpan_sum]
      obtain ⟨r, hr⟩ := hnpan_even
      omega
    set intDoors := allDoors.filter IsInteriorFacet
    set bdryDoors := allDoors.filter (fun p => ¬ IsInteriorFacet p)
    have hsplit : allDoors.card = intDoors.card + bdryDoors.card :=
      (Finset.card_filter_add_card_filter_not (p := IsInteriorFacet) (s := allDoors)).symm
    have hint_even : Even intDoors.card := by
      refine even_card_of_involution intDoors (kuhnNeighbor hN) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_door, hp_int⟩ := Finset.mem_filter.1 hp
        have hp_d : IsKuhnDoor L p := (Finset.mem_filter.1 hp_door).2
        obtain ⟨hq_int, _, _⟩ := kuhnNeighbor_interior hN hp_int
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hq_int⟩
        intro c
        obtain ⟨r, hr⟩ := hp_d c
        refine ⟨r, ?_⟩
        dsimp only
        rw [kuhnNeighbor_verts hN hp_int r]
        exact hr
      · intro p hp
        exact (kuhnNeighbor_interior hN (Finset.mem_filter.1 hp).2).2.1
      · intro p hp
        exact (kuhnNeighbor_interior hN (Finset.mem_filter.1 hp).2).2.2
    have hbdry_char : ∀ p ∈ bdryDoors,
        p.2 = 0 ∧ p.1.2 0 = Fin.last m' ∧ (p.1.1 (Fin.last m')).val = N - 1 := by
      rintro ⟨⟨base, σ⟩, k⟩ hp
      obtain ⟨hp_all, hnint⟩ := Finset.mem_filter.1 hp
      have hdoor : IsKuhnDoor L ((base, σ), k) := (Finset.mem_filter.1 hp_all).2
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq
        have hbaseN : (base (σ 0)).val = N - 1 := by
          have hlt := (base (σ 0)).isLt
          have hnlt : ¬ ((base (σ 0)).val + 1 < N) := fun h => hnint (.inr (.inl ⟨rfl, h⟩))
          omega
        have hσ_eq : σ 0 = Fin.last m' := by
          by_contra hσ0
          have hlt_last : (σ 0).castSucc < (Fin.last m').castSucc :=
            Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last _) hσ0)
          obtain ⟨r, hr⟩ := hdoor (Fin.last m')
          dsimp only at hr
          have hvN : (kuhnVert (base, σ) ((0 : Fin (m' + 2)).succAbove r) (σ 0)).val = N := by
            rw [Fin.succAbove_zero]
            simp only [kuhnVert, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ,
              Nat.zero_lt_succ, ↓reduceIte]
            omega
          have hle := hL.last_face _ (σ 0) hvN
          rw [hr] at hle
          exact absurd hle (not_le.2 hlt_last)
        refine ⟨rfl, hσ_eq, ?_⟩
        dsimp only
        rwa [← hσ_eq]
      · have hk_last : k = Fin.last (m' + 1) := by
          have hlt := k.isLt
          have hnmid : ¬ (0 < k.val ∧ k.val < m' + 1) := fun h => hnint (.inl h)
          ext; simp [Fin.last]; omega
        subst hk_last
        have hbase0 : (base (σ (Fin.last m'))).val = 0 := by
          have hn0 : ¬ (0 < (base (σ (Fin.last m'))).val) := fun h => hnint (.inr (.inr ⟨rfl, h⟩))
          omega
        exfalso
        obtain ⟨r, hr⟩ := hdoor (σ (Fin.last m'))
        dsimp only at hr
        have hv0 : (kuhnVert (base, σ) ((Fin.last (m' + 1)).succAbove r)
            (σ (Fin.last m'))).val = 0 := by
          rw [Fin.succAbove_last]
          simp only [kuhnVert, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.last]
          have hnr : ¬ (m' < r.val) := by omega
          simp only [hnr, ↓reduceIte, add_zero]
          exact hbase0
        exact hL.zero_face _ (σ (Fin.last m')) hv0 hr
    set L' := restrictKuhnLabeling hL
    set pan' := Finset.univ.filter (IsPanchromatic L')
    let liftMap : KuhnSimplex m' N → KuhnSimplex (m' + 1) N × Fin (m' + 2) := fun s₀ =>
      ((Fin.snoc s₀.1 ⟨N - 1, by omega⟩, liftPermTop s₀.2), 0)
    have hbij : bdryDoors.card = pan'.card := by
      symm
      refine Finset.card_bij (fun s₀ _ => liftMap s₀) ?_ ?_ ?_
      · intro s₀ hs₀
        have hpan₀ : IsPanchromatic L' s₀ := (Finset.mem_filter.1 hs₀).2
        have hdoor₀ : IsKuhnDoor L (liftMap s₀) := by
          intro c
          obtain ⟨r, hr⟩ := hpan₀ c
          refine ⟨r, ?_⟩
          dsimp only [liftMap]
          rw [Fin.succAbove_zero, liftTopSimplex_verts hN s₀ r,
            ← castSucc_restrictKuhnLabeling hL]
          exact congrArg Fin.castSucc hr
        have hnint₀ : ¬ IsInteriorFacet (liftMap s₀) := by
          dsimp only [liftMap, IsInteriorFacet]
          have hσ0 : liftPermTop s₀.2 0 = Fin.last m' := rfl
          have hbN : (Fin.snoc (α := fun _ => Fin N) s₀.1 ⟨N - 1, by omega⟩
              (liftPermTop s₀.2 0)).val = N - 1 := by
            rw [hσ0, Fin.snoc_last]
          rintro (hm | ⟨_, hlt⟩ | ⟨hl, _⟩)
          · simp at hm
          · omega
          · exact Fin.last_pos.ne' hl.symm
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hdoor₀⟩, hnint₀⟩
      · intro s₁ _ s₂ _ heq
        have hpair := (Prod.mk.inj heq).1
        obtain ⟨hbase, hperm⟩ := Prod.mk.inj hpair
        refine Prod.ext ?_ ?_
        · funext j
          have := congrFun hbase j.castSucc
          simpa [Fin.snoc_castSucc] using this
        · ext j
          have := congrArg (fun e : Equiv.Perm (Fin (m' + 1)) => e j.succ) hperm
          have hj : s₁.2 j = s₂.2 j := Fin.castSucc_injective m' (by simpa [liftPermTop] using this)
          exact congrArg Fin.val hj
      · rintro ⟨⟨base, σ⟩, k⟩ hp
        obtain ⟨rfl, hσ0, hbN⟩ := hbdry_char _ hp
        dsimp only at hσ0 hbN
        let base₀ : Fin m' → Fin N := fun j => base j.castSucc
        have hσ_succ : ∀ r : Fin m', σ r.succ ≠ Fin.last m' := by
          intro r heq
          exact Fin.succ_ne_zero r (σ.injective (heq.trans hσ0.symm))
        have hσ_symm_cast : ∀ j : Fin m', σ.symm j.castSucc ≠ 0 := by
          intro j heq
          have : j.castSucc = Fin.last m' := by
            rw [← hσ0, ← heq, Equiv.apply_symm_apply]
          exact Fin.castSucc_ne_last j this
        let σ₀ : Equiv.Perm (Fin m') :=
          { toFun := fun r => ⟨(σ r.succ).val, by
              have hlt := (σ r.succ).isLt
              have hne : (σ r.succ).val ≠ m' := Fin.val_ne_of_ne (hσ_succ r)
              omega⟩
            invFun := fun j => ⟨(σ.symm j.castSucc).val - 1, by
              have hlt := (σ.symm j.castSucc).isLt
              have hpos := Fin.pos_iff_ne_zero.2 (hσ_symm_cast j)
              omega⟩
            left_inv := fun r => by
              have hcast : (⟨(σ r.succ).val, by
                  have hlt := (σ r.succ).isLt
                  have hne : (σ r.succ).val ≠ m' := Fin.val_ne_of_ne (hσ_succ r)
                  omega⟩ : Fin m').castSucc = σ r.succ := by
                ext; rfl
              ext
              dsimp only
              rw [hcast, Equiv.symm_apply_apply, Fin.val_succ]
              omega
            right_inv := fun j => by
              have hpos := Fin.pos_iff_ne_zero.2 (hσ_symm_cast j)
              have hsucc : (⟨(σ.symm j.castSucc).val - 1, by
                  have hlt := (σ.symm j.castSucc).isLt; omega⟩ : Fin m').succ =
                  σ.symm j.castSucc := by
                ext; dsimp; omega
              ext
              dsimp only
              rw [hsucc, Equiv.apply_symm_apply, Fin.val_castSucc] }
        have hbase_eq : Fin.snoc base₀ ⟨N - 1, by omega⟩ = base := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · ext
            simp only [Fin.snoc_last]
            exact hbN.symm
          · intro j
            simp [Fin.snoc_castSucc, base₀]
        have hperm_eq : liftPermTop σ₀ = σ := by
          ext t
          refine Fin.cases ?_ ?_ t
          · simp [liftPermTop, hσ0]
          · intro r
            simp [liftPermTop, σ₀]
        have hlift : liftMap (base₀, σ₀) = ((base, σ), 0) := by
          simp [liftMap, hbase_eq, hperm_eq]
        have hpan₀ : IsPanchromatic L' (base₀, σ₀) := by
          have hdoor : IsKuhnDoor L ((base, σ), 0) :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          rw [← hlift] at hdoor
          intro c
          obtain ⟨r, hr⟩ := hdoor c
          dsimp only [liftMap] at hr
          rw [Fin.succAbove_zero, liftTopSimplex_verts hN (base₀, σ₀) r,
            ← castSucc_restrictKuhnLabeling hL] at hr
          refine ⟨r, ?_⟩
          exact Fin.ext (by simpa [L'] using congrArg Fin.val hr)
        exact ⟨(base₀, σ₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, hpan₀⟩, hlift⟩
    have hodd' : Odd pan'.card :=
      odd_card_panchromatic_kuhnSimplex hN m' L' (isKuhnLabeling_restrict hL)
    have hodd_all : Odd allDoors.card := by
      rw [hsplit, hbij]
      exact hint_even.add_odd hodd'
    rw [Nat.odd_iff] at hodd_all ⊢
    rwa [← hmod_lhs]

/-- **Cubical Kuhn–Sperner Lemma**: every Kuhn-admissible labeling on `Fin m → Fin (N + 1)`
(`N ≥ 1`) admits at least one panchromatic Kuhn `m`-simplex. -/
theorem exists_panchromatic_kuhnSimplex {m N : ℕ} (hN : 1 ≤ N)
    {L : (Fin m → Fin (N + 1)) → Fin (m + 1)} (hL : IsKuhnLabeling N L) :
    ∃ s : KuhnSimplex m N, IsPanchromatic L s := by
  obtain ⟨k, hk⟩ := odd_card_panchromatic_kuhnSimplex hN m L hL
  have hpos : 0 < (Finset.univ.filter (IsPanchromatic L)).card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

/-- Embed a grid point `v : Fin m → Fin (N + 1)` (`N ≥ 1`) into `[0, 1]^m` via `v i / N`. -/
noncomputable def gridToCube {m N : ℕ} (hN : 1 ≤ N) (v : Fin m → Fin (N + 1)) :
    Fin m → Set.Icc (0 : ℝ) 1 :=
  fun i => ⟨(v i : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast (show 0 < N by omega))).2
      (by exact_mod_cast Nat.le_of_lt_succ (v i).isLt)⟩

private theorem abs_gridToCube_kuhnVert_sub_le {m N : ℕ} (hN : 1 ≤ N)
    (s : KuhnSimplex m N) (k₁ k₂ : Fin (m + 1)) (i : Fin m) :
    |((gridToCube hN (kuhnVert s k₁) i : Set.Icc (0 : ℝ) 1) : ℝ) -
      ((gridToCube hN (kuhnVert s k₂) i : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [gridToCube]
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  simp only [kuhnVert, Nat.cast_add]
  split_ifs <;> norm_num

/-- **`m`-Dimensional Brouwer Fixed-Point Theorem on `[0, 1]^m`**, proved unconditionally from
combinatorial Kuhn–Sperner and sequential compactness of `[0, 1]^m`. -/
theorem exists_fixedPoint_iccCube {m : ℕ}
    (f : (Fin m → Set.Icc (0 : ℝ) 1) → (Fin m → Set.Icc (0 : ℝ) 1))
    (hf : Continuous f) :
    ∃ x : Fin m → Set.Icc (0 : ℝ) 1, f x = x := by
  classical
  have hex_approx : ∀ n : ℕ, ∃ x : Fin m → Set.Icc (0 : ℝ) 1,
      (∀ i : Fin m, (x i : ℝ) ≤ (f x i : ℝ)) ∧
      (∀ i : Fin m, ∃ y : Fin m → Set.Icc (0 : ℝ) 1,
        (f y i : ℝ) ≤ (y i : ℝ) ∧
        ∀ j : Fin m, |(y j : ℝ) - (x j : ℝ)| ≤ 1 / (n + 1 : ℝ)) := by
    intro n
    set N := n + 1
    have hN : 1 ≤ N := Nat.le_add_left 1 n
    let P : (Fin m → Fin (N + 1)) → Fin m → Prop := fun v i =>
      0 < (v i).val ∧ (f (gridToCube hN v) i : ℝ) ≤ (gridToCube hN v i : ℝ)
    let L : (Fin m → Fin (N + 1)) → Fin (m + 1) := fun v =>
      if h : ∃ i : Fin m, P v i then (Fin.find (P v) h).castSucc else Fin.last m
    have hL : IsKuhnLabeling N L :=
      { zero_face := fun v i hv0 heq => by
          dsimp only [L] at heq
          split_ifs at heq with h
          · have hfind : Fin.find (P v) h = i := Fin.castSucc_injective m heq
            have hspec : P v i := hfind ▸ Fin.find_spec h
            exact absurd hv0 hspec.1.ne'
          · exact Fin.castSucc_ne_last i heq.symm
        last_face := fun v i hvN => by
          have hPi : P v i := by
            refine ⟨by omega, ?_⟩
            have hgrid : (gridToCube hN v i : ℝ) = 1 := by
              simp only [gridToCube, hvN]
              exact div_self (by positivity)
            rw [hgrid]
            exact (f (gridToCube hN v) i).2.2
          have hex : ∃ j : Fin m, P v j := ⟨i, hPi⟩
          dsimp only [L]
          rw [dite_eq_left hex]
          exact Fin.castSucc_le_castSucc_iff.2 (Fin.find_le hPi) }
    obtain ⟨s, hpan⟩ := exists_panchromatic_kuhnSimplex hN hL
    obtain ⟨k_last, hk_last⟩ := hpan (Fin.last m)
    refine ⟨gridToCube hN (kuhnVert s k_last), ?_, ?_⟩
    · intro i
      have hnone : ¬ ∃ j : Fin m, P (kuhnVert s k_last) j := by
        intro hex
        dsimp only [L] at hk_last
        rw [dite_eq_left hex] at hk_last
        exact Fin.castSucc_ne_last _ hk_last
      by_cases hv0 : (kuhnVert s k_last i).val = 0
      · have hx0 : (gridToCube hN (kuhnVert s k_last) i : ℝ) = 0 := by
          simp [gridToCube, hv0]
        rw [hx0]
        exact (f (gridToCube hN (kuhnVert s k_last)) i).2.1
      · have hpos : 0 < (kuhnVert s k_last i).val := Nat.pos_of_ne_zero hv0
        have hnle : ¬ (f (gridToCube hN (kuhnVert s k_last)) i : ℝ) ≤
            (gridToCube hN (kuhnVert s k_last) i : ℝ) := fun hle => hnone ⟨i, hpos, hle⟩
        exact le_of_not_ge hnle
    · intro i
      obtain ⟨k_i, hk_i⟩ := hpan i.castSucc
      have hex : ∃ j : Fin m, P (kuhnVert s k_i) j := by
        by_contra hno
        dsimp only [L] at hk_i
        rw [dite_eq_right hno] at hk_i
        exact Fin.castSucc_ne_last i hk_i.symm
      dsimp only [L] at hk_i
      rw [dite_eq_left hex] at hk_i
      have hfind : Fin.find (P (kuhnVert s k_i)) hex = i := Fin.castSucc_injective m hk_i
      have hPi : P (kuhnVert s k_i) i := hfind ▸ Fin.find_spec hex
      refine ⟨gridToCube hN (kuhnVert s k_i), hPi.2, fun j => ?_⟩
      simpa [N] using abs_gridToCube_kuhnVert_sub_le hN s k_i k_last j
  choose x hx_le hy_ex using hex_approx
  obtain ⟨x_star, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := x) (fun n => Set.mem_univ (x n))
  refine ⟨x_star, ?_⟩
  ext i
  have hproj : ∀ k : Fin m, Continuous fun z : Fin m → Set.Icc (0 : ℝ) 1 => (z k : ℝ) :=
    fun k => continuous_subtype_val.comp (continuous_apply k)
  have hle₁ : (x_star i : ℝ) ≤ (f x_star i : ℝ) :=
    le_of_tendsto_of_tendsto
      ((hproj i).tendsto x_star |>.comp hφ_tend)
      (((hproj i).comp hf).tendsto x_star |>.comp hφ_tend)
      (Eventually.of_forall fun n => hx_le (φ n) i)
  choose y hy_le hy_dist using fun n => hy_ex n i
  have hy_tend : Tendsto (fun n => y (φ n)) atTop (𝓝 x_star) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_subtype_rng]
    have hx_j : Tendsto (fun n => (x (φ n) j : ℝ)) atTop (𝓝 (x_star j : ℝ)) :=
      (hproj j).tendsto x_star |>.comp hφ_tend
    have hzero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hdiff : Tendsto (fun n => (y (φ n) j : ℝ) - (x (φ n) j : ℝ)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by simpa [Real.norm_eq_abs] using hy_dist (φ n) j) hzero
    simpa using hdiff.add hx_j
  have hle₂ : (f x_star i : ℝ) ≤ (x_star i : ℝ) :=
    le_of_tendsto_of_tendsto
      (((hproj i).comp hf).tendsto x_star |>.comp hy_tend)
      ((hproj i).tendsto x_star |>.comp hy_tend)
      (Eventually.of_forall fun n => hy_le (φ n))
  exact le_antisymm hle₂ hle₁

/-- **Brouwer Fixed-Point Theorem on `(ι → Set.Icc (0 : ℝ) 1)`** for any finite index type `ι`. -/
theorem exists_fixedPoint_pi_icc {ι : Type*} [Fintype ι]
    (f : (ι → Set.Icc (0 : ℝ) 1) → (ι → Set.Icc (0 : ℝ) 1))
    (hf : Continuous f) :
    ∃ x : ι → Set.Icc (0 : ℝ) 1, f x = x := by
  set e := Fintype.equivFin ι
  let toCube : (ι → Set.Icc (0 : ℝ) 1) ≃ₜ (Fin (Fintype.card ι) → Set.Icc (0 : ℝ) 1) :=
    Homeomorph.piCongrLeft (Y := fun _ => Set.Icc (0 : ℝ) 1) e
  obtain ⟨y, hy⟩ := exists_fixedPoint_iccCube (toCube ∘ f ∘ toCube.symm)
    (toCube.continuous.comp (hf.comp toCube.symm.continuous))
  refine ⟨toCube.symm y, ?_⟩
  apply toCube.injective
  simpa using hy

/-- Continuous retraction from the unit cube `α → Set.Icc (0 : ℝ) 1` onto the probability simplex
`{ p | ∑ a, (p a : ℝ) = 1 }` with distinguished coordinate `a₀ : α`. -/
noncomputable def cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (x : α → Set.Icc (0 : ℝ) 1) : α → Set.Icc (0 : ℝ) 1 :=
  let s : ℝ := ∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)
  let m : ℝ := max 1 s
  fun a =>
    if ha : a = a₀ then
      ⟨1 - s / m,
        sub_nonneg.2 ((div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))).2 (le_max_right 1 s)),
        sub_le_self 1 (div_nonneg (Finset.sum_nonneg fun b _ => (x b).2.1)
          (le_trans zero_le_one (le_max_left 1 s)))⟩
    else
      ⟨(x a : ℝ) / m,
        div_nonneg (x a).2.1 (le_trans zero_le_one (le_max_left 1 s)),
        (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))).2 <|
          ((Finset.single_le_sum (f := fun b => (x b : ℝ)) (fun b _ => (x b).2.1)
            (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)).trans (le_max_right 1 s))⟩

theorem continuous_cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Continuous (cubeToSimplex a₀) := by
  refine continuous_pi fun a => continuous_iff_continuousAt.2 fun x => tendsto_subtype_rng.2 ?_
  have hs : Continuous fun y : α → Set.Icc (0 : ℝ) 1 =>
      ∑ b ∈ Finset.univ.erase a₀, (y b : ℝ) :=
    continuous_finsetSum _ fun b _ => continuous_subtype_val.comp (continuous_apply b)
  have hm : Continuous fun y : α → Set.Icc (0 : ℝ) 1 =>
      max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) :=
    continuous_const.max hs
  have hm_ne : ∀ y : α → Set.Icc (0 : ℝ) 1,
      max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) ≠ 0 :=
    fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
  by_cases ha : a = a₀
  · have hval : ∀ y : α → Set.Icc (0 : ℝ) 1, (cubeToSimplex a₀ y a : ℝ) =
        1 - (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) /
          max 1 (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) := by
      intro y; simp [cubeToSimplex, ha]
    simp only [hval]
    exact (continuous_const.sub (hs.div hm hm_ne)).tendsto x
  · have hval : ∀ y : α → Set.Icc (0 : ℝ) 1, (cubeToSimplex a₀ y a : ℝ) =
        (y a : ℝ) / max 1 (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) := by
      intro y; simp [cubeToSimplex, ha]
    simp only [hval]
    exact ((continuous_subtype_val.comp (continuous_apply a)).div hm hm_ne).tendsto x

theorem sum_cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (x : α → Set.Icc (0 : ℝ) 1) :
    ∑ a : α, (cubeToSimplex a₀ x a : ℝ) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have hhead : (cubeToSimplex a₀ x a₀ : ℝ) =
      1 - (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) /
        max 1 (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) := by
    simp [cubeToSimplex]
  have hrest : ∑ a ∈ Finset.univ.erase a₀, (cubeToSimplex a₀ x a : ℝ) =
      (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) /
        max 1 (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ a₀ := Finset.ne_of_mem_erase ha
    simp [cubeToSimplex, hne]
  rw [hhead, hrest]
  ring

theorem cubeToSimplex_retract {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {p : α → Set.Icc (0 : ℝ) 1} (hp : ∑ a : α, (p a : ℝ) = 1) :
    cubeToSimplex a₀ p = p := by
  have hs_le : ∑ b ∈ Finset.univ.erase a₀, (p b : ℝ) ≤ 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => (p b : ℝ)) (Finset.mem_univ a₀)
    linarith [(p a₀).2.1]
  have hm : max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (p b : ℝ)) = 1 := max_eq_left hs_le
  ext a
  by_cases ha : a = a₀
  · subst ha
    have hval : (cubeToSimplex a p a : ℝ) = 1 - ∑ b ∈ Finset.univ.erase a, (p b : ℝ) := by
      simp only [cubeToSimplex, ↓reduceDIte, hm, div_one]
    rw [hval]
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => (p b : ℝ)) (Finset.mem_univ a)
    linarith
  · simp only [cubeToSimplex, dite_eq_right ha, hm, div_one]

end KuhnBrouwer

/-! ## 2. Probabilistic Oracle Machines, Diagonal Obstruction, and Reflective Oracles -/

section ReflectiveOracles

/-- Nonnegative rational threshold `num / (den + 1)` represented as `ℕ × ℕ` so that `Query`
inherits `Primcodable` and `Denumerable` directly without zero-denominator corner cases. -/
abbrev RatThresh := ℕ × ℕ

/-- Real threshold value `(p.1 : ℝ) / (p.2 + 1)`. -/
noncomputable def threshVal (p : RatThresh) : ℝ :=
  (p.1 : ℝ) / ((p.2 : ℝ) + 1)

/-- The threshold `1 / 2`, represented by `(1, 1)` (`1 / (1 + 1) = 1 / 2`). -/
def halfThresh : RatThresh := (1, 1)

@[simp] theorem threshVal_halfThresh : threshVal halfThresh = 1 / 2 := by
  norm_num [threshVal, halfThresh]

/-- An oracle query `(M, x, p)` asks whether probabilistic oracle machine `M : Code` on encoded
input `x : ℕ` outputs `true` (`1`) with probability exceeding `threshVal p` (`1508.04145` §2,
`1609.05058` Def. 1). -/
abbrev Query := Code × ℕ × RatThresh

/-- One-step command emitted by an interactive probabilistic oracle machine `M : Code` at a
coin/oracle outcome transcript `trace : List Bool`:
* `Sum.inl b`: halt immediately and output `b : Bool`;
* `Sum.inr (Sum.inl r)`: flip a rational coin with bias `clamp01 (threshVal r)` and append the outcome;
* `Sum.inr (Sum.inr q)`: query the oracle on `q : Query` and append the `Bool` answer. -/
abbrev OracleCmd := Bool ⊕ RatThresh ⊕ Query

/-- Clamp a real number into `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

/-- Finite-horizon evaluation of `M : Code` on input `x` with step fuel `fuel` and interaction
tree depth `d` against oracle `O : Query → ℝ`, returning `(P(output = true), P(output = false))`. -/
noncomputable def evalTree (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ℕ → List Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, trace =>
    match Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
    | none => (0, 0)
    | some (Sum.inl true) => (1, 0)
    | some (Sum.inl false) => (0, 1)
    | some (Sum.inr (Sum.inl r)) =>
      let p := clamp01 (threshVal r)
      let tB := evalTree fuel M x O d (trace ++ [true])
      let fB := evalTree fuel M x O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
    | some (Sum.inr (Sum.inr q)) =>
      let p := clamp01 (O q)
      let tB := evalTree fuel M x O d (trace ++ [true])
      let fB := evalTree fuel M x O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)

theorem evalTree_bounds (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (d : ℕ) (trace : List Bool),
      0 ≤ (evalTree fuel M x O d trace).1 ∧
      0 ≤ (evalTree fuel M x O d trace).2 ∧
      (evalTree fuel M x O d trace).1 + (evalTree fuel M x O d trace).2 ≤ 1
  | 0, _ => by simp [evalTree]
  | d + 1, trace => by
    simp only [evalTree]
    rcases Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      _ | (b | r | q)
    · simp
    · cases b <;> simp
    · obtain ⟨ht1, ht2, hts⟩ := evalTree_bounds fuel M x O d (trace ++ [true])
      obtain ⟨hf1, hf2, hfs⟩ := evalTree_bounds fuel M x O d (trace ++ [false])
      obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only
      nlinarith
    · obtain ⟨ht1, ht2, hts⟩ := evalTree_bounds fuel M x O d (trace ++ [true])
      obtain ⟨hf1, hf2, hfs⟩ := evalTree_bounds fuel M x O d (trace ++ [false])
      obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only
      nlinarith

theorem evalTree_mono {fuel₁ fuel₂ : ℕ} (hf : fuel₁ ≤ fuel₂) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ (trace : List Bool),
      (evalTree fuel₁ M x O d₁ trace).1 ≤ (evalTree fuel₂ M x O d₂ trace).1 ∧
      (evalTree fuel₁ M x O d₁ trace).2 ≤ (evalTree fuel₂ M x O d₂ trace).2
  | 0, d₂, _, trace => by
    obtain ⟨h1, h2, _⟩ := evalTree_bounds fuel₂ M x O d₂ trace
    exact ⟨h1, h2⟩
  | d₁ + 1, 0, hd, _ => absurd hd (Nat.not_succ_le_zero _)
  | d₁ + 1, d₂ + 1, hd, trace => by
    have hd' : d₁ ≤ d₂ := Nat.le_of_succ_le_succ hd
    simp only [evalTree]
    rcases hev : Code.evaln fuel₁ M (encode (x, trace)) with _ | v
    · obtain ⟨h1, h2, _⟩ := evalTree_bounds (fuel₂) M x O (d₂ + 1) trace
      simpa [evalTree, hev] using ⟨h1, h2⟩
    · have hev₂ : Code.evaln fuel₂ M (encode (x, trace)) = some v :=
        Option.mem_def.1 (Code.evaln_mono hf (Option.mem_def.2 hev))
      have hbind₁ : (some v >>= decode (α := OracleCmd)) = decode (α := OracleCmd) v := rfl
      rw [hev₂, hbind₁]
      rcases decode (α := OracleCmd) v with _ | (b | r | q)
      · exact ⟨le_rfl, le_rfl⟩
      · cases b <;> exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨ht1, ht2⟩ := evalTree_mono hf M x O hd' (trace ++ [true])
        obtain ⟨hf1, hf2⟩ := evalTree_mono hf M x O hd' (trace ++ [false])
        obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
        exact ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨ht1, ht2⟩ := evalTree_mono hf M x O hd' (trace ++ [true])
        obtain ⟨hf1, hf2⟩ := evalTree_mono hf M x O hd' (trace ++ [false])
        obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
        exact ⟨by nlinarith, by nlinarith⟩

/-- Horizon-`n` probability that `M` on `x` halts with `true` (`1`) against oracle `O`. -/
noncomputable def haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) : ℝ :=
  (evalTree n M x O n []).1

/-- Horizon-`n` probability that `M` on `x` halts with `false` (`0`) against oracle `O`. -/
noncomputable def haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) : ℝ :=
  (evalTree n M x O n []).2

theorem monotone_haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) :
    Monotone (haltProbTrue M x O) :=
  fun _ _ hnm => (evalTree_mono hnm M x O hnm []).1

theorem monotone_haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) :
    Monotone (haltProbFalse M x O) :=
  fun _ _ hnm => (evalTree_mono hnm M x O hnm []).2

theorem haltProb_bounds (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) :
    0 ≤ haltProbTrue M x O n ∧ 0 ≤ haltProbFalse M x O n ∧
    haltProbTrue M x O n + haltProbFalse M x O n ≤ 1 :=
  evalTree_bounds n M x O n []

theorem continuous_evalTree_icc (fuel : ℕ) (M : Code) (x : ℕ) :
    ∀ (d : ℕ) (trace : List Bool),
      Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
        evalTree fuel M x (fun q => (O q : ℝ)) d trace)
  | 0, _ => continuous_const
  | d + 1, trace => by
    simp only [evalTree]
    rcases Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      _ | (b | r | q)
    · exact continuous_const
    · cases b <;> exact continuous_const
    · have ht := continuous_evalTree_icc fuel M x d (trace ++ [true])
      have hf := continuous_evalTree_icc fuel M x d (trace ++ [false])
      exact Continuous.prodMk
        ((continuous_const.mul ( continuous_fst.comp ht )).add
          (continuous_const.mul ( continuous_fst.comp hf )))
        ((continuous_const.mul ( continuous_snd.comp ht )).add
          (continuous_const.mul ( continuous_snd.comp hf )))
    · have ht := continuous_evalTree_icc fuel M x d (trace ++ [true])
      have hf := continuous_evalTree_icc fuel M x d (trace ++ [false])
      have hp : Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 => clamp01 (O q : ℝ)) :=
        continuous_clamp01.comp (continuous_subtype_val.comp (continuous_apply q))
      exact Continuous.prodMk
        ((hp.mul (continuous_fst.comp ht)).add
          ((continuous_const.sub hp).mul (continuous_fst.comp hf)))
        ((hp.mul (continuous_snd.comp ht)).add
          ((continuous_const.sub hp).mul (continuous_snd.comp hf)))

theorem continuous_haltProbTrue_icc (M : Code) (x : ℕ) (n : ℕ) :
    Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
      haltProbTrue M x (fun q => (O q : ℝ)) n) :=
  continuous_fst.comp (continuous_evalTree_icc n M x n [])

theorem continuous_haltProbFalse_icc (M : Code) (x : ℕ) (n : ℕ) :
    Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
      haltProbFalse M x (fun q => (O q : ℝ)) n) :=
  continuous_snd.comp (continuous_evalTree_icc n M x n [])

/-- Asymptotic probability `P(M^O(x) = 1)` (`1508.04145` §2, `1609.05058` §2.2). -/
noncomputable def acceptProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  ⨆ n, haltProbTrue M x O n

/-- Asymptotic probability `P(M^O(x) = 0)`. -/
noncomputable def rejectProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  ⨆ n, haltProbFalse M x O n

theorem bddAbove_haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) :
    BddAbove (Set.range (haltProbTrue M x O)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; linarith [haltProb_bounds M x O n]⟩

theorem bddAbove_haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) :
    BddAbove (Set.range (haltProbFalse M x O)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; linarith [haltProb_bounds M x O n]⟩

theorem acceptProb_nonneg (M : Code) (x : ℕ) (O : Query → ℝ) :
    0 ≤ acceptProb M x O :=
  Real.iSup_nonneg fun n => (haltProb_bounds M x O n).1

theorem rejectProb_nonneg (M : Code) (x : ℕ) (O : Query → ℝ) :
    0 ≤ rejectProb M x O :=
  Real.iSup_nonneg fun n => (haltProb_bounds M x O n).2.1

theorem acceptProb_add_rejectProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    acceptProb M x O + rejectProb M x O ≤ 1 := by
  have h1 : acceptProb M x O ≤ 1 - rejectProb M x O := by
    refine ciSup_le fun n => ?_
    rw [le_sub_iff_add_le']
    have h2 : rejectProb M x O ≤ 1 - haltProbTrue M x O n := by
      refine ciSup_le fun m => ?_
      have hn := monotone_haltProbTrue M x O (le_max_left n m)
      have hm := monotone_haltProbFalse M x O (le_max_right n m)
      have hb := (haltProb_bounds M x O (max n m)).2.2
      linarith
    linarith
  linarith

theorem acceptProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    acceptProb M x O ≤ 1 := by
  linarith [acceptProb_add_rejectProb_le_one M x O, rejectProb_nonneg M x O]

theorem rejectProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    rejectProb M x O ≤ 1 := by
  linarith [acceptProb_add_rejectProb_le_one M x O, acceptProb_nonneg M x O]

/-- Denotational tree evaluation of a total command specification `cmd : List Bool → OracleCmd`
at depth `d`. -/
noncomputable def specTree (cmd : List Bool → OracleCmd) (O : Query → ℝ) :
    ℕ → List Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, trace =>
    match cmd trace with
    | Sum.inl true => (1, 0)
    | Sum.inl false => (0, 1)
    | Sum.inr (Sum.inl r) =>
      let p := clamp01 (threshVal r)
      let tB := specTree cmd O d (trace ++ [true])
      let fB := specTree cmd O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
    | Sum.inr (Sum.inr q) =>
      let p := clamp01 (O q)
      let tB := specTree cmd O d (trace ++ [true])
      let fB := specTree cmd O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)

/-- `cmd` halts on every branch within remaining tree depth `D` starting from `trace`. -/
inductive IsBoundedCmd : ℕ → (List Bool → OracleCmd) → List Bool → Prop
  | halt {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (b : Bool) :
      cmd trace = Sum.inl b → IsBoundedCmd (D + 1) cmd trace
  | step_coin {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (r : RatThresh) :
      cmd trace = Sum.inr (Sum.inl r) →
      IsBoundedCmd D cmd (trace ++ [true]) →
      IsBoundedCmd D cmd (trace ++ [false]) →
      IsBoundedCmd (D + 1) cmd trace
  | step_query {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (q : Query) :
      cmd trace = Sum.inr (Sum.inr q) →
      IsBoundedCmd D cmd (trace ++ [true]) →
      IsBoundedCmd D cmd (trace ++ [false]) →
      IsBoundedCmd (D + 1) cmd trace

theorem evalTree_le_specTree {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (O : Query → ℝ) :
    ∀ {D : ℕ} {trace : List Bool}, IsBoundedCmd D cmd trace →
      (∀ t, Code.eval M (encode (x, t)) = Part.some (encode (cmd t))) →
      ∀ (fuel d : ℕ),
        (evalTree fuel M x O d trace).1 ≤ (specTree cmd O D trace).1 ∧
        (evalTree fuel M x O d trace).2 ≤ (specTree cmd O D trace).2 ∧
        (specTree cmd O D trace).1 + (specTree cmd O D trace).2 = 1 := by
  intro D trace hB
  induction hB with
  | @halt D₀ cmd trace b hb =>
    intro hc fuel d
    have hsum : (specTree cmd O (D₀ + 1) trace).1 + (specTree cmd O (D₀ + 1) trace).2 = 1 := by
      cases b <;> simp [specTree, hb]
    cases d with
    | zero =>
      cases b <;> simp [evalTree, specTree, hb]
    | succ d' =>
      simp only [evalTree, specTree, hb]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        cases b <;> simp
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek _
        rw [hbs, hb]
        cases b <;> simp
  | @step_coin D₀ cmd trace r hr _ _ iht ihf =>
    intro hc fuel d
    obtain ⟨h0_t1, h0_t2, hsum_t⟩ := iht hc 0 0
    obtain ⟨h0_f1, h0_f2, hsum_f⟩ := ihf hc 0 0
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
    cases d with
    | zero =>
      simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2 ⊢
      simp only [specTree, hr]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    | succ d' =>
      simp only [evalTree]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2
        have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        simp only [specTree, hr]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek (cmd trace)
        rw [hbs, hr]
        obtain ⟨ht1, ht2, _⟩ := iht hc fuel d'
        obtain ⟨hf1, hf2, _⟩ := ihf hc fuel d'
        simp only [specTree, hr]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  | @step_query D₀ cmd trace q hq _ _ iht ihf =>
    intro hc fuel d
    obtain ⟨h0_t1, h0_t2, hsum_t⟩ := iht hc 0 0
    obtain ⟨h0_f1, h0_f2, hsum_f⟩ := ihf hc 0 0
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
    cases d with
    | zero =>
      simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2 ⊢
      simp only [specTree, hq]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    | succ d' =>
      simp only [evalTree]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2
        have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        simp only [specTree, hq]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek (cmd trace)
        rw [hbs, hq]
        obtain ⟨ht1, ht2, _⟩ := iht hc fuel d'
        obtain ⟨hf1, hf2, _⟩ := ihf hc fuel d'
        simp only [specTree, hq]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem exists_fuel_evalTree_eq_specTree {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (O : Query → ℝ) :
    ∀ {D : ℕ} {trace : List Bool}, IsBoundedCmd D cmd trace →
      (∀ t, Code.eval M (encode (x, t)) = Part.some (encode (cmd t))) →
      ∃ F : ℕ, ∀ fuel ≥ F, ∀ d ≥ D, evalTree fuel M x O d trace = specTree cmd O D trace := by
  intro D trace hB
  induction hB with
  | @halt D₀ cmd trace b hb =>
    intro hc
    have hmem : encode (cmd trace) ∈ Code.eval M (encode (x, trace)) := by
      rw [hc trace, Part.mem_some_iff]
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
    refine ⟨s, fun fuel hfuel d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hev : Code.evaln fuel M (encode (x, trace)) = some (encode (cmd trace)) :=
      Option.mem_def.1 (Code.evaln_mono hfuel hs)
    have hbs : (Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd)) =
        some (cmd trace) := by
      rw [hev]
      change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
      exact encodek (cmd trace)
    simp only [evalTree, specTree, hbs, hb]
    cases b <;> rfl
  | @step_coin D₀ cmd trace r hr _ _ iht ihf =>
    intro hc
    have hmem : encode (cmd trace) ∈ Code.eval M (encode (x, trace)) := by
      rw [hc trace, Part.mem_some_iff]
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
    obtain ⟨Ft, hFt⟩ := iht hc
    obtain ⟨Ff, hFf⟩ := ihf hc
    refine ⟨max s (max Ft Ff), fun fuel hfuel d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd' : D₀ ≤ d' := by omega
    have hev : Code.evaln fuel M (encode (x, trace)) = some (encode (cmd trace)) :=
      Option.mem_def.1 (Code.evaln_mono ((le_max_left _ _).trans hfuel) hs)
    have hbs : (Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd)) =
        some (cmd trace) := by
      rw [hev]
      change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
      exact encodek (cmd trace)
    have het := hFt fuel ((le_max_left _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    have hef := hFf fuel ((le_max_right _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    simp only [evalTree, specTree, hbs, hr, het, hef]
  | @step_query D₀ cmd trace q hq _ _ iht ihf =>
    intro hc
    have hmem : encode (cmd trace) ∈ Code.eval M (encode (x, trace)) := by
      rw [hc trace, Part.mem_some_iff]
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
    obtain ⟨Ft, hFt⟩ := iht hc
    obtain ⟨Ff, hFf⟩ := ihf hc
    refine ⟨max s (max Ft Ff), fun fuel hfuel d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd' : D₀ ≤ d' := by omega
    have hev : Code.evaln fuel M (encode (x, trace)) = some (encode (cmd trace)) :=
      Option.mem_def.1 (Code.evaln_mono ((le_max_left _ _).trans hfuel) hs)
    have hbs : (Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd)) =
        some (cmd trace) := by
      rw [hev]
      change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
      exact encodek (cmd trace)
    have het := hFt fuel ((le_max_left _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    have hef := hFf fuel ((le_max_right _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    simp only [evalTree, specTree, hbs, hq, het, hef]

/-- Exact evaluation theorem for bounded-depth probabilistic oracle machines: `acceptProb` and
`rejectProb` equal `(specTree cmd O D [])`, and the machine halts almost surely. -/
theorem acceptProb_rejectProb_of_bounded {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (hc : ∀ trace, Code.eval M (encode (x, trace)) = Part.some (encode (cmd trace)))
    {D : ℕ} (hB : IsBoundedCmd D cmd []) (O : Query → ℝ) :
    acceptProb M x O = (specTree cmd O D []).1 ∧
    rejectProb M x O = (specTree cmd O D []).2 ∧
    acceptProb M x O + rejectProb M x O = 1 := by
  obtain ⟨F, hF⟩ := exists_fuel_evalTree_eq_specTree O hB hc
  set N₀ := max F D
  have heq_N₀ : evalTree N₀ M x O N₀ [] = specTree cmd O D [] :=
    hF N₀ (le_max_left F D) N₀ (le_max_right F D)
  have h1 : acceptProb M x O = (specTree cmd O D []).1 := by
    apply le_antisymm
    · refine ciSup_le fun n => (evalTree_le_specTree O hB hc n n).1
    · rw [← heq_N₀]
      exact le_ciSup (bddAbove_haltProbTrue M x O) N₀
  have h2 : rejectProb M x O = (specTree cmd O D []).2 := by
    apply le_antisymm
    · refine ciSup_le fun n => (evalTree_le_specTree O hB hc n n).2.1
    · rw [← heq_N₀]
      exact le_ciSup (bddAbove_haltProbFalse M x O) N₀
  exact ⟨h1, h2, by rw [h1, h2]; exact (evalTree_le_specTree O hB hc 0 0).2.2⟩

/-- **Fallenstein–Taylor / Leike–Taylor–Fallenstein Reflective Consistency**
(`1508.04145` Def. 2.2 & §7, `1609.05058` Def. 2) on a query subset `R : Set Query`:
* Every oracle probability `O q` lies in `[0, 1]`;
* For `(M, x, p) ∈ R`, if `P(M^O(x) = 1) > threshVal p`, then `O (M, x, p) = 1`;
* For `(M, x, p) ∈ R`, if `P(M^O(x) = 0) > 1 - threshVal p` (equivalently `1 - rejectProb < p`,
  so even assigning all non-halting mass to `1` stays below `p`), then `O (M, x, p) = 0`. -/
structure IsReflectiveOracleOn (R : Set Query) (O : Query → ℝ) : Prop where
  mem_Icc : ∀ q : Query, O q ∈ Set.Icc (0 : ℝ) 1
  gt_imp_one : ∀ ⦃q : Query⦄, q ∈ R →
    threshVal q.2.2 < acceptProb q.1 q.2.1 O → O q = 1
  lt_imp_zero : ∀ ⦃q : Query⦄, q ∈ R →
    1 - threshVal q.2.2 < rejectProb q.1 q.2.1 O → O q = 0

/-- An oracle `O : Query → ℝ` is **reflective** when it is reflective on `Set.univ` (all queries). -/
def IsReflectiveOracle (O : Query → ℝ) : Prop :=
  IsReflectiveOracleOn Set.univ O

theorem isReflectiveOracle_iff (O : Query → ℝ) :
    IsReflectiveOracle O ↔
      (∀ q, O q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ M x p, threshVal p < acceptProb M x O → O (M, x, p) = 1) ∧
      (∀ M x p, 1 - threshVal p < rejectProb M x O → O (M, x, p) = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun M x p h => h2 trivial h, fun M x p h => h3 trivial h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun ⟨M, x, p⟩ _ h => h2 M x p h, fun ⟨M, x, p⟩ _ h => h3 M x p h⟩

/-! ### Self-referential liar machine and deterministic impossibility -/

/-- Step specification of the self-referential liar machine parameterized by its own `Code` `c`:
at `[]`, queries `(c, 0, 1/2)`; at `b :: _`, halts and outputs `!b`. -/
def liarCmd (c : Code) : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inr (c, 0, halfThresh))
  | b :: _ => Sum.inl (!b)

theorem computable_liarStep :
    Computable₂ fun (c : Code) (n : ℕ) =>
      let xt := (decode (α := ℕ × List Bool) n).getD (0, [])
      encode (liarCmd c xt.2) := by
  have hxt : Computable fun p : Code × ℕ =>
      (decode (α := ℕ × List Bool) p.2).getD (0, []) :=
    Computable.option_getD (Computable.decode.comp Computable.snd) (Computable.const (0, []))
  have htr : Computable fun p : Code × ℕ =>
      ((decode (α := ℕ × List Bool) p.2).getD (0, [])).2 :=
    Computable.snd.comp hxt
  have hnil : Computable fun p : Code × ℕ =>
      decide (((decode (α := ℕ × List Bool) p.2).getD (0, [])).2 = []) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const ([] : List Bool))).to_comp.comp htr
  have hq : Computable fun p : Code × ℕ =>
      (Sum.inr (Sum.inr (p.1, (0 : ℕ), halfThresh)) : OracleCmd) :=
    (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.pair Primrec.id (Primrec.const ((0 : ℕ), halfThresh))))).to_comp.comp Computable.fst
  have hhead : Computable fun p : Code × ℕ =>
      (Sum.inl (!(((decode (α := ℕ × List Bool) p.2).getD (0, [])).2.headD false)) : OracleCmd) := by
    have h0 : Primrec fun l : List Bool => l.headD false :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
        (Primrec.const false)).of_eq fun l => by cases l <;> rfl
    exact (Primrec.sumInl.comp (Primrec.not.comp h0)).to_comp.comp htr
  have hcmd : Computable fun p : Code × ℕ =>
      liarCmd p.1 ((decode (α := ℕ × List Bool) p.2).getD (0, [])).2 := by
    refine (Computable.cond hnil hq hhead).of_eq fun ⟨c, n⟩ => ?_
    rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> rfl
  exact (Computable.encode.comp hcmd).to₂

/-- Existence of the Kleene-quined self-referential `liarMachine : Code` via Kleene's Second
Recursion Theorem (`Nat.Partrec.Code.fixed_point₂`). -/
theorem exists_liarMachine :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarCmd c trace)) := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ computable_liarStep.partrec₂
  refine ⟨c, fun x trace => ?_⟩
  rw [congrFun hc (encode (x, trace))]
  simp [encodek]

/-- Concrete Kleene-quined liar machine `M^O() = 1 - O(M, 0, 1/2)` (`1508.04145` §2, `1609.05058` Ex. 3). -/
noncomputable def liarMachine : Code :=
  Classical.choose exists_liarMachine

/-- The self-referential query `(liarMachine, 0, 1/2)`. -/
noncomputable def liarQuery : Query :=
  (liarMachine, 0, halfThresh)

theorem liarMachine_accept_reject {O : Query → ℝ} (hO : O liarQuery ∈ Set.Icc (0 : ℝ) 1) :
    acceptProb liarMachine 0 O = 1 - O liarQuery ∧
    rejectProb liarMachine 0 O = O liarQuery ∧
    acceptProb liarMachine 0 O + rejectProb liarMachine 0 O = 1 := by
  have hc : ∀ trace, Code.eval liarMachine (encode ((0 : ℕ), trace)) =
      Part.some (encode (liarCmd liarMachine trace)) :=
    Classical.choose_spec exists_liarMachine 0
  have hB : IsBoundedCmd 2 (liarCmd liarMachine) [] :=
    IsBoundedCmd.step_query liarQuery rfl
      (IsBoundedCmd.halt false rfl)
      (IsBoundedCmd.halt true rfl)
  obtain ⟨ha, hr, hsum⟩ := acceptProb_rejectProb_of_bounded hc hB O
  have hclamp : clamp01 (O (liarMachine, 0, halfThresh)) = O liarQuery :=
    clamp01_of_mem_Icc hO
  have hspec : specTree (liarCmd liarMachine) O 2 [] = (1 - O liarQuery, O liarQuery) := by
    simp only [specTree, liarCmd, List.nil_append, Bool.not_true, Bool.not_false, hclamp]
    ext <;> ring
  rw [hspec] at ha hr
  exact ⟨ha, hr, hsum⟩

/-- **Diagonal Fixed-Point Characterization (`1508.04145` §2, `1609.05058` Example 3)**:
every oracle reflective on `{liarQuery}` (and in particular every reflective oracle) MUST assign
probability `1 / 2` to `liarQuery`. -/
theorem reflectiveOn_liar_eq_half {O : Query → ℝ}
    (hO : IsReflectiveOracleOn {liarQuery} O) :
    O liarQuery = 1 / 2 := by
  obtain ⟨ha, hr, _⟩ := liarMachine_accept_reject (hO.mem_Icc liarQuery)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt_acc : threshVal liarQuery.2.2 < acceptProb liarQuery.1 liarQuery.2.1 O := by
      change threshVal halfThresh < acceptProb liarMachine 0 O
      rw [threshVal_halfThresh, ha]
      linarith
    have hone := hO.gt_imp_one (Set.mem_singleton liarQuery) hgt_acc
    linarith
  · have hgt_rej : 1 - threshVal liarQuery.2.2 < rejectProb liarQuery.1 liarQuery.2.1 O := by
      change 1 - threshVal halfThresh < rejectProb liarMachine 0 O
      rw [threshVal_halfThresh, hr]
      linarith
    have hzero := hO.lt_imp_zero (Set.mem_singleton liarQuery) hgt_rej
    linarith

theorem reflective_liar_eq_half {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O liarQuery = 1 / 2 :=
  reflectiveOn_liar_eq_half
    ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩

/-- **Deterministic Self-Referential Impossibility (`1508.04145` §§1–2)**: no `{0, 1}`-valued
deterministic oracle `D : Query → Bool` can be reflective. -/
theorem no_deterministic_reflective_oracle (D : Query → Bool) :
    ¬ IsReflectiveOracle (fun q => if D q then (1 : ℝ) else 0) := by
  intro hR
  have hhalf := reflective_liar_eq_half hR
  rcases hD : D liarQuery with _ | _ <;> simp [hD] at hhalf

/-- Pure `Nat.Partrec.Code` Turing diagonalization: no total computable `{false, true}` predictor
`pred : Code → Bool` can faithfully decide whether `c` on `0` halts and outputs `encode true`. -/
theorem no_computable_self_flip_predictor {pred : Code → Bool} (hpred : Computable pred) :
    ∃ c : Code, (∃ b : Bool, Code.eval c 0 = Part.some (encode b)) ∧
      (Code.eval c 0 = Part.some (encode true) ↔ pred c = false) := by
  have hstep : Computable₂ fun (c : Code) (_ : ℕ) => encode (!pred c) :=
    (Computable.encode.comp ((Primrec.not.to_comp).comp (hpred.comp Computable.fst))).to₂
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hstep.partrec₂
  have hc0 : Code.eval c 0 = Part.some (encode (!pred c)) := by
    simpa using congrFun hc 0
  refine ⟨c, ⟨!pred c, hc0⟩, ?_⟩
  rw [hc0]
  cases pred c <;> simp

/-! ### Unconditional Existence of Reflective Oracles (`1508.04145` Theorem 2.1) -/

private theorem eq_one_of_clamp01_add_sub {x u d : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : 0 < u) (hd : d = 0)
    (hfix : clamp01 (x + u - d) = x) : x = 1 := by
  subst hd
  rw [sub_zero] at hfix
  by_contra hne
  have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
  unfold clamp01 at hfix
  rcases le_or_gt 1 (x + u) with hge | hlt'
  · rw [min_eq_left hge, max_eq_right zero_le_one] at hfix
    linarith
  · rw [min_eq_right hlt'.le, max_eq_right (by linarith [hx.1])] at hfix
    linarith

private theorem eq_zero_of_clamp01_add_sub {x u d : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u = 0) (hd : 0 < d)
    (hfix : clamp01 (x + u - d) = x) : x = 0 := by
  subst hu
  rw [add_zero] at hfix
  by_contra hne
  have hgt : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
  unfold clamp01 at hfix
  have hmin : min 1 (x - d) = x - d := min_eq_right (by linarith [hx.2])
  rw [hmin] at hfix
  rcases le_or_gt (x - d) 0 with hle | hpos
  · rw [max_eq_left hle] at hfix
    linarith
  · rw [max_eq_right hpos.le] at hfix
    linarith

/-- **Fallenstein–Taylor Existence & Extension Theorem (`1508.04145` Theorem 2.1(ii))**:
for every base oracle `O₀ : Query → ℝ` with values in `[0, 1]` and every query set `R : Set Query`,
there exists an oracle `O` that is reflective on `R` and agrees with `O₀` on `Rᶜ`. -/
theorem exists_reflectiveOracleOn_extending (R : Set Query) {O₀ : Query → ℝ}
    (hO₀ : ∀ q, O₀ q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ O : Query → ℝ, IsReflectiveOracleOn R O ∧ ∀ q, q ∉ R → O q = O₀ q := by
  classical
  let Ω := Query → Set.Icc (0 : ℝ) 1
  let o0 : Ω := fun q => ⟨O₀ q, hO₀ q⟩
  -- Closed constraint sets indexed by `(q : Query) × (N : ℕ)`:
  let C : Query × ℕ → Set Ω := fun ⟨q, N⟩ =>
    if q ∈ R then
      ({ω : Ω | haltProbTrue q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤ threshVal q.2.2} ∪
        {ω : Ω | (ω q : ℝ) = 1}) ∩
      ({ω : Ω | haltProbFalse q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤ 1 - threshVal q.2.2} ∪
        {ω : Ω | (ω q : ℝ) = 0})
    else
      {ω : Ω | ω q = o0 q}
  have hclosed : ∀ idx : Query × ℕ, IsClosed (C idx) := by
    rintro ⟨q, N⟩
    dsimp only [C]
    split_ifs with hq
    · have hcT : IsClosed {ω : Ω | haltProbTrue q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤
          threshVal q.2.2} :=
        isClosed_le (continuous_haltProbTrue_icc q.1 q.2.1 N) continuous_const
      have hc1 : IsClosed {ω : Ω | (ω q : ℝ) = 1} :=
        isClosed_eq (continuous_subtype_val.comp (continuous_apply q)) continuous_const
      have hcF : IsClosed {ω : Ω | haltProbFalse q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤
          1 - threshVal q.2.2} :=
        isClosed_le (continuous_haltProbFalse_icc q.1 q.2.1 N) continuous_const
      have hc0 : IsClosed {ω : Ω | (ω q : ℝ) = 0} :=
        isClosed_eq (continuous_subtype_val.comp (continuous_apply q)) continuous_const
      exact (hcT.union hc1).inter (hcF.union hc0)
    · exact isClosed_eq (continuous_apply q) continuous_const
  have hfip : ∀ S : Finset (Query × ℕ), (⋂ idx ∈ S, C idx).Nonempty := by
    intro S
    let F : Finset Query := (S.image Prod.fst).filter (· ∈ R)
    let Nmax : ℕ := S.sup Prod.snd
    let extO : (F → Set.Icc (0 : ℝ) 1) → Ω := fun y q =>
      if hq : q ∈ F then y ⟨q, hq⟩ else o0 q
    have hcont_ext : Continuous extO := by
      refine continuous_pi fun q => ?_
      dsimp only [extO]
      split_ifs with hq
      · exact continuous_apply (⟨q, hq⟩ : F)
      · exact continuous_const
    let Φ : (F → Set.Icc (0 : ℝ) 1) → (F → Set.Icc (0 : ℝ) 1) := fun y qsub =>
      let q := qsub.1
      let a := haltProbTrue q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax
      let b := haltProbFalse q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax
      let up := max 0 (a - threshVal q.2.2)
      let dn := max 0 (b - (1 - threshVal q.2.2))
      ⟨clamp01 ((y qsub : ℝ) + up - dn), clamp01_mem_Icc _⟩
    have hcont_Φ : Continuous Φ := by
      refine continuous_pi fun qsub => Continuous.subtype_mk ?_ _
      set q := qsub.1
      have ha : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbTrue q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbTrue_icc q.1 q.2.1 Nmax).comp hcont_ext
      have hb : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbFalse q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbFalse_icc q.1 q.2.1 Nmax).comp hcont_ext
      exact continuous_clamp01.comp
        (((continuous_subtype_val.comp (continuous_apply qsub)).add
          (continuous_const.max (ha.sub continuous_const))).sub
          (continuous_const.max (hb.sub continuous_const)))
    obtain ⟨y_star, hy_fix⟩ := exists_fixedPoint_pi_icc Φ hcont_Φ
    refine ⟨extO y_star, Set.mem_iInter₂.2 fun idx hmem => ?_⟩
    rcases idx with ⟨q, N⟩
    dsimp only [C]
    split_ifs with hqR
    · have hqF : q ∈ F := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Prod.fst hmem, hqR⟩
      have hN_le : N ≤ Nmax := Finset.le_sup (f := Prod.snd) hmem
      have hcoord : (Φ y_star ⟨q, hqF⟩ : ℝ) = (y_star ⟨q, hqF⟩ : ℝ) :=
        congrArg Subtype.val (congrFun hy_fix ⟨q, hqF⟩)
      have hext_q : (extO y_star q : ℝ) = (y_star ⟨q, hqF⟩ : ℝ) := by
        simp [extO, hqF]
      set a := haltProbTrue q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) Nmax
      set b := haltProbFalse q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) Nmax
      have hab : a + b ≤ 1 := (haltProb_bounds q.1 q.2.1 _ Nmax).2.2
      constructor
      · by_cases ha_le : haltProbTrue q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) N ≤
            threshVal q.2.2
        · exact .inl ha_le
        · right
          show (extO y_star q : ℝ) = 1
          have ha_gt : threshVal q.2.2 < a :=
            (not_le.1 ha_le).trans_le (monotone_haltProbTrue _ _ _ hN_le)
          have hup_pos : 0 < max 0 (a - threshVal q.2.2) :=
            lt_max_of_lt_right (sub_pos.2 ha_gt)
          have hdn_zero : max 0 (b - (1 - threshVal q.2.2)) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_one_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_pos hdn_zero hcoord
      · by_cases hb_le : haltProbFalse q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) N ≤
            1 - threshVal q.2.2
        · exact .inl hb_le
        · right
          show (extO y_star q : ℝ) = 0
          have hb_gt : 1 - threshVal q.2.2 < b :=
            (not_le.1 hb_le).trans_le (monotone_haltProbFalse _ _ _ hN_le)
          have hdn_pos : 0 < max 0 (b - (1 - threshVal q.2.2)) :=
            lt_max_of_lt_right (sub_pos.2 hb_gt)
          have hup_zero : max 0 (a - threshVal q.2.2) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_zero_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_zero hdn_pos hcoord
    · have hqF : q ∉ F := fun hm => hqR (Finset.mem_filter.1 hm).2
      simp [extO, hqF]
  -- Apply Tychonoff compactness of `Ω = Query → Set.Icc (0 : ℝ) 1`:
  obtain ⟨ω, hω⟩ := CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨fun q => (ω q : ℝ), ⟨fun q => (ω q).2, ?_, ?_⟩, ?_⟩
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbTrue q.1 q.2.1 _)).1 hgt
    have hmem := Set.mem_iInter.1 hω (q, N)
    dsimp only [C] at hmem
    rw [ite_eq_left hqR] at hmem
    rcases hmem.1 with hle | heq1
    · exact absurd hN (not_lt.2 hle)
    · exact heq1
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbFalse q.1 q.2.1 _)).1 hgt
    have hmem := Set.mem_iInter.1 hω (q, N)
    dsimp only [C] at hmem
    rw [ite_eq_left hqR] at hmem
    rcases hmem.2 with hle | heq0
    · exact absurd hN (not_lt.2 hle)
    · exact heq0
  · intro q hqR
    have hmem := Set.mem_iInter.1 hω (q, 0)
    dsimp only [C] at hmem
    rw [ite_eq_right hqR] at hmem
    exact congrArg Subtype.val hmem

/-- **Fallenstein–Taylor Reflective Oracle Existence Theorem (`1508.04145` Theorem 2.1(i),
`1609.05058` Theorem 4)**: there exists a reflective oracle `O : Query → ℝ`. -/
theorem exists_reflectiveOracle : ∃ O : Query → ℝ, IsReflectiveOracle O := by
  obtain ⟨O, hO, _⟩ := exists_reflectiveOracleOn_extending Set.univ
    (O₀ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  exact ⟨O, hO⟩

end ReflectiveOracles

/-! ## 3. Reflective Completion, Reflective Solomonoff Induction, and Incomplete Models -/

section ReflectiveSolomonoff

/-- Depth-`k` dyadic binary search over threshold intervals `[num / 2^s, (num + 1) / 2^s]`
querying `O` at the midpoint `(2 * num + 1) / 2^(s + 1)` (`1609.05058` §2.2). -/
noncomputable def binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, s, num => (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ)
  | k + 1, s, num =>
    let p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
      (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)

private theorem threshVal_dyadicMid (s num : ℕ) :
    threshVal (2 * num + 1, 2 ^ (s + 1) - 1) = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
  unfold threshVal
  have hge : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
  have hden : ((2 ^ (s + 1) - 1 : ℕ) : ℝ) + 1 = (2 ^ (s + 1) : ℝ) := by
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hden]
  push_cast
  rfl

theorem binSearchFrom_bounds (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ)
  | 0, s, num => by
    simp only [binSearchFrom, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    constructor
    · rw [div_le_div_iff₀ h2 (by positivity)]; ring_nf; linarith
    · rw [div_le_div_iff₀ (by positivity) h2]; ring_nf; linarith
  | k + 1, s, num => by
    simp only [binSearchFrom]
    obtain ⟨hu1, hu2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num + 1)
    obtain ⟨hl1, hl2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num)
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hlow_u : (num : ℝ) / (2 ^ s : ℝ) ≤ ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ h2 (by positivity)]; push_cast; ring_nf; linarith
    have hlow_l : (num : ℝ) / (2 ^ s : ℝ) = ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp
    have hhigh_u : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp; ring
    have hhigh_l : (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) ≤
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ (by positivity) h2]; push_cast; ring_nf; linarith
    exact ⟨by nlinarith, by nlinarith⟩

theorem abs_binSearchFrom_succ_sub_le (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      |binSearchFrom M x O (k + 1) s num - binSearchFrom M x O k s num| ≤
        (1 / 2 : ℝ) ^ (s + k + 2)
  | 0, s, num => by
    simp only [binSearchFrom, Nat.add_zero]
    set p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hdiff : p * ((2 * ((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) +
        (1 - p) * ((2 * ((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) -
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        (2 * p - 1) * (1 / 2 : ℝ) ^ (s + 2) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      push_cast
      rw [one_div, inv_pow]
      field_simp
      ring
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2) := pow_pos (by norm_num) (s + 2)
    rw [hdiff, abs_mul, abs_of_pos hpow_pos]
    have habs : |2 * p - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs hpow_pos.le
  | k + 1, s, num => by
    rw [binSearchFrom]
    nth_rw 3 [binSearchFrom]
    set p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hp0 : 0 ≤ p := (clamp01_mem_Icc _).1
    have hp1 : p ≤ 1 := (clamp01_mem_Icc _).2
    have ihu := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num + 1)
    have ihl := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num)
    have hexp : s + 1 + k + 2 = s + (k + 1) + 2 := by omega
    rw [hexp] at ihu ihl
    have hcomb : (p * binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O (k + 1) (s + 1) (2 * num)) -
        (p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)) =
        p * (binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)) +
          (1 - p) * (binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)) := by ring
    rw [hcomb]
    calc |p * _ + (1 - p) * _|
        ≤ |p * _| + |(1 - p) * _| := abs_add_le _ _
      _ = p * |binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)| +
          (1 - p) * |binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.2 hp1)]
      _ ≤ p * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) +
          (1 - p) * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by nlinarith
      _ = (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by ring

theorem cauchySeq_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    CauchySeq (fun k => binSearchFrom M x O k 0 0) := by
  refine cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num) fun k => ?_
  rw [dist_comm, Real.dist_eq]
  have h := abs_binSearchFrom_succ_sub_le M x O k 0 0
  have heq : (1 / 2 : ℝ) ^ (0 + k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [Nat.zero_add, pow_add]; ring
  rwa [heq] at h

/-- **Reflectively Completed Acceptance Probability (`λ̄_M^O(1 | x)`, `1609.05058` §2.2,
`2611.14454` §1.1)**: the Cauchy limit of dyadic binary search on `O` for `(M, x)`. -/
noncomputable def completedProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  limUnder atTop (fun k => binSearchFrom M x O k 0 0)

theorem tendsto_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    Tendsto (fun k => binSearchFrom M x O k 0 0) atTop (𝓝 (completedProb M x O)) :=
  (cauchySeq_binSearchFrom M x O).tendsto_limUnder

theorem completedProb_mem_Icc (M : Code) (x : ℕ) (O : Query → ℝ) :
    completedProb M x O ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := tendsto_binSearchFrom M x O
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).1),
    le_of_tendsto_of_tendsto ht tendsto_const_nhds
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).2)⟩

private theorem binSearchFrom_reflective_sandwich {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (x : ℕ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ 1 - rejectProb M x O →
      acceptProb M x O ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ) →
      acceptProb M x O - (1 / 2 : ℝ) ^ (s + k + 1) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (s + k + 1)
  | 0, s, num, hL, hR => by
    simp only [binSearchFrom, Nat.add_zero]
    have hmid_L : ((num : ℝ) + 1) / (2 ^ s : ℝ) - (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    have hmid_R : (num : ℝ) / (2 ^ s : ℝ) + (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    exact ⟨by linarith, by linarith⟩
  | k + 1, s, num, hL, hR => by
    simp only [binSearchFrom]
    set q : Query := (M, x, (2 * num + 1, 2 ^ (s + 1) - 1))
    have hmid : threshVal q.2.2 = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) :=
      threshVal_dyadicMid s num
    have hp_eq : clamp01 (O q) = O q := clamp01_of_mem_Icc (hO.mem_Icc q)
    rw [hp_eq]
    have hexp : s + 1 + k + 1 = s + (k + 1) + 1 := by omega
    have hu_R : acceptProb M x O ≤ (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      have heq : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
          ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp; ring
      rwa [heq]
    have hl_L : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
      have heq : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) = (num : ℝ) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp
      rwa [heq]
    have hab : acceptProb M x O ≤ 1 - rejectProb M x O := by
      linarith [acceptProb_add_rejectProb_le_one M x O]
    rcases lt_or_ge (threshVal q.2.2) (acceptProb M x O) with hlt_a | hge_a
    · -- `mid < acceptProb`: reflectivity forces `O q = 1`:
      have hOq : O q = 1 := hO.gt_imp_one trivial hlt_a
      have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
        push_cast; linarith
      obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
        hu_L hu_R
      rw [hexp] at ihu1 ihu2
      rw [hOq]
      exact ⟨by linarith, by linarith⟩
    · rcases lt_or_ge (1 - rejectProb M x O) (threshVal q.2.2) with hgt_b | hle_b
      · -- `mid > 1 - rejectProb`: reflectivity forces `O q = 0`:
        have hOq : O q = 0 := hO.lt_imp_zero trivial (by linarith)
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihl1 ihl2
        rw [hOq]
        exact ⟨by linarith, by linarith⟩
      · -- `acceptProb ≤ mid ≤ 1 - rejectProb`: both halves intersect `[a, b]`:
        have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
          push_cast; linarith
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
          hu_L hu_R
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihu1 ihu2 ihl1 ihl2
        obtain ⟨hp0, hp1⟩ := hO.mem_Icc q
        exact ⟨by nlinarith, by nlinarith⟩

/-- **Reflective Completion Sandwich (`1609.05058` §2.2, `2611.14454` §1.1)**:
for every reflective oracle `O`, `completedProb M x O` reassigns only non-halting probability mass:
`acceptProb M x O ≤ completedProb M x O ≤ 1 - rejectProb M x O`. -/
theorem acceptProb_le_completedProb_and_le_one_sub_rejectProb {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (M : Code) (x : ℕ) :
    acceptProb M x O ≤ completedProb M x O ∧
    completedProb M x O ≤ 1 - rejectProb M x O := by
  have ht := tendsto_binSearchFrom M x O
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hL0 : (0 : ℝ) / (2 ^ 0 : ℝ) ≤ 1 - rejectProb M x O := by
    simp [sub_nonneg, rejectProb_le_one M x O]
  have hR0 : acceptProb M x O ≤ ((0 : ℝ) + 1) / (2 ^ 0 : ℝ) := by
    simpa using acceptProb_le_one M x O
  constructor
  · have hlow : Tendsto (fun k => acceptProb M x O - (1 / 2 : ℝ) ^ (k + 1)) atTop
        (𝓝 (acceptProb M x O)) := by
      simpa using tendsto_const_nhds.sub hpow
    exact le_of_tendsto_of_tendsto hlow ht <| Eventually.of_forall fun k => by
      simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).1
  · have hhigh : Tendsto (fun k => 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (k + 1)) atTop
        (𝓝 (1 - rejectProb M x O)) := by
      simpa using tendsto_const_nhds.add hpow
    exact le_of_tendsto_of_tendsto ht hhigh <| Eventually.of_forall fun k => by
      simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).2

/-- When `M` halts almost surely on `x` (`acceptProb + rejectProb = 1`), reflective completion
leaves its acceptance probability unchanged (`2611.14454` §1.1). -/
theorem completedProb_eq_acceptProb_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} {x : ℕ} (hhalts : acceptProb M x O + rejectProb M x O = 1) :
    completedProb M x O = acceptProb M x O := by
  obtain ⟨h1, h2⟩ := acceptProb_le_completedProb_and_le_one_sub_rejectProb hO M x
  linarith

/-! ### Raw `O`-Oracle Semimeasures vs. Completed `O`-Oracle Probability Measures -/

/-- Sub-probability kernel induced directly by `M`'s raw acceptance/rejection probabilities. -/
noncomputable def rawOracleKernel (M : Code) (O : Query → ℝ) : Kernel Bool where
  toFun h b :=
    if b then ENNReal.ofReal (acceptProb M (encode h) O)
    else ENNReal.ofReal (rejectProb M (encode h) O)
  sum_le_one h := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (acceptProb_nonneg _ _ _) (rejectProb_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (by linarith [acceptProb_add_rejectProb_le_one M (encode h) O])

/-- Raw `O`-oracle sequential semimeasure `λ_M^O` (`1609.05058` eq. (1)). -/
noncomputable def oracleSemimeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (rawOracleKernel M O).pathProb

theorem isSemimeasure_oracleSemimeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (oracleSemimeasure M O) :=
  (rawOracleKernel M O).isSemimeasure_pathProb

/-- Stochastic kernel induced by `M`'s reflectively completed probabilities `completedProb`. -/
noncomputable def completedKernel (M : Code) (O : Query → ℝ) : Kernel Bool where
  toFun h b :=
    if b then ENNReal.ofReal (completedProb M (encode h) O)
    else ENNReal.ofReal (1 - completedProb M (encode h) O)
  sum_le_one h := by
    obtain ⟨hc0, hc1⟩ := completedProb_mem_Icc M (encode h) O
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hc0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem isStochastic_completedKernel (M : Code) (O : Query → ℝ) :
    (completedKernel M O).IsStochastic := by
  intro h
  obtain ⟨hc0, hc1⟩ := completedProb_mem_Icc M (encode h) O
  rw [Fintype.sum_bool]
  simp only [completedKernel, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hc0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- **Reflectively Completed Measure `λ̄_M^O`** (`1609.05058` §2.2, `2611.14454` §2.1). -/
noncomputable def completedMeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (completedKernel M O).pathProb

theorem isMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsMeasure (completedMeasure M O) :=
  Kernel.isMeasure_pathProb (isStochastic_completedKernel M O)

theorem isSemimeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (completedMeasure M O) :=
  (isMeasure_completedMeasure M O).isSemimeasure

/-- **Completion Monotonicity (`1609.05058` §2.2: `λ̄_T^O(x) ≥ λ_T^O(x)`)**:
under a reflective oracle `O`, `completedMeasure M O` dominates `oracleSemimeasure M O` everywhere
with constant `1`. -/
theorem oracleSemimeasure_le_completedMeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    oracleSemimeasure M O h ≤ completedMeasure M O h := by
  have hstep : ∀ (pre t : List Bool),
      Kernel.pathProbFrom (rawOracleKernel M O) pre t ≤
        Kernel.pathProbFrom (completedKernel M O) pre t := by
    intro pre t
    induction t generalizing pre with
    | nil => simp
    | cons b t ih =>
      simp only [Kernel.pathProbFrom_cons]
      refine mul_le_mul' ?_ (ih (pre ++ [b]))
      obtain ⟨h1, h2⟩ := acceptProb_le_completedProb_and_le_one_sub_rejectProb hO M (encode pre)
      cases b
      · simp only [rawOracleKernel, completedKernel, Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [rawOracleKernel, completedKernel, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal h1
  exact hstep [] h

/-- When `M` halts almost surely at every history, its reflective completion `completedMeasure M O`
coincides identically with `oracleSemimeasure M O`. -/
theorem completedMeasure_eq_oracleSemimeasure_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} (hhalts : ∀ h : List Bool, acceptProb M (encode h) O + rejectProb M (encode h) O = 1) :
    completedMeasure M O = oracleSemimeasure M O := by
  have hk : completedKernel M O = rawOracleKernel M O := by
    ext h b
    have heq := completedProb_eq_acceptProb_of_halts hO (hhalts h)
    have hrej : 1 - acceptProb M (encode h) O = rejectProb M (encode h) O := by
      linarith [hhalts h]
    cases b <;> simp [completedKernel, rawOracleKernel, heq, hrej]
  unfold completedMeasure oracleSemimeasure
  rw [hk]

/-! ### Universal Reflective Solomonoff Mixture `reflectiveM O` (`2611.14454` §2.1) -/

/-- Universal prior weight `2^{-(i + 1)}` on the `i`-th `Code` in `Denumerable.ofNat Code`. -/
noncomputable def reflectiveWeight (i : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (i + 1)

theorem tsum_reflectiveWeight : ∑' i : ℕ, reflectiveWeight i = 1 := by
  have h : (fun i : ℕ => reflectiveWeight i) = fun i : ℕ => (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ i := by
    funext i; simp [reflectiveWeight, pow_succ, mul_comm]
  rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by simp) (by
    simpa [one_div] using (ENNReal.inv_two_add_inv_two).symm)
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- **Universal `O`-Reflective Solomonoff Predictor `reflectiveM O`** (`2611.14454` §2.1, `ξ^O`):
countable mixture `∑' i, 2^{-(i + 1)} * completedMeasure (ofNat Code i) O` over all `O`-oracle
probabilistic Turing machines. -/
noncomputable def reflectiveM (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)

/-- **`reflectiveM O` is a proper probability measure** (`IsMeasure`), not merely a semimeasure. -/
theorem isMeasure_reflectiveM (O : Query → ℝ) : IsMeasure (reflectiveM O) where
  nil := by
    simp only [reflectiveM, mixture, (isMeasure_completedMeasure _ O).nil, mul_one]
    exact tsum_reflectiveWeight
  additive h := by
    simp only [reflectiveM, mixture]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun i => ?_
    rw [← Finset.mul_sum, (isMeasure_completedMeasure (ofNat Code i) O).additive h]

theorem isSemimeasure_reflectiveM (O : Query → ℝ) : IsSemimeasure (reflectiveM O) :=
  (isMeasure_reflectiveM O).isSemimeasure

/-- **Universal Dominance over `O`-Completed Environments (`2611.14454` §2.1)**:
`reflectiveM O` multiplicatively dominates `completedMeasure M O` for every `M : Code` with explicit
weight `2^{-(encode M + 1)} > 0`. -/
theorem reflectiveM_dominates_completed (O : Query → ℝ) (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * completedMeasure M O h ≤ reflectiveM O h := by
  have h := mul_le_mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)
    (encode M) h
  simpa [reflectiveM, reflectiveWeight, ofNat_encode] using h

/-- **Universal Dominance over Raw `O`-Oracle Semimeasures**: under any reflective oracle `O`,
`reflectiveM O` multiplicatively dominates `oracleSemimeasure M O` for every `M : Code`. -/
theorem reflectiveM_dominates_semimeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * oracleSemimeasure M O h ≤ reflectiveM O h :=
  (mul_le_mul_right (oracleSemimeasure_le_completedMeasure hO M h) _).trans
    (reflectiveM_dominates_completed O M h)

/-- Step command of the fair-coin oracle machine: flips a `1/2` coin and outputs its result. -/
def fairCoinCmd : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inl halfThresh)
  | b :: _ => Sum.inl b

theorem exists_fairCoinOracleCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (fairCoinCmd trace)) := by
  have htr : Computable fun n : ℕ => ((decode (α := ℕ × List Bool) n).getD (0, [])).2 :=
    Computable.snd.comp (Computable.option_getD Computable.decode (Computable.const (0, [])))
  have hnil : Computable fun n : ℕ =>
      decide (((decode (α := ℕ × List Bool) n).getD (0, [])).2 = []) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const ([] : List Bool))).to_comp.comp htr
  have h0 : Primrec fun l : List Bool => l.headD false :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
      (Primrec.const false)).of_eq fun l => by cases l <;> rfl
  have hcmd : Computable fun n : ℕ =>
      fairCoinCmd ((decode (α := ℕ × List Bool) n).getD (0, [])).2 :=
    (Computable.cond hnil
      (Computable.const (Sum.inr (Sum.inl halfThresh) : OracleCmd))
      ((Primrec.sumInl.comp h0).to_comp.comp htr)).of_eq fun n => by
      rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Computable.encode.comp hcmd).partrec)
  refine ⟨c, fun x trace => ?_⟩
  rw [hc]
  simp [encodek]

noncomputable def fairCoinOracleCode : Code :=
  Classical.choose exists_fairCoinOracleCode

theorem completedMeasure_fairCoinOracleCode {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure fairCoinOracleCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
  have hprob : ∀ x : List Bool,
      completedProb fairCoinOracleCode (encode x) O = 1 / 2 := by
    intro x
    have hc : ∀ trace, Code.eval fairCoinOracleCode (encode (encode x, trace)) =
        Part.some (encode (fairCoinCmd trace)) :=
      Classical.choose_spec exists_fairCoinOracleCode (encode x)
    have hB : IsBoundedCmd 2 fairCoinCmd [] :=
      IsBoundedCmd.step_coin halfThresh rfl
        (IsBoundedCmd.halt true rfl)
        (IsBoundedCmd.halt false rfl)
    obtain ⟨ha, _, hsum⟩ := acceptProb_rejectProb_of_bounded hc hB O
    rw [completedProb_eq_acceptProb_of_halts hO hsum, ha]
    have hcl : clamp01 (threshVal halfThresh) = 1 / 2 := by
      rw [threshVal_halfThresh]
      exact clamp01_of_mem_Icc ⟨by norm_num, by norm_num⟩
    simp only [specTree, fairCoinCmd, List.nil_append, hcl]
    ring
  induction h using List.reverseRecOn with
  | nil => simp [completedMeasure]
  | append_singleton x b ih =>
    rw [completedMeasure, Kernel.pathProb_append_singleton, ← completedMeasure, ih,
      List.length_append, List.length_singleton, pow_succ]
    congr 1
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    cases b
    · change ENNReal.ofReal (1 - completedProb fairCoinOracleCode (encode x) O) = 2⁻¹
      rw [hprob x, hsub, hhalf]
    · change ENNReal.ofReal (completedProb fairCoinOracleCode (encode x) O) = 2⁻¹
      rw [hprob x, hhalf]

/-- **`reflectiveM O` has full support (`2611.14454` §2.1)**: under any reflective oracle `O`,
every finite binary history `h` receives strictly positive probability. -/
theorem reflectiveM_pos {O : Query → ℝ} (hO : IsReflectiveOracle O) (h : List Bool) :
    0 < (reflectiveM O h).toReal := by
  refine ENNReal.toReal_pos ?_ ((isSemimeasure_reflectiveM O).ne_top h)
  have hdom := reflectiveM_dominates_completed O fairCoinOracleCode h
  rw [completedMeasure_fairCoinOracleCode hO h] at hdom
  have hpos : (2⁻¹ : ℝ≥0∞) ^ (encode fairCoinOracleCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp))
  exact fun h0 => hpos (le_antisymm (hdom.trans h0.le) zero_le)

/-- Concrete `O`-oracle environment embedding the self-referential reflective agent `liarMachine`
at every step: queries `liarQuery` and emits its answer as the stream bit. -/
noncomputable def liarStreamCmd : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inr liarQuery)
  | b :: _ => Sum.inl b

theorem exists_liarStreamCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarStreamCmd trace)) := by
  have htr : Computable fun n : ℕ => ((decode (α := ℕ × List Bool) n).getD (0, [])).2 :=
    Computable.snd.comp (Computable.option_getD Computable.decode (Computable.const (0, [])))
  have hnil : Computable fun n : ℕ =>
      decide (((decode (α := ℕ × List Bool) n).getD (0, [])).2 = []) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const ([] : List Bool))).to_comp.comp htr
  have h0 : Primrec fun l : List Bool => l.headD false :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
      (Primrec.const false)).of_eq fun l => by cases l <;> rfl
  have hcmd : Computable fun n : ℕ =>
      liarStreamCmd ((decode (α := ℕ × List Bool) n).getD (0, [])).2 :=
    (Computable.cond hnil
      (Computable.const (Sum.inr (Sum.inr liarQuery) : OracleCmd))
      ((Primrec.sumInl.comp h0).to_comp.comp htr)).of_eq fun n => by
      rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Computable.encode.comp hcmd).partrec)
  refine ⟨c, fun x trace => ?_⟩
  rw [hc]
  simp [encodek]

noncomputable def liarStreamCode : Code :=
  Classical.choose exists_liarStreamCode

/-- **Dominance over Embedded Self-Referential Agents**: `reflectiveM O` dominates the stream
environment `liarStreamCode` generated by querying `liarMachine`, and under any reflective oracle `O`
evaluates `liarStreamCode`'s exact uniform equilibrium law `2^{-|h|}`. -/
theorem reflectiveM_dominates_embedded_liar {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length ∧
    (2⁻¹ : ℝ≥0∞) ^ (encode liarStreamCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≤ reflectiveM O h := by
  have hprob : ∀ x : List Bool,
      completedProb liarStreamCode (encode x) O = 1 / 2 := by
    intro x
    have hc : ∀ trace, Code.eval liarStreamCode (encode (encode x, trace)) =
        Part.some (encode (liarStreamCmd trace)) :=
      Classical.choose_spec exists_liarStreamCode (encode x)
    have hB : IsBoundedCmd 2 liarStreamCmd [] :=
      IsBoundedCmd.step_query liarQuery rfl
        (IsBoundedCmd.halt true rfl)
        (IsBoundedCmd.halt false rfl)
    obtain ⟨ha, _, hsum⟩ := acceptProb_rejectProb_of_bounded hc hB O
    rw [completedProb_eq_acceptProb_of_halts hO hsum, ha]
    have hcl : clamp01 (O liarQuery) = 1 / 2 := by
      rw [clamp01_of_mem_Icc (hO.mem_Icc liarQuery), reflective_liar_eq_half hO]
    simp only [specTree, liarStreamCmd, List.nil_append, hcl]
    ring
  have heq : completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
    induction h using List.reverseRecOn with
    | nil => simp [completedMeasure]
    | append_singleton x b ih =>
      rw [completedMeasure, Kernel.pathProb_append_singleton, ← completedMeasure, ih,
        List.length_append, List.length_singleton, pow_succ]
      congr 1
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      cases b
      · change ENNReal.ofReal (1 - completedProb liarStreamCode (encode x) O) = 2⁻¹
        rw [hprob x, hsub, hhalf]
      · change ENNReal.ofReal (completedProb liarStreamCode (encode x) O) = 2⁻¹
        rw [hprob x, hhalf]
  exact ⟨heq, heq ▸ reflectiveM_dominates_completed O liarStreamCode h⟩

/-! ### Stick-Breaking Chronological Reflective Environments and `reflectiveChronM` -/

/-- Recursive stick-breaking probability vector on `Fin m` (`m ≥ 1`) generated from a sequence of
splitting fractions `f : ℕ → ℝ` in `[0, 1]`, summing identically to `1`. -/
noncomputable def stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, Fin m → ℝ
  | 0, i => i.elim0
  | 1, _ => 1
  | _ + 2, i =>
    Fin.cases (clamp01 (f 0))
      (fun j => (1 - clamp01 (f 0)) * stickBreak (fun k => f (k + 1)) j) i

theorem stickBreak_nonneg (f : ℕ → ℝ) : ∀ {m : ℕ} (i : Fin m), 0 ≤ stickBreak f i
  | 0, i => i.elim0
  | 1, _ => zero_le_one
  | m + 2, i => by
    refine Fin.cases ?_ ?_ i
    · exact (clamp01_mem_Icc (f 0)).1
    · intro j
      simp only [stickBreak, Fin.cases_succ]
      exact mul_nonneg (by linarith [(clamp01_mem_Icc (f 0)).2])
        (stickBreak_nonneg (fun k => f (k + 1)) j)

theorem sum_stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, 0 < m → ∑ i : Fin m, stickBreak f i = 1
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [stickBreak]
  | m + 2, _ => by
    rw [Fin.sum_univ_succ]
    simp only [stickBreak, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    rw [sum_stickBreak (fun k => f (k + 1)) (Nat.succ_pos m)]
    ring

/-- Step conditional `completedChronStep M O as es a e` over any finite nonempty percept type `E`. -/
noncomputable def completedChronStep {A E : Type} [Primcodable A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) (a : A) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal <|
    stickBreak (fun k => completedProb M (encode (as, es.length, a, k)) O)
      (Fintype.equivFin E e)

/-- Chronological environment `completedChronEnv M O` over `(A, E)` (`1609.05058` §3.2).
Percepts are indexed via `Fintype.equivFin E : E ≃ Fin (Fintype.card E)` so `[Primcodable E]` is
not required. -/
noncomputable def completedChronEnvFrom {A E : Type} [Primcodable A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) : List A → List E → List A → List E → ℝ≥0∞
  | _, _, [], [] => 1
  | preA, preE, a :: as, e :: es =>
    ENNReal.ofReal
      (stickBreak
        (fun k => completedProb M
          (encode (preA, preE.map (fun y => (Fintype.equivFin E y).val), a, k)) O)
        (Fintype.equivFin E e)) *
      completedChronEnvFrom M O (preA ++ [a]) (preE ++ [e]) as es
  | _, _, _, _ => 0

noncomputable def completedChronEnv {A E : Type} [Primcodable A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  completedChronEnvFrom M O [] [] as es

private theorem completedChronEnvFrom_length_ne {A E : Type} [Primcodable A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length ≠ es.length → completedChronEnvFrom M O preA preE as es = 0
  | _, _, [], [] => fun h => absurd rfl h
  | _, _, [], _ :: _ => fun _ => rfl
  | _, _, _ :: _, [] => fun _ => rfl
  | preA, preE, a :: as, e :: es => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [completedChronEnvFrom,
      completedChronEnvFrom_length_ne M O (preA ++ [a]) (preE ++ [e]) as es (by omega)]

private theorem completedChronEnvFrom_append_singleton {A E : Type} [Primcodable A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length = es.length → ∀ (a : A) (e : E),
      completedChronEnvFrom M O preA preE (as ++ [a]) (es ++ [e]) =
        completedChronEnvFrom M O preA preE as es *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (preA ++ as,
                  (preE ++ es).map (fun y => (Fintype.equivFin E y).val), a, k)) O)
              (Fintype.equivFin E e))
  | preA, preE, [], [], _, a, e => by simp [completedChronEnvFrom]
  | preA, preE, a₀ :: as, e₀ :: es, hlen, a, e => by
    simp only [List.length_cons] at hlen
    have ih := completedChronEnvFrom_append_singleton M O (preA ++ [a₀]) (preE ++ [e₀])
      as es (by omega) a e
    simp only [List.cons_append, completedChronEnvFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isChronMeasure_completedChronEnv {A E : Type} [Primcodable A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    IsChronMeasure (completedChronEnv (A := A) (E := E) M O) where
  nil := rfl
  length_ne hlen := completedChronEnvFrom_length_ne M O [] [] _ _ hlen
  chron_additive as es hlen a := by
    have happ : ∀ e : E, completedChronEnv M O (as ++ [a]) (es ++ [e]) =
        completedChronEnv M O as es *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (as, es.map (fun y => (Fintype.equivFin E y).val), a, k)) O)
              (Fintype.equivFin E e)) := by
      intro e
      simpa [completedChronEnv] using completedChronEnvFrom_append_singleton M O [] [] as es hlen a e
    simp only [happ, ← Finset.mul_sum]
    set f : ℕ → ℝ := fun k =>
      completedProb M (encode (as, es.map (fun y => (Fintype.equivFin E y).val), a, k)) O
    have hsum_real : ∑ e : E, ENNReal.ofReal (stickBreak f (Fintype.equivFin E e)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => stickBreak_nonneg f _)]
      have hbij : ∑ e : E, stickBreak f (Fintype.equivFin E e) =
          ∑ i : Fin (Fintype.card E), stickBreak f i :=
        Fintype.sum_equiv (Fintype.equivFin E) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum_real, mul_one]

/-- **Universal `O`-Reflective Chronological Prior `reflectiveChronM O`** (`1609.05058` §3.2, `ξ`):
mixture over all `O`-completed chronological environments `completedChronEnv (ofNat Code i) O`. -/
noncomputable def reflectiveChronM (A E : Type) [Primcodable A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  ∑' i : ℕ, reflectiveWeight i * completedChronEnv (ofNat Code i) O as es

theorem isChronMeasure_reflectiveChronM (A E : Type) [Primcodable A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronMeasure (reflectiveChronM A E O) where
  nil := by
    simp only [reflectiveChronM, (isChronMeasure_completedChronEnv _ O).nil, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    simp only [reflectiveChronM, (isChronMeasure_completedChronEnv _ O).length_ne hlen,
      mul_zero, tsum_zero]
  chron_additive as es hlen a := by
    simp only [reflectiveChronM]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun i => ?_
    rw [← Finset.mul_sum, (isChronMeasure_completedChronEnv (ofNat Code i) O).chron_additive
      as es hlen a]

theorem isChronSemimeasure_reflectiveChronM (A E : Type) [Primcodable A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronSemimeasure (reflectiveChronM A E O) :=
  (isChronMeasure_reflectiveChronM A E O).isChronSemimeasure

/-- **Chronological Dominance of `reflectiveChronM O` (`1609.05058` Proposition 20)**:
`reflectiveChronM A E O` multiplicatively dominates every `completedChronEnv M O`. -/
theorem reflectiveChronM_dominates {A E : Type} [Primcodable A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (M : Code) :
    ChronDominates (reflectiveChronM A E O) (completedChronEnv M O) := by
  refine ⟨(2⁻¹ : ℝ≥0∞) ^ (encode M + 1), pow_ne_zero _ (by simp), by simp, fun as es => ?_⟩
  have h := le_tsum (fun i : ℕ => reflectiveWeight i * completedChronEnv (ofNat Code i) O as es)
    (encode M)
  simpa [reflectiveChronM, reflectiveWeight, ofNat_encode] using h

/-! ### Merging, `k`-Step Pinsker Regret, and Kusum's Incomplete-Model Bound (`2611.14454`) -/

theorem isBitMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsBitMeasure (fun x => (completedMeasure M O x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp [(isMeasure_completedMeasure M O).nil]
  additive x := by
    have h := (isMeasure_completedMeasure M O).additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, completedMeasure M O y ≠ ⊤ :=
      (isSemimeasure_completedMeasure M O).ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]

theorem isBitMeasure_reflectiveM (O : Query → ℝ) :
    IsBitMeasure (fun x => (reflectiveM O x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp [(isMeasure_reflectiveM O).nil]
  additive x := by
    have h := (isMeasure_reflectiveM O).additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, reflectiveM O y ≠ ⊤ := (isSemimeasure_reflectiveM O).ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]

/-- **One-Step Solomonoff–Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared prediction error over any horizon
`N` is at most `((encode M + 1) * log 2) / 2`. -/
theorem sum_expectedSqError_reflectiveM_le (O : Query → ℝ) (M : Code) (N : ℕ) :
    ∑ t ∈ Finset.range N,
      expectedSqError (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) t ≤
      ((encode M + 1 : ℝ) * Real.log 2) / 2 := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h' := sum_expectedSqError_le (isBitMeasure_completedMeasure M O) hν hc hdom N
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h'

/-- **`k`-Step Block Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared `k`-step `ℓ¹` distance is bounded by
`2 * k * ((encode M + 1) * log 2)`. -/
theorem sum_expectedSqBlockDist_reflectiveM_le (O : Query → ℝ) (M : Code) (N k : ℕ) :
    ∑ n ∈ Finset.range N,
      expectedSqBlockDist (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) n k ≤
      2 * k * ((encode M + 1 : ℝ) * Real.log 2) := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hμ := isSeqMeasure_iff_isBitMeasure.2 (isBitMeasure_completedMeasure M O)
  have hν : IsSeqSemimeasure (fun x => (reflectiveM O x).toReal) :=
    isSeqSemimeasure_iff_isBitSemimeasure.2
      ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
        fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h := sum_expectedSqBlockDist_le hμ hν hc hdom N k
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h

/-- **Blackwell–Dubins Uniform Multi-Step Merging for `reflectiveM O`**:
along `seqMeasure (completedMeasure M O)`-almost every infinite bit sequence `z`, the `k`-step
predictions of `reflectiveM O` merge with `completedMeasure M O` uniformly in `k`. -/
theorem ae_mergesAlong_reflectiveM (O : Query → ℝ) (M : Code) :
    ∀ᵐ z ∂seqMeasure (completedMeasure M O),
      MergesAlong (fun x => (reflectiveM O x).toReal)
        (prefixMass (seqMeasure (completedMeasure M O))) z := by
  set P := seqMeasure (completedMeasure M O)
  have hadd : ∀ x, completedMeasure M O (x ++ [false]) + completedMeasure M O (x ++ [true]) =
      completedMeasure M O x := fun x => by
    have h := (isMeasure_completedMeasure M O).additive x
    rwa [Fintype.sum_bool, add_comm] at h
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_seqMeasure (isMeasure_completedMeasure M O).nil
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * prefixMass P x ≤ (reflectiveM O x).toReal := by
    intro x
    have hP : prefixMass P x = (completedMeasure M O x).toReal := by
      rw [prefixMass_eq, measureReal_def,
        seqMeasure_cyl ((isSemimeasure_completedMeasure M O).ne_top []) hadd x]
    rw [hP]
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  exact ae_mergesAlong hν hc hdom

/-- Distance from a forecast `p ∈ [0, 1]` to a constraint interval `[a, b]` (`2611.14454` Thm. 2.6):
`max (max (a - p) (p - b)) 0`. -/
noncomputable def intervalDist (p a b : ℝ) : ℝ :=
  max (max (a - p) (p - b)) 0

/-- Clamping `p` onto `[a, b]` (`a ≤ b`) changes `p` by exactly `|clamp - p| = intervalDist p a b`. -/
theorem abs_clamp_sub_eq_intervalDist {p a b : ℝ} (hab : a ≤ b) :
    |max a (min p b) - p| = intervalDist p a b := by
  unfold intervalDist
  rcases lt_or_ge p a with hpa | hap
  · have hmin : min p b = p := min_eq_left (hpa.le.trans hab)
    have hmax : max a p = a := max_eq_left hpa.le
    rw [hmin, hmax, abs_of_pos (sub_pos.2 hpa)]
    have h1 : max (a - p) (p - b) = a - p := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith)]
  · rcases le_or_gt p b with hpb | hbp
    · rw [min_eq_left hpb, max_eq_right hap, sub_self, abs_zero]
      have h1 : max (a - p) (p - b) ≤ 0 := max_le (by linarith) (by linarith)
      rw [max_eq_right h1]
    · rw [min_eq_right hbp.le, max_eq_right hab, abs_of_neg (by linarith)]
      have h1 : max (a - p) (p - b) = p - b := max_eq_right (by linarith)
      rw [h1, max_eq_left (by linarith)]
      ring

/-- One-step Bernoulli Bregman/KL projection inequality (`2611.14454` eq. (4)):
when `m ∈ [a, b] ⊆ [0, 1]` and `q = max a (min p b)` with `p ∈ (0, 1)`,
`2 * intervalDist p a b ^ 2 ≤ m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p))`. -/
theorem two_mul_sq_intervalDist_le_kl_diff {m p a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hma : a ≤ m) (hmb : m ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    let q := max a (min p b)
    2 * intervalDist p a b ^ 2 ≤
      m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p)) := by
  intro q
  have hq0 : 0 ≤ q := le_max_of_le_left ha0
  have hq1 : q ≤ 1 := max_le (hab.trans hb1) ((min_le_right p b).trans hb1)
  have hpinsker := two_mul_sq_le_binaryKL hq0 hq1 hp0 hp1
  have hdist_sq : (q - p) ^ 2 = intervalDist p a b ^ 2 := by
    rw [← sq_abs, abs_clamp_sub_eq_intervalDist hab]
  rw [← hdist_sq]
  -- Show `(m - q)` and `log (q / p)` + `log ((1 - p) / (1 - q))` have the same sign:
  rcases hq0.eq_or_lt with hq_zero | hq_pos
  · -- `q = 0` forces `a = 0` and `min p b = 0`; since `p > 0`, `b = 0`, hence `m = 0 = q`:
    have ha_zero : a = 0 := le_antisymm (hq_zero ▸ le_max_left a (min p b)) ha0
    have hmin_zero : min p b ≤ 0 := hq_zero ▸ le_max_right a (min p b)
    have hb_zero : b = 0 := le_antisymm (by
      rcases min_cases p b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith) (ha_zero ▸ hab)
    have hm_zero : m = 0 := le_antisymm (hb_zero ▸ hmb) (ha_zero ▸ hma)
    change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
    rw [hm_zero, ← hq_zero]
    simpa [← hq_zero] using hpinsker
  · rcases hq1.eq_or_lt with hq_one | hq_lt1
    · -- `q = 1`: since `p < 1`, `min p b < 1`, so `a = 1`, hence `b = 1` and `m = 1 = q`:
      have hmin_lt : min p b < 1 := lt_of_le_of_lt (min_le_left p b) hp1
      have ha_one : a = 1 := by
        rcases max_cases a (min p b) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm.trans hq_one
        · linarith
      have hm_one : m = 1 := le_antisymm ( hmb.trans hb1 ) (ha_one ▸ hma)
      change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
      rw [hm_one]
      simpa [hq_one] using hpinsker
    · -- Interior `0 < q < 1`: use exact identity `(m - q) * log ((q * (1 - p)) / (p * (1 - q))) ≥ 0`:
      have hgap : (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) -
          (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) =
          (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) := by ring
      suffices hnonneg : 0 ≤ (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) by
        linarith
      rcases lt_or_ge p a with hpa | hap
      · -- `p < a`: `q = a`, so `m ≥ q > p` and `1 - q < 1 - p`:
        have hqa : q = a := by
          dsimp [q]
          rw [min_eq_left (hpa.le.trans hab), max_eq_left hpa.le]
        have hmq : 0 ≤ m - q := by linarith
        have hl1 : 0 ≤ Real.log (q / p) :=
          Real.log_nonneg ((one_le_div hp0).2 (by linarith))
        have hl2 : Real.log ((1 - q) / (1 - p)) ≤ 0 :=
          Real.log_nonpos (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).2 (by linarith))
        exact mul_nonneg hmq (by linarith)
      · rcases le_or_gt p b with hpb | hbp
        · -- `a ≤ p ≤ b`: `q = p`, log terms vanish:
          have hqp : q = p := by
            dsimp [q]
            rw [min_eq_left hpb, max_eq_right hap]
          simp [hqp]
        · -- `b < p`: `q = b`, so `m ≤ q < p` and `1 - q > 1 - p`:
          have hqb : q = b := by
            dsimp [q]
            rw [min_eq_right hbp.le, max_eq_right hab]
          have hmq : m - q ≤ 0 := by linarith
          have hl1 : Real.log (q / p) ≤ 0 :=
            Real.log_nonpos (div_nonneg hq0 hp0.le) ((div_le_one hp0).2 (by linarith))
          have hl2 : 0 ≤ Real.log ((1 - q) / (1 - p)) :=
            Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
          exact mul_nonneg_of_nonpos_of_nonpos hmq (by linarith)

/-- Projected comparison measure `ν_I` (`2611.14454` Proof of Theorem 2.6) clamping `ξ`'s next-bit
forecast `ξ(x ++ [true]) / ξ x` onto `[l x, u x]` at every history `x`. -/
noncomputable def intervalProjKernel (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) : Kernel Bool where
  toFun x b :=
    let q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)
  sum_le_one x := by
    set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
    have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

noncomputable def intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : List Bool) : ℝ :=
  ((intervalProjKernel ξ l u hl0 hlu hu1).pathProb x).toReal

theorem isBitMeasure_intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    IsBitMeasure (intervalProjMeasure ξ l u hl0 hlu hu1) := by
  have hstoch : (intervalProjKernel ξ l u hl0 hlu hu1).IsStochastic := by
    intro x
    set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
    have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
    rw [Fintype.sum_bool]
    simp only [intervalProjKernel, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hm := Kernel.isMeasure_pathProb hstoch
  refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [intervalProjMeasure, hm.nil], fun x => ?_⟩
  have h := hm.additive x
  rw [Fintype.sum_bool, add_comm] at h
  have hf : ∀ y, (intervalProjKernel ξ l u hl0 hlu hu1).pathProb y ≠ ⊤ :=
    (intervalProjKernel ξ l u hl0 hlu hu1).pathProb_ne_top
  simp only [intervalProjMeasure]
  rw [← ENNReal.toReal_add (hf _) (hf _), h]

/-- **Kusum's Incomplete-Model Projection Theorem (`2611.14454` Theorem 2.6)**:
let `[l x, u x] ⊆ [0, 1]` specify conditional interval constraints at each history `x`, let `ξ` be
a full-support probability measure dominating its `[l, u]`-projection `ν_I` with constant `c > 0`,
and let `μ` be *any* probability measure compatible with `[l, u]` (`l x * μ x ≤ μ (x ++ [true]) ≤ u x * μ x`,
even if `μ` is uncomputable!). Then over every horizon `N`,
`2 * ∑_{t < N} E_μ[dist(ξ(1 | x_{<t}), [l(x_{<t}), u(x_{<t})])^2] ≤ log (1 / c)`. -/
theorem sum_expectedSqIntervalDist_le {ξ μ l u : List Bool → ℝ}
    (hξ : IsBitMeasure ξ) (hξ_pos : ∀ x, 0 < ξ x)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ x, c * intervalProjMeasure ξ l u hl0 hlu hu1 x ≤ ξ x)
    (hμ : IsBitMeasure μ)
    (hcompat : ∀ x, l x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ u x * μ x)
    (N : ℕ) :
    2 * ∑ t ∈ Finset.range N,
      ∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2 ≤
      Real.log (1 / c) := by
  set ν := intervalProjMeasure ξ l u hl0 hlu hu1
  have hν : IsBitMeasure ν := isBitMeasure_intervalProjMeasure ξ l u hl0 hlu hu1
  have hν_step : ∀ x, ν (x ++ [true]) = ν x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
      ν (x ++ [false]) = ν x * (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) := by
    intro x
    set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
    have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
    have hf := (intervalProjKernel ξ l u hl0 hlu hu1).pathProb_ne_top x
    constructor
    · simp only [ν, intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
        ↓reduceIte]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0]
    · simp only [ν, intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
        Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  -- Whenever `μ x > 0`, compatibility ensures `ν x > 0` as well:
  have hac_ν : ∀ x, 0 < μ x → 0 < ν x := by
    intro x
    induction x using List.reverseRecOn with
    | nil => intro _; rw [hν.nil]; exact zero_lt_one
    | append_singleton y b ih =>
      intro hμ_yb
      have hμ_y : 0 < μ y := by
        have hadd := hμ.additive y
        have h0f := hμ.nonneg (y ++ [false])
        have h0t := hμ.nonneg (y ++ [true])
        cases b <;> linarith
      have hν_y : 0 < ν y := ih hμ_y
      set p := ξ (y ++ [true]) / ξ y
      have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
      have hp1 : p < 1 := by
        have hadd := hξ.additive y
        have hposf := hξ_pos (y ++ [false])
        exact (div_lt_one (hξ_pos y)).2 (by linarith)
      set q := max (l y) (min p (u y))
      cases b
      · rw [(hν_step y).2]
        have hq_lt1 : q < 1 := by
          by_contra hge1
          have hq1 : q = 1 := le_antisymm
            (max_le ((hlu y).trans (hu1 y)) ((min_le_right _ _).trans (hu1 y))) (not_lt.1 hge1)
          have hl1 : l y = 1 := by
            rcases max_cases (l y) (min p (u y)) with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact hm.symm.trans hq1
            · linarith [min_le_left p (u y)]
          have hmt : μ y ≤ μ (y ++ [true]) := by
            have := (hcompat y).1; rw [hl1, one_mul] at this; exact this
          linarith [hμ.additive y]
        exact mul_pos hν_y (by linarith)
      · rw [(hν_step y).1]
        have hq_pos : 0 < q := by
          by_contra hle0
          have hq0 : q = 0 := le_antisymm (not_lt.1 hle0) (le_max_of_le_left (hl0 y))
          have hmin0 : min p (u y) ≤ 0 := hq0 ▸ le_max_right (l y) (min p (u y))
          have hu0 : u y = 0 := le_antisymm
            (by rcases min_cases p (u y) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith) (hl0 y |>.trans (hlu y))
          have hmt : μ (y ++ [true]) ≤ 0 := by
            have := (hcompat y).2; rw [hu0, zero_mul] at this; exact this
          linarith
        exact mul_pos hν_y hq_pos
  -- Stepwise KL telescoping: `2 * E_μ[d_t^2] ≤ L (t + 1) - L t` where `L t = ∑_{|x|=t} μ x * log (ν x / ξ x)`:
  let L : ℕ → ℝ := fun t => ∑ x ∈ words Bool t, μ x * Real.log (ν x / ξ x)
  have hstep_le : ∀ t,
      2 * (∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2) ≤
        L (t + 1) - L t := by
    intro t
    dsimp only [L]
    rw [sum_words_bool_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hμ.nonneg x).eq_or_lt with hμ0 | hμx
    · have hμf : μ (x ++ [false]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [true])]) (hμ.nonneg _)
      have hμt : μ (x ++ [true]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [false])]) (hμ.nonneg _)
      rw [← hμ0, hμf, hμt]
      simp
    · have hνx : 0 < ν x := hac_ν x hμx
      set p := ξ (x ++ [true]) / ξ x
      have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
      have hp1 : p < 1 := (div_lt_one (hξ_pos x)).2 (by linarith [hξ.additive x, hξ_pos (x ++ [false])])
      have h1p : 1 - p = ξ (x ++ [false]) / ξ x := by
        have hadd := hξ.additive x
        have hne := (hξ_pos x).ne'
        dsimp [p]; field_simp; linarith
      set m := μ (x ++ [true]) / μ x
      have hma : l x ≤ m := (le_div_iff₀ hμx).2 (hcompat x).1
      have hmb : m ≤ u x := (div_le_iff₀ hμx).2 (hcompat x).2
      have h1m : 1 - m = μ (x ++ [false]) / μ x := by
        have hadd := hμ.additive x
        have hne := hμx.ne'
        dsimp [m]; field_simp; linarith
      set q := max (l x) (min p (u x))
      have hbreg := mul_le_mul_of_nonneg_left
        (two_mul_sq_intervalDist_le_kl_diff (hl0 x) (hlu x) (hu1 x) hma hmb hp0 hp1) hμx.le
      -- Relate `μ x * (m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p)))` to the log increment:
      have hterm_t : μ x * (m * Real.log (q / p)) =
          μ (x ++ [true]) * (Real.log (ν (x ++ [true]) / ξ (x ++ [true])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [true])).eq_or_lt with hmt0 | hmt_pos
        · simp [m, ← hmt0]
        · have hνt : 0 < ν (x ++ [true]) := hac_ν _ hmt_pos
          have hqp : q / p = (ν (x ++ [true]) / ξ (x ++ [true])) / (ν x / ξ x) := by
            rw [(hν_step x).1]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [true])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * m = μ (x ++ [true]) := mul_div_cancel₀ _ hμx.ne'
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνt (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hterm_f : μ x * ((1 - m) * Real.log ((1 - q) / (1 - p))) =
          μ (x ++ [false]) * (Real.log (ν (x ++ [false]) / ξ (x ++ [false])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [false])).eq_or_lt with hmf0 | hmf_pos
        · simp [h1m, ← hmf0]
        · have hνf : 0 < ν (x ++ [false]) := hac_ν _ hmf_pos
          have hqp : (1 - q) / (1 - p) = (ν (x ++ [false]) / ξ (x ++ [false])) / (ν x / ξ x) := by
            rw [(hν_step x).2, h1p]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [false])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * (1 - m) = μ (x ++ [false]) := by
            rw [h1m, mul_div_cancel₀ _ hμx.ne']
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνf (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hrhs : μ x * (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) =
          (μ (x ++ [false]) * Real.log (ν (x ++ [false]) / ξ (x ++ [false])) +
            μ (x ++ [true]) * Real.log (ν (x ++ [true]) / ξ (x ++ [true]))) -
          μ x * Real.log (ν x / ξ x) := by
        rw [mul_add, hterm_t, hterm_f, ← hμ.additive x]
        ring
      change 2 * (μ x * intervalDist p (l x) (u x) ^ 2) ≤ _
      linarith
  -- Sum `t = 0 .. N - 1`, telescope `L N - L 0`, and bound `L 0 = 0`, `L N ≤ log (1 / c)`:
  have htele : ∑ t ∈ Finset.range N, (L (t + 1) - L t) = L N - L 0 :=
    Finset.sum_range_sub L N
  have hL0 : L 0 = 0 := by
    simp [L, words_zero, hμ.nil, hν.nil, hξ.nil]
  have hLN : L N ≤ Real.log (1 / c) := by
    have hterm : ∀ x ∈ words Bool N, μ x * Real.log (ν x / ξ x) ≤ μ x * Real.log (1 / c) := by
      intro x _
      rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hνx := hac_ν x hpos
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hνx (hξ_pos x)) ?_) hpos.le
        rw [div_le_div_iff₀ (hξ_pos x) hc, one_mul, mul_comm]
        exact hdom x
    calc L N ≤ ∑ x ∈ words Bool N, μ x * Real.log (1 / c) := Finset.sum_le_sum hterm
      _ = Real.log (1 / c) := by
        rw [← Finset.sum_mul, (isSeqMeasure_iff_isBitMeasure.2 hμ).sum_words N, one_mul]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) => hstep_le t
  rw [← Finset.mul_sum, htele, hL0, sub_zero] at hsum
  exact hsum.trans hLN

end ReflectiveSolomonoff

/-! ## 4. Reflective Causal Decision Theory, Nash Equilibria, and Grain of Truth -/

section ReflectiveGamesAndGrainOfTruth

/-! ### 4.1 Classical Matching Pennies & Computable Grain-of-Truth Obstructions -/

/-- Viewing an opponent's causal policy `π₂ : List A₂ → List A₁ → ℝ≥0∞` in a simultaneous-move
repeated game as a chronological environment for Player 1 (`List A₁ → List A₂ → ℝ≥0∞`). -/
def opponentAsEnv {A₁ A₂ : Type*} (π₂ : List A₂ → List A₁ → ℝ≥0∞)
    (as : List A₁) (es : List A₂) : ℝ≥0∞ :=
  if as.length = es.length then π₂ es as else 0

theorem isChronMeasure_opponentAsEnv {A₁ A₂ : Type*} [Fintype A₂]
    {π₂ : List A₂ → List A₁ → ℝ≥0∞} (hπ₂ : IsPolicyMeasure π₂) :
    IsChronMeasure (opponentAsEnv π₂) where
  nil := by simp [opponentAsEnv, hπ₂.nil]
  length_ne hlen := by simp [opponentAsEnv, hlen]
  chron_additive as es hlen a₁ := by
    have hstep : ∀ a₂ : A₂,
        opponentAsEnv π₂ (as ++ [a₁]) (es ++ [a₂]) = π₂ (es ++ [a₂]) as := by
      intro a₂
      have hlen' : (as ++ [a₁]).length = (es ++ [a₂]).length := by simp [hlen]
      simp only [opponentAsEnv, hlen', ↓reduceIte]
      exact hπ₂.percept_invariant es as hlen.symm a₂ a₁
    rw [Finset.sum_congr rfl fun e _ => hstep e, hπ₂.action_additive es as hlen.symm,
      opponentAsEnv, ite_eq_left hlen]

/-- Player 1's `[0, 1]`-normalized Matching Pennies payoff (`1` when matching, `0` when mismatching). -/
def mpPayoff₁ (a₁ a₂ : Bool) : ℝ :=
  if a₁ = a₂ then 1 else 0

/-- Player 2's `[0, 1]`-normalized Matching Pennies payoff (`1` when mismatching, `0` when matching). -/
def mpPayoff₂ (a₁ a₂ : Bool) : ℝ :=
  if a₁ = a₂ then 0 else 1

theorem mpPayoff_add_eq_one (a₁ a₂ : Bool) : mpPayoff₁ a₁ a₂ + mpPayoff₂ a₁ a₂ = 1 := by
  cases a₁ <;> cases a₂ <;> simp [mpPayoff₁, mpPayoff₂]

/-- **Pure-Strategy Matching Pennies Obstruction**: no deterministic pure action profile `(a₁, a₂)`
is a mutual best response in Matching Pennies. -/
theorem no_pure_matching_pennies_nash :
    ¬ ∃ a₁ a₂ : Bool,
      (∀ a₁' : Bool, mpPayoff₁ a₁' a₂ ≤ mpPayoff₁ a₁ a₂) ∧
      (∀ a₂' : Bool, mpPayoff₂ a₁ a₂' ≤ mpPayoff₂ a₁ a₂) := by
  rintro ⟨a₁, a₂, h₁, h₂⟩
  cases a₁ <;> cases a₂
  · have := h₂ true; simp [mpPayoff₂] at this; linarith
  · have := h₁ true; simp [mpPayoff₁] at this; linarith
  · have := h₁ false; simp [mpPayoff₁] at this; linarith
  · have := h₂ false; simp [mpPayoff₂] at this; linarith

/-- **Unique Mixed Nash Equilibrium of Matching Pennies**: for `(p, q) ∈ [0, 1]^2` (probabilities
of playing `true`), `(p, q)` is a mixed Nash equilibrium if and only if `p = 1 / 2 ∧ q = 1 / 2`. -/
theorem matching_pennies_mixed_nash_iff {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ p' ∈ Set.Icc (0 : ℝ) 1,
        p' * q + (1 - p') * (1 - q) ≤ p * q + (1 - p) * (1 - q)) ∧
      (∀ q' ∈ Set.Icc (0 : ℝ) 1,
        p * (1 - q') + (1 - p) * q' ≤ p * (1 - q) + (1 - p) * q)) ↔
      p = 1 / 2 ∧ q = 1 / 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h1_one := h₁ 1 ⟨zero_le_one, le_rfl⟩
    have h1_zero := h₁ 0 ⟨le_rfl, zero_le_one⟩
    have h2_one := h₂ 1 ⟨zero_le_one, le_rfl⟩
    have h2_zero := h₂ 0 ⟨le_rfl, zero_le_one⟩
    -- If `q > 1/2`, `p = 1` uniquely maximizes Player 1's payoff, which contradicts Player 2's
    -- optimality; symmetrically for `q < 1/2`:
    have hq_half : q = 1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp0 : p = 0 := by nlinarith [hp.1]
        nlinarith [hq.2]
      · have hp1 : p = 1 := by nlinarith [hp.2]
        nlinarith [hq.1]
    have hp_half : p = 1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hq1 : q = 1 := by nlinarith [hq.2]
        linarith
      · have hq0 : q = 0 := by nlinarith [hq.1]
        linarith
    exact ⟨hp_half, hq_half⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun p' _ => by ring_nf; linarith, fun q' _ => by ring_nf; linarith⟩

/-- **Computable Best-Response Diagonalization (`1508.04145` §1)**: for any total computable
Player-2 responder `br₂ : Code → Bool` that inspects Player 1's source code `c₁ : Code`, Kleene's
Second Recursion Theorem produces a halting deterministic Player-1 machine `c₁` that simulates
`br₂ c₁` and plays the matching action, forcing `br₂ c₁` to suffer strict regret (`0 < 1`). -/
theorem no_computable_matching_pennies_best_responder {br₂ : Code → Bool}
    (hbr₂ : Computable br₂) :
    ∃ (c₁ : Code) (a₁ : Bool),
      Code.eval c₁ 0 = Part.some (encode a₁) ∧
      mpPayoff₂ a₁ (br₂ c₁) < mpPayoff₂ a₁ (!(br₂ c₁)) := by
  have hstep : Computable₂ fun (c₁ : Code) (_ : ℕ) => encode (br₂ c₁) :=
    (Computable.encode.comp (hbr₂.comp Computable.fst)).to₂
  obtain ⟨c₁, hc₁⟩ := Code.fixed_point₂ hstep.partrec₂
  refine ⟨c₁, br₂ c₁, by simpa using congrFun hc₁ 0, ?_⟩
  cases br₂ c₁ <;> simp [mpPayoff₂]

/-- **Symmetric Computable Grain-of-Truth Impossibility (`1609.05058` §1)**: there is no pair of
computable predictors `(pred₁, pred₂ : Code → Bool)` and halting deterministic machines `(c₁, c₂)`
that accurately predict each other and play best responses in Matching Pennies. -/
theorem no_computable_symmetric_grain_of_truth :
    ¬ ∃ (pred₁ pred₂ : Code → Bool) (c₁ c₂ : Code) (a₁ a₂ : Bool),
      Code.eval c₁ 0 = Part.some (encode a₁) ∧
      Code.eval c₂ 0 = Part.some (encode a₂) ∧
      pred₁ c₁ = a₁ ∧ pred₂ c₂ = a₂ ∧
      (∀ a₁' : Bool, mpPayoff₁ a₁' (pred₂ c₂) ≤ mpPayoff₁ a₁ (pred₂ c₂)) ∧
      (∀ a₂' : Bool, mpPayoff₂ (pred₁ c₁) a₂' ≤ mpPayoff₂ (pred₁ c₁) a₂) := by
  rintro ⟨_, _, _, _, _, _, _, _, rfl, rfl, h₁, h₂⟩
  exact no_pure_matching_pennies_nash ⟨_, _, h₁, h₂⟩

private theorem policyValueFrom_eq_zero_of_env_eq_zero {A E : Type} [Fintype A] [Fintype E]
    {ν : List A → List E → ℝ≥0∞} (hν : IsChronSemimeasure ν)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (π : List A → List E → ℝ≥0∞) :
    ∀ (k : ℕ) {as : List A} {es : List E}, ν as es = 0 →
      policyValueFrom ν γ r π as es k = 0
  | 0, _, _, _ => rfl
  | k + 1, as, es, h0 => by
    rw [policyValueFrom]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
    have hae0 : ν (as ++ [a]) (es ++ [e]) = 0 :=
      le_antisymm ((hν.append_singleton_le as es a e).trans h0.le) zero_le
    rw [hae0, ENNReal.toReal_zero, mul_zero, zero_add]
    exact policyValueFrom_eq_zero_of_env_eq_zero hν γ r π k hae0

/-- Deterministic trajectory cumulative return from `(as₁, as₂)` over `k` rounds when Player 1 uses
`act₁` and Player 2 uses `act₂`. -/
def detGameReturn {A₁ A₂ : Type} (γ : ℕ → ℝ) (r : List A₁ → List A₂ → ℝ)
    (act₁ : List A₁ → List A₂ → A₁) (act₂ : List A₂ → List A₁ → A₂) :
    List A₁ → List A₂ → ℕ → ℝ
  | _, _, 0 => 0
  | as₁, as₂, k + 1 =>
    let a₁ := act₁ as₁ as₂
    let a₂ := act₂ as₂ as₁
    γ (as₁.length + 1) * r (as₁ ++ [a₁]) (as₂ ++ [a₂]) +
      detGameReturn γ r act₁ act₂ (as₁ ++ [a₁]) (as₂ ++ [a₂]) k

private theorem policyValueFrom_detPolicy_opponentAsEnv {A₁ A₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Inhabited A₁]
    [Fintype A₂] [DecidableEq A₂] [Inhabited A₂]
    (γ : ℕ → ℝ) (r : List A₁ → List A₂ → ℝ)
    (act₁ : List A₁ → List A₂ → A₁) (act₂ : List A₂ → List A₁ → A₂) :
    ∀ (k : ℕ) (as₁ : List A₁) (as₂ : List A₂),
      as₁.length = as₂.length →
      detPolicy act₁ as₁ as₂ = 1 →
      detPolicy act₂ as₂ as₁ = 1 →
      policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁) as₁ as₂ k =
        detGameReturn γ r act₁ act₂ as₁ as₂ k
  | 0, _, _, _, _, _ => rfl
  | k + 1, as₁, as₂, hlen, h1, h2 => by
    rw [policyValueFrom]
    set a₁₀ := act₁ as₁ as₂
    set a₂₀ := act₂ as₂ as₁
    have hπ₁ : IsPolicy (detPolicy act₁) := (isPolicyMeasure_detPolicy act₁).isPolicy
    have hν₂ : IsChronSemimeasure (opponentAsEnv (detPolicy act₂)) :=
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_detPolicy act₂)).isChronSemimeasure
    have hother₁ : ∀ a₁ ∈ Finset.univ.erase a₁₀,
        ∑ a₂ : A₂,
          ((detPolicy act₁ (as₁ ++ [a₁]) as₂).toReal * γ (as₁.length + 1) *
              r (as₁ ++ [a₁]) (as₂ ++ [a₂]) *
              (opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁]) (as₂ ++ [a₂])).toReal +
            policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁)
              (as₁ ++ [a₁]) (as₂ ++ [a₂]) k) = 0 := by
      intro a₁ ha₁
      have hne : a₁ ≠ a₁₀ := Finset.ne_of_mem_erase ha₁
      have ha0 : detPolicy act₁ (as₁ ++ [a₁]) as₂ = 0 := by
        rw [detPolicy_append_action _ hlen, ite_eq_right hne]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      have hae0 : detPolicy act₁ (as₁ ++ [a₁]) (as₂ ++ [a₂]) = 0 := by
        rw [detPolicy_percept_invariant _ hlen, ha0]
      rw [ha0, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul, zero_add]
      exact policyValueFrom_eq_zero_of_policy_eq_zero γ r hπ₁ k (by simp [hlen]) hae0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁₀),
      Finset.sum_eq_zero hother₁, add_zero]
    have hother₂ : ∀ a₂ ∈ Finset.univ.erase a₂₀,
        ((detPolicy act₁ (as₁ ++ [a₁₀]) as₂).toReal * γ (as₁.length + 1) *
            r (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) *
            (opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂])).toReal +
          policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁)
            (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) k) = 0 := by
      intro a₂ ha₂
      have hne : a₂ ≠ a₂₀ := Finset.ne_of_mem_erase ha₂
      have he0 : opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) = 0 := by
        have hlen' : (as₁ ++ [a₁₀]).length = (as₂ ++ [a₂]).length := by simp [hlen]
        simp only [opponentAsEnv, hlen', ↓reduceIte]
        rw [detPolicy_percept_invariant act₂ hlen.symm,
          detPolicy_append_action act₂ hlen.symm, ite_eq_right hne]
      rw [he0, ENNReal.toReal_zero, mul_zero, zero_add]
      exact policyValueFrom_eq_zero_of_env_eq_zero hν₂ γ r _ k he0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₂₀),
      Finset.sum_eq_zero hother₂, add_zero]
    have ha1_next : detPolicy act₁ (as₁ ++ [a₁₀]) as₂ = 1 := by
      rw [detPolicy_append_action _ hlen, ite_eq_left rfl, h1]
    have ha1_inv : detPolicy act₁ (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) = 1 := by
      rw [detPolicy_percept_invariant _ hlen, ha1_next]
    have ha2_next : detPolicy act₂ (as₂ ++ [a₂₀]) as₁ = 1 := by
      rw [detPolicy_append_action _ hlen.symm, ite_eq_left rfl, h2]
    have ha2_inv : detPolicy act₂ (as₂ ++ [a₂₀]) (as₁ ++ [a₁₀]) = 1 := by
      rw [detPolicy_percept_invariant _ hlen.symm, ha2_next]
    have henv1 : opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) = 1 := by
      have hlen' : (as₁ ++ [a₁₀]).length = (as₂ ++ [a₂₀]).length := by simp [hlen]
      simp [opponentAsEnv, hlen', ha2_inv]
    rw [ha1_next, henv1, ENNReal.toReal_one, one_mul, mul_one,
      policyValueFrom_detPolicy_opponentAsEnv γ r act₁ act₂ k
        (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) (by simp [hlen]) ha1_inv ha2_inv]
    rfl

/-- Step reward for Player 1 in repeated Matching Pennies. -/
def mpStepReward₁ (as₁ es₁ : List Bool) : ℝ :=
  match as₁.getLast?, es₁.getLast? with
  | some a₁, some a₂ => mpPayoff₁ a₁ a₂
  | _, _ => 0

/-- Step reward for Player 2 in repeated Matching Pennies (where `as₂` are Player 2's actions and
`es₂` are Player 1's observed actions). -/
def mpStepReward₂ (as₂ es₂ : List Bool) : ℝ :=
  match as₂.getLast?, es₂.getLast? with
  | some a₂, some a₁ => mpPayoff₂ a₁ a₂
  | _, _ => 0

/-- **Repeated Deterministic Matching Pennies Impossibility**: for any horizon `T ≥ 1` and discount
`γ` with `0 < γ 1` and `∀ t, 0 ≤ γ t`, no pair `(act₁, act₂)` of deterministic causal policies can
simultaneously achieve Bellman-optimal `policyValue` against each other's induced chronological
environment. -/
theorem no_deterministic_repeated_matching_pennies_equilibrium
    {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ} (hγ1 : 0 < γ 1) (hγ_nn : ∀ t, 0 ≤ γ t)
    (act₁ act₂ : List Bool → List Bool → Bool) :
    ¬ (policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) =
        policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
          (optPolicy (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T) ∧
      policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) =
        policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
          (optPolicy (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T)) := by
  rintro ⟨hopt₁, hopt₂⟩
  have hsum_play : ∀ (k : ℕ) (as₁ as₂ : List Bool), as₁.length = as₂.length →
      detGameReturn γ mpStepReward₁ act₁ act₂ as₁ as₂ k +
        detGameReturn γ mpStepReward₂ act₂ act₁ as₂ as₁ k =
      ∑ d ∈ Finset.range k, γ (as₁.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₁ as₂ hlen
      simp only [detGameReturn, mpStepReward₁, mpStepReward₂, List.getLast?_concat]
      have hih := ih (as₁ ++ [act₁ as₁ as₂]) (as₂ ++ [act₂ as₂ as₁]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₁ ++ [act₁ as₁ as₂]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₁.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hmp := mpPayoff_add_eq_one (act₁ as₁ as₂) (act₂ as₂ as₁)
      have hmul : γ (as₁.length + 1) * mpPayoff₁ (act₁ as₁ as₂) (act₂ as₂ as₁) +
          γ (as₁.length + 1) * mpPayoff₂ (act₁ as₁ as₂) (act₂ as₂ as₁) = γ (as₁.length + 1) := by
        rw [← mul_add, hmp, mul_one]
      have hlen2 : as₂.length = as₁.length := hlen.symm
      rw [hlen2]
      linarith
  have hexploit₁ : ∀ (k : ℕ) (as₁ as₂ : List Bool), as₁.length = as₂.length →
      detGameReturn γ mpStepReward₁ (fun x y => act₂ y x) act₂ as₁ as₂ k =
      ∑ d ∈ Finset.range k, γ (as₁.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₁ as₂ hlen
      simp only [detGameReturn, mpStepReward₁, List.getLast?_concat, mpPayoff₁, ↓reduceIte,
        mul_one]
      have hih := ih (as₁ ++ [act₂ as₂ as₁]) (as₂ ++ [act₂ as₂ as₁]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₁ ++ [act₂ as₂ as₁]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₁.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      linarith
  have hexploit₂ : ∀ (k : ℕ) (as₂ as₁ : List Bool), as₂.length = as₁.length →
      detGameReturn γ mpStepReward₂ (fun x y => !(act₁ y x)) act₁ as₂ as₁ k =
      ∑ d ∈ Finset.range k, γ (as₂.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₂ as₁ hlen
      have hmp : mpPayoff₂ (act₁ as₁ as₂) (!(act₁ as₁ as₂)) = 1 := by
        cases act₁ as₁ as₂ <;> simp [mpPayoff₂]
      simp only [detGameReturn, mpStepReward₂, List.getLast?_concat, hmp, mul_one]
      have hih := ih (as₂ ++ [!(act₁ as₁ as₂)]) (as₁ ++ [act₁ as₁ as₂]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₂ ++ [!(act₁ as₁ as₂)]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₂.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      linarith
  set S := ∑ d ∈ Finset.range T, γ (d + 1)
  have hS_pos : 0 < S := by
    have h0_mem : (0 : ℕ) ∈ Finset.range T := Finset.mem_range.2 hT
    have hle := Finset.single_le_sum (f := fun d => γ (d + 1)) (fun d _ => hγ_nn (d + 1)) h0_mem
    linarith
  have hv₁ : policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) =
      detGameReturn γ mpStepReward₁ act₁ act₂ [] [] T :=
    policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₁ act₁ act₂ T [] [] rfl
      (detPolicy_nil _) (detPolicy_nil _)
  have hv₂ : policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) =
      detGameReturn γ mpStepReward₂ act₂ act₁ [] [] T :=
    policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₂ act₂ act₁ T [] [] rfl
      (detPolicy_nil _) (detPolicy_nil _)
  have hsum_eq : policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) +
      policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) = S := by
    rw [hv₁, hv₂]
    simpa [S] using hsum_play T [] [] rfl
  have hge₁ : S ≤ policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
      (optPolicy (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T) := by
    have hle := policyValue_le_optPolicy_of_measure (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
      (isPolicyMeasure_detPolicy (fun x y => act₂ y x))
    have heq := policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₁
      (fun x y => act₂ y x) act₂ T [] [] rfl (detPolicy_nil _) (detPolicy_nil _)
    change policyValue _ _ _ _ _ = _ at heq
    rw [heq] at hle
    simpa [S] using (hexploit₁ T [] [] rfl).symm.le.trans hle
  have hge₂ : S ≤ policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
      (optPolicy (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T) := by
    have hle := policyValue_le_optPolicy_of_measure (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
      (isPolicyMeasure_detPolicy (fun x y => !(act₁ y x)))
    have heq := policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₂
      (fun x y => !(act₁ y x)) act₁ T [] [] rfl (detPolicy_nil _) (detPolicy_nil _)
    change policyValue _ _ _ _ _ = _ at heq
    rw [heq] at hle
    simpa [S] using (hexploit₂ T [] [] rfl).symm.le.trans hle
  linarith

/-! ### 4.2 Finite Multi-Player Nash Equilibria & Fallenstein–Taylor Reflective Nash (`1508.04145` §§3–4) -/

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
  -- Retract cube points `x : ι → Icc 0 1` to mixed profiles via `cubeToSimplex`:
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
  -- Nash's (1951) continuous self-map on `ι → Icc 0 1`:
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
  -- Since `nashMap x` already sums to `1` on each player `i`, `x` lies on the simplex, so
  -- `profOf x i a = (x ⟨i, a⟩ : ℝ)`:
  have hx_sum : ∀ i : Fin n, ∑ a : Act i, (x ⟨i, a⟩ : ℝ) = 1 := by
    intro i
    have hfix_a : ∀ a : Act i, (x ⟨i, a⟩ : ℝ) =
        (profOf x i a + gain x i a) / (1 + ∑ b : Act i, gain x i b) := by
      intro a
      have h := congrArg (fun z : ι → Set.Icc (0 : ℝ) 1 => (z ⟨i, a⟩ : ℝ)) hx
      exact h.symm
    simp only [hfix_a, ← Finset.sum_div, Finset.sum_add_distrib, hprof_sum x i]
    have hden_ne : (1 : ℝ) + ∑ b : Act i, gain x i b ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun b _ => hgain_nn x i b)).ne'
    exact div_self hden_ne
  have hprof_eq : ∀ (i : Fin n) (a : Act i), profOf x i a = (x ⟨i, a⟩ : ℝ) := by
    intro i a
    have hret := cubeToSimplex_retract (a₀ i) (hx_sum i)
    exact congrArg (fun z : Act i → Set.Icc (0 : ℝ) 1 => (z a : ℝ)) hret
  refine ⟨profOf x, ⟨fun i a => hprof_nn x i a, fun i => hprof_sum x i⟩, fun i a_i => ?_⟩
  -- Show `∑ b, gain x i b = 0`:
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
    -- Weighted sum `∑ a, profOf x i a * (u(a) - u) = 0`:
    have hw_zero : ∑ a : Act i,
        profOf x i a * (unilateralPayoff G (profOf x) i a - expectedPayoff G (profOf x) i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← expectedPayoff_eq_sum_unilateral,
        ← Finset.sum_mul, hprof_sum x i, one_mul, sub_self]
    -- Yet for every `a` with `profOf x i a > 0`, `gain x i a = profOf x i a * S > 0`, forcing
    -- `u(a) - u > 0`, hence every summand is `≥ 0` and at least one is `> 0`:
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

/-- Exact rational coin threshold `(threshVal r₁ - threshVal r₀ + 1) / 2` for `r₁, r₀ : RatThresh`
in `[0, 1]` (`1508.04145` §§3–4). -/
def payoffDiffThresh (r₁ r₀ : RatThresh) : RatThresh :=
  let d₁ := r₁.2 + 1
  let d₀ := r₀.2 + 1
  (r₁.1 * d₀ + d₁ * (d₀ - r₀.1), 2 * d₁ * d₀ - 1)

theorem threshVal_payoffDiffThresh {r₁ r₀ : RatThresh}
    (hr₁ : r₁.1 ≤ r₁.2 + 1) (hr₀ : r₀.1 ≤ r₀.2 + 1) :
    threshVal (payoffDiffThresh r₁ r₀) = (threshVal r₁ - threshVal r₀ + 1) / 2 ∧
    threshVal (payoffDiffThresh r₁ r₀) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd₁ : 0 < r₁.2 + 1 := Nat.succ_pos _
  have hd₀ : 0 < r₀.2 + 1 := Nat.succ_pos _
  have hden_nat : 2 * (r₁.2 + 1) * (r₀.2 + 1) - 1 + 1 = 2 * (r₁.2 + 1) * (r₀.2 + 1) := by
    have : 1 ≤ 2 * (r₁.2 + 1) * (r₀.2 + 1) := by nlinarith
    omega
  have hden_real : ((2 * (r₁.2 + 1) * (r₀.2 + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((r₁.2 : ℝ) + 1) * ((r₀.2 : ℝ) + 1) := by
    exact_mod_cast hden_nat
  have heq : threshVal (payoffDiffThresh r₁ r₀) = (threshVal r₁ - threshVal r₀ + 1) / 2 := by
    unfold payoffDiffThresh threshVal
    dsimp only
    rw [hden_real]
    push_cast [Nat.cast_sub hr₀]
    have h1 : ((r₁.2 : ℝ) + 1) ≠ 0 := by positivity
    have h0 : ((r₀.2 : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have ht₁_nn : 0 ≤ threshVal r₁ := by unfold threshVal; positivity
  have ht₁_le : threshVal r₁ ≤ 1 := by
    unfold threshVal
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hr₁)
  have ht₀_nn : 0 ≤ threshVal r₀ := by unfold threshVal; positivity
  have ht₀_le : threshVal r₀ ≤ 1 := by
    unfold threshVal
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hr₀)
  exact ⟨heq, by rw [heq]; exact ⟨by linarith, by linarith⟩⟩

/-- **Reflective Causal Decision Theory Optimality (`1508.04145` Theorem 3.1)**:
Suppose a binary-action agent evaluates causal outcomes via two halting oracle machines `W₁, W₀`
(representing expected utilities `P(W₁^O(0) = 1), P(W₀^O(0) = 1) ∈ [0, 1]` of actions `true` and
`false`), constructs an evaluator `E` with `acceptProb E 0 O = (P(W₁^O = 1) - P(W₀^O = 1) + 1) / 2`
and `acceptProb E 0 O + rejectProb E 0 O = 1`, and chooses `true` with probability
`p = O (E, 0, halfThresh)`. Under any oracle reflective on `{(E, 0, halfThresh)}`, `p` maximizes
causal expected utility `q * u₁ + (1 - q) * u₀` over all `q ∈ [0, 1]`. -/
theorem reflective_cdt_optimal {E : Code} {O : Query → ℝ} {u₁ u₀ : ℝ}
    (hO : IsReflectiveOracleOn {(E, 0, halfThresh)} O)
    (hacc : acceptProb E 0 O = (u₁ - u₀ + 1) / 2)
    (hhalts : acceptProb E 0 O + rejectProb E 0 O = 1) :
    let p := O (E, 0, halfThresh)
    p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, q * u₁ + (1 - q) * u₀ ≤ p * u₁ + (1 - p) * u₀ := by
  intro p
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc (E, 0, halfThresh)
  refine ⟨hp, fun q hq => ?_⟩
  rcases lt_trichotomy u₁ u₀ with hlt | heq | hgt
  · have hrej : 1 - threshVal halfThresh < rejectProb E 0 O := by
      rw [threshVal_halfThresh]
      linarith
    have hp0 : p = 0 := hO.lt_imp_zero (Set.mem_singleton _) hrej
    rw [hp0]
    nlinarith [hq.1]
  · rw [heq]
    ring_nf
    exact le_rfl
  · have hgt_acc : threshVal halfThresh < acceptProb E 0 O := by
      rw [threshVal_halfThresh, hacc]
      linarith
    have hp1 : p = 1 := hO.gt_imp_one (Set.mem_singleton _) hgt_acc
    rw [hp1]
    nlinarith [hq.2]

/-- Step specification of player `i_val`'s evaluator machine `E_i` in an `n`-player `[0, 1]`
rational normal-form game `u : (Fin n → Bool) → Fin n → RatThresh` (`1508.04145` §4):
* For `trace.length = t < n`: queries `(Code.curry c t, 0, halfThresh)` when `t ≠ i_val` and flips a
  dummy fair coin `halfThresh` when `t = i_val`;
* At `trace.length = n`: flips `payoffDiffThresh (u (update a i true) i) (u (update a i false) i)`;
* At `trace.length > n`: halts and outputs `trace[n]`. -/
def gamePlayerCmd (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh)
    (c : Code) (i_val : ℕ) (trace : List Bool) : OracleCmd :=
  if hi : i_val < n then
    if trace.length < n then
      if trace.length = i_val then
        Sum.inr (Sum.inl halfThresh)
      else
        Sum.inr (Sum.inr (Code.curry c trace.length, 0, halfThresh))
    else if trace.length = n then
      let i : Fin n := ⟨i_val, hi⟩
      let a : Fin n → Bool := fun j => trace.getD j.val false
      Sum.inr (Sum.inl (payoffDiffThresh (u (Function.update a i true) i)
        (u (Function.update a i false) i)))
    else
      Sum.inl (trace.getD n false)
  else
    Sum.inl false

theorem computable_gamePlayerStep (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    Computable₂ fun (c : Code) (m : ℕ) =>
      let iv := m.unpair.1
      let xt := (decode (α := ℕ × List Bool) m.unpair.2).getD (0, [])
      encode (gamePlayerCmd n u c iv xt.2) := by
  -- Precompute the finite lookup table over all `(tr, iv)` with `tr.length = n` and `iv < n`:
  let validInputs : Finset (List Bool × ℕ) := words Bool n ×ˢ Finset.range n
  let K : ℕ := validInputs.sup encode + 1
  let coinAtCode : ℕ → RatThresh := fun k =>
    match decode (α := List Bool × ℕ) k with
    | some (tr, iv) =>
      if hi : iv < n then
        let i : Fin n := ⟨iv, hi⟩
        let a : Fin n → Bool := fun j => tr.getD j.val false
        payoffDiffThresh (u (Function.update a i true) i) (u (Function.update a i false) i)
      else halfThresh
    | none => halfThresh
  let coinTable : List RatThresh := (List.range K).map coinAtCode
  have hcoinTable_eq : ∀ (tr : List Bool) (iv : ℕ), tr.length = n → iv < n →
      ∀ (hi : iv < n),
      (coinTable[encode (tr, iv)]?).getD halfThresh =
        let i : Fin n := ⟨iv, hi⟩
        let a : Fin n → Bool := fun j => tr.getD j.val false
        payoffDiffThresh (u (Function.update a i true) i) (u (Function.update a i false) i) := by
    intro tr iv htr hiv hi
    have hmem : (tr, iv) ∈ validInputs :=
      Finset.mem_product.2 ⟨mem_words.2 htr, Finset.mem_range.2 hiv⟩
    have hlt : encode (tr, iv) < K :=
      Nat.lt_succ_of_le (Finset.le_sup (f := encode) hmem)
    have hlen : coinTable.length = K := by simp [coinTable]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hlt)]
    simp [coinTable, coinAtCode, encodek, hi]
  -- Build computable extractors on `p : Code × ℕ`:
  have hiv : Computable fun p : Code × ℕ => p.2.unpair.1 :=
    (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
  have htr : Computable fun p : Code × ℕ =>
      ((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2 :=
    Computable.snd.comp <|
      Computable.option_getD
        (Computable.decode.comp ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd))
        (Computable.const (0, []))
  have htlen : Computable fun p : Code × ℕ =>
      ((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length :=
    Computable.list_length.comp htr
  let ltTable : List Bool := List.replicate n true
  have hlt_prim : Primrec fun k : ℕ => decide (k < n) := by
    refine (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const ltTable) Primrec.id)
      (Primrec.const false)).of_eq fun k => ?_
    have hlen : ltTable.length = n := by simp [ltTable]
    by_cases hk : k < n
    · rw [List.getElem?_eq_getElem (hlen.symm ▸ hk)]
      simp [ltTable, hk]
    · rw [List.getElem?_eq_none (hlen.symm ▸ not_lt.1 hk)]
      simp [hk]
  have hlt_iv : Computable fun p : Code × ℕ => decide (p.2.unpair.1 < n) :=
    hlt_prim.to_comp.comp hiv
  have hlt_len : Computable fun p : Code × ℕ =>
      decide (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length < n) :=
    hlt_prim.to_comp.comp htlen
  have heq_iv : Computable fun p : Code × ℕ =>
      decide (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length = p.2.unpair.1) :=
    Primrec.eq.decide.to_comp.comp htlen hiv
  have heq_len : Computable fun p : Code × ℕ =>
      decide (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length = n) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const n)).to_comp.comp htlen
  have hdummy : Computable fun _ : Code × ℕ => (Sum.inr (Sum.inl halfThresh) : OracleCmd) :=
    Computable.const _
  have hquery : Computable fun p : Code × ℕ =>
      (Sum.inr (Sum.inr
        (Code.curry p.1 ((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length,
          (0 : ℕ), halfThresh)) : OracleCmd) := by
    have hcur : Computable fun p : Code × ℕ =>
        Code.curry p.1 ((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.length :=
      Code.primrec₂_curry.to_comp.comp Computable.fst htlen
    exact (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.pair Primrec.id (Primrec.const ((0 : ℕ), halfThresh))))).to_comp.comp hcur
  have hpay_coin : Computable fun p : Code × ℕ =>
      (Sum.inr (Sum.inl ((coinTable[encode
        (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2, p.2.unpair.1)]?).getD
        halfThresh)) : OracleCmd) := by
    have hkey : Computable fun p : Code × ℕ =>
        encode (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2, p.2.unpair.1) :=
      Computable.encode.comp (Computable.pair htr hiv)
    have hlookup : Primrec fun k : ℕ => (coinTable[k]?).getD halfThresh :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.const coinTable) Primrec.id)
        (Primrec.const halfThresh)
    exact (Primrec.sumInr.comp (Primrec.sumInl.comp hlookup)).to_comp.comp hkey
  have hhalt_bit : Computable fun p : Code × ℕ =>
      (Sum.inl (((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2.getD n false) :
        OracleCmd) := by
    have hget : Primrec fun l : List Bool => l.getD n false :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const n))
        (Primrec.const false)).of_eq fun l => by simp [List.getD]
    exact (Primrec.sumInl.comp hget).to_comp.comp htr
  have hhalt_false : Computable fun _ : Code × ℕ => (Sum.inl false : OracleCmd) :=
    Computable.const _
  have hcmd : Computable fun p : Code × ℕ =>
      gamePlayerCmd n u p.1 p.2.unpair.1
        ((decode (α := ℕ × List Bool) p.2.unpair.2).getD (0, [])).2 := by
    refine (Computable.cond hlt_iv
      (Computable.cond hlt_len
        (Computable.cond heq_iv hdummy hquery)
        (Computable.cond heq_len hpay_coin hhalt_bit))
      hhalt_false).of_eq fun ⟨c, m⟩ => ?_
    set iv := m.unpair.1
    set tr := ((decode (α := ℕ × List Bool) m.unpair.2).getD (0, [])).2
    by_cases hiv' : iv < n
    · by_cases hlen1 : tr.length < n
      · by_cases heq1 : tr.length = iv
        · simp [gamePlayerCmd, hiv', heq1]
        · simp [gamePlayerCmd, hiv', hlen1, heq1]
      · by_cases hlen2 : tr.length = n
        · change (bif decide (iv < n) then
              bif decide (tr.length < n) then
                bif decide (tr.length = iv) then Sum.inr (Sum.inl halfThresh)
                else Sum.inr (Sum.inr (Code.curry c tr.length, 0, halfThresh))
              else bif decide (tr.length = n) then
                Sum.inr (Sum.inl ((coinTable[encode (tr, iv)]?).getD halfThresh))
              else Sum.inl (tr.getD n false)
            else Sum.inl false) = gamePlayerCmd n u c iv tr
          rw [hcoinTable_eq tr iv hlen2 hiv' hiv']
          simp [gamePlayerCmd, hiv', hlen2]
        · simp [gamePlayerCmd, hiv', hlen1, hlen2]
    · simp [gamePlayerCmd, hiv']
  exact (Computable.encode.comp hcmd).to₂

/-- Mutually Kleene-quined master game code via `Nat.Partrec.Code.fixed_point₂`. -/
theorem exists_reflectiveGameMaster (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    ∃ c : Code, ∀ (i : Fin n) (trace : List Bool),
      Code.eval (Code.curry c i.val) (encode ((0 : ℕ), trace)) =
        Part.some (encode (gamePlayerCmd n u c i.val trace)) := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (computable_gamePlayerStep n u).partrec₂
  refine ⟨c, fun i trace => ?_⟩
  rw [Code.eval_curry, congrFun hc (Nat.pair i.val (encode ((0 : ℕ), trace)))]
  simp [Nat.unpair_pair, encodek]

/-- **Fallenstein–Taylor Reflective Player Programs (`reflectiveGamePlayer n u i : Code`)**:
player `i`'s embedded evaluator program `E_i` in the `n`-player `[0, 1]` rational game `u`. -/
noncomputable def reflectiveGameMaster (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) : Code :=
  Classical.choose (exists_reflectiveGameMaster n u)

noncomputable def reflectiveGamePlayer (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh)
    (i : Fin n) : Code :=
  Code.curry (reflectiveGameMaster n u) i.val

/-- Real-valued `FiniteGame` induced by a rational-threshold payoff table `u`. -/
noncomputable def ratThreshGame (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    FiniteGame n (fun _ => Bool) where
  payoff a i := threshVal (u a i)

private noncomputable def bernTreeExpect (q : ℕ → ℝ) (leaf : List Bool → ℝ) :
    ℕ → List Bool → ℝ
  | 0, tr => leaf tr
  | k + 1, tr =>
    q tr.length * bernTreeExpect q leaf k (tr ++ [true]) +
      (1 - q tr.length) * bernTreeExpect q leaf k (tr ++ [false])

private theorem bernTreeExpect_eq_filter_sum (n : ℕ) (q : ℕ → ℝ)
    (leafProf : (Fin n → Bool) → ℝ) :
    ∀ (k : ℕ) (tr : List Bool), tr.length + k = n →
      bernTreeExpect q (fun l => leafProf (fun j => l.getD j.val false)) k tr =
        ∑ a ∈ (Finset.univ : Finset (Fin n → Bool)).filter
            (fun a => ∀ j : Fin n, j.val < tr.length → a j = tr.getD j.val false),
          (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => tr.length ≤ j.val),
            (if a j then q j.val else 1 - q j.val)) * leafProf a
  | 0, tr, hlen => by
    have htr_len : tr.length = n := by omega
    set a₀ : Fin n → Bool := fun j => tr.getD j.val false
    have hflt : (Finset.univ : Finset (Fin n → Bool)).filter
        (fun a => ∀ j : Fin n, j.val < tr.length → a j = tr.getD j.val false) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha; funext j; exact ha j (htr_len ▸ j.isLt)
      · rintro rfl j _; rfl
    have hpflt : (Finset.univ : Finset (Fin n)).filter (fun j => tr.length ≤ j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact htr_len ▸ j.isLt
    rw [bernTreeExpect, hflt, hpflt]
    simp [a₀]
  | k + 1, tr, hlen => by
    set t := tr.length
    have ht : t < n := by omega
    set j₀ : Fin n := ⟨t, ht⟩
    rw [bernTreeExpect,
      bernTreeExpect_eq_filter_sum n q leafProf k (tr ++ [true]) (by simp; omega),
      bernTreeExpect_eq_filter_sum n q leafProf k (tr ++ [false]) (by simp; omega)]
    -- Identify the two child filters with `a j₀ = true` and `a j₀ ≠ true`:
    have hchild : ∀ b : Bool,
        (Finset.univ : Finset (Fin n → Bool)).filter
          (fun a => ∀ j : Fin n, j.val < (tr ++ [b]).length →
            a j = (tr ++ [b]).getD j.val false) =
        ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun a => ∀ j : Fin n, j.val < t → a j = tr.getD j.val false)).filter
          (fun a => a j₀ = b) := by
      intro b
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
        List.length_singleton]
      constructor
      · intro ha
        refine ⟨fun j hj => ?_, ?_⟩
        · have h := ha j (by omega)
          rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
            ← List.getD_eq_getElem?_getD] at h
        · have h := ha j₀ (by change t < t + 1; omega)
          have hget : (tr ++ [b]).getD t false = b := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_rfl : tr.length ≤ t)]
            simp
          rwa [hget] at h
      · rintro ⟨hpre, hj₀⟩ j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            ← List.getD_eq_getElem?_getD]
          exact hpre j hlt
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          rw [hj₀, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_rfl : tr.length ≤ t)]
          simp
    have hpflt : ∀ b : Bool,
        (Finset.univ : Finset (Fin n)).filter (fun j => (tr ++ [b]).length ≤ j.val) =
        ((Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)).erase j₀ := by
      intro b
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
        List.length_singleton, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun hjeq => by subst hjeq; change t + 1 ≤ t at h; omega, by omega⟩
      · rintro ⟨hne, hle⟩
        have hval_ne : j.val ≠ t := fun hv => hne (Fin.ext hv)
        omega
    have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val) := by
      simp [j₀]
    rw [hchild true, hchild false, hpflt true, hpflt false, Finset.mul_sum, Finset.mul_sum]
    set S := (Finset.univ : Finset (Fin n → Bool)).filter
      (fun a => ∀ j : Fin n, j.val < t → a j = tr.getD j.val false)
    set P := (Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)
    have hfalse_eq : S.filter (fun a => a j₀ = false) = S.filter (fun a => ¬(a j₀ = true)) := by
      ext a; cases a j₀ <;> simp
    rw [hfalse_eq]
    have htrue_sum :
        ∑ a ∈ S.filter (fun a => a j₀ = true),
          q t * ((∏ j ∈ P.erase j₀, (if a j then q j.val else 1 - q j.val)) * leafProf a) =
        ∑ a ∈ S.filter (fun a => a j₀ = true),
          (∏ j ∈ P, (if a j then q j.val else 1 - q j.val)) * leafProf a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj₀ : a j₀ = true := (Finset.mem_filter.1 ha).2
      rw [← Finset.mul_prod_erase P _ hj₀_mem]
      change q t * _ = (if a j₀ then q t else 1 - q t) * _ * leafProf a
      rw [haj₀]
      simp [mul_assoc]
    have hfalse_sum :
        ∑ a ∈ S.filter (fun a => ¬(a j₀ = true)),
          (1 - q t) * ((∏ j ∈ P.erase j₀, (if a j then q j.val else 1 - q j.val)) * leafProf a) =
        ∑ a ∈ S.filter (fun a => ¬(a j₀ = true)),
          (∏ j ∈ P, (if a j then q j.val else 1 - q j.val)) * leafProf a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj₀ : a j₀ = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 ha).2
      rw [← Finset.mul_prod_erase P _ hj₀_mem]
      change (1 - q t) * _ = (if a j₀ then q t else 1 - q t) * _ * leafProf a
      rw [haj₀]
      simp [mul_assoc]
    rw [htrue_sum, hfalse_sum, Finset.sum_filter_add_sum_filter_not]

/-- Exact expected-utility acceptance formula for `reflectiveGamePlayer n u i` (`1508.04145` §4):
for any oracle `O` valued in `[0, 1]`, letting `σ j b := if b then O (E j, 0, halfThresh) else ...`,
`acceptProb (reflectiveGamePlayer n u i) 0 O = (u_i(true, σ_{-i}) - u_i(false, σ_{-i}) + 1) / 2`
and `acceptProb + rejectProb = 1`. -/
theorem reflectiveGamePlayer_accept_reject {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1)
    {O : Query → ℝ}
    (hO : ∀ j : Fin n, O (reflectiveGamePlayer n u j, 0, halfThresh) ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    let σ : Fin n → Bool → ℝ := fun j b =>
      if b then O (reflectiveGamePlayer n u j, 0, halfThresh)
      else 1 - O (reflectiveGamePlayer n u j, 0, halfThresh)
    acceptProb (reflectiveGamePlayer n u i) 0 O =
      (unilateralPayoff (ratThreshGame n u) σ i true -
        unilateralPayoff (ratThreshGame n u) σ i false + 1) / 2 ∧
    acceptProb (reflectiveGamePlayer n u i) 0 O +
      rejectProb (reflectiveGamePlayer n u i) 0 O = 1 := by
  intro σ
  set c := reflectiveGameMaster n u
  set cmd := gamePlayerCmd n u c i.val
  have hc : ∀ trace, Code.eval (reflectiveGamePlayer n u i) (encode ((0 : ℕ), trace)) =
      Part.some (encode (cmd trace)) :=
    Classical.choose_spec (exists_reflectiveGameMaster n u) i
  let q_step : ℕ → ℝ := fun t =>
    if ht : t < n then
      if t = i.val then 1 / 2
      else O (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)
    else 0
  let leafProf : (Fin n → Bool) → ℝ := fun a =>
    (threshVal (u (Function.update a i true) i) -
      threshVal (u (Function.update a i false) i) + 1) / 2
  -- Prove boundedness and exact `specTree` evaluation by induction on `k = n - tr.length`:
  have htree : ∀ (k : ℕ) (tr : List Bool), tr.length + k = n →
      IsBoundedCmd (k + 2) cmd tr ∧
      (specTree cmd O (k + 2) tr).1 =
        bernTreeExpect q_step (fun l => leafProf (fun j => l.getD j.val false)) k tr := by
    intro k
    induction k with
    | zero =>
      intro tr hlen
      have htr_len : tr.length = n := by omega
      have hcmd_n : cmd tr = Sum.inr (Sum.inl
          (payoffDiffThresh
            (u (Function.update (fun j : Fin n => tr.getD j.val false) i true) i)
            (u (Function.update (fun j : Fin n => tr.getD j.val false) i false) i))) := by
        have hi := i.isLt
        have hnotlt : ¬(tr.length < n) := by omega
        dsimp only [cmd, gamePlayerCmd]
        rw [dite_eq_left hi, ite_eq_right hnotlt, ite_eq_left htr_len]
      have hcmd_succ : ∀ b : Bool, cmd (tr ++ [b]) = Sum.inl b := by
        intro b
        have hi := i.isLt
        have hnotlt : ¬((tr ++ [b]).length < n) := by simp [htr_len]
        have hnoteq : (tr ++ [b]).length ≠ n := by simp [htr_len]
        have hget : (tr ++ [b]).getD n false = b := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right htr_len.le]
          simp [htr_len]
        dsimp only [cmd, gamePlayerCmd]
        rw [dite_eq_left hi, ite_eq_right hnotlt, ite_eq_right hnoteq, hget]
      refine ⟨IsBoundedCmd.step_coin _ hcmd_n
        (IsBoundedCmd.halt true (hcmd_succ true))
        (IsBoundedCmd.halt false (hcmd_succ false)), ?_⟩
      obtain ⟨htval, htmem⟩ := threshVal_payoffDiffThresh
        (hu (Function.update (fun j : Fin n => tr.getD j.val false) i true) i)
        (hu (Function.update (fun j : Fin n => tr.getD j.val false) i false) i)
      have hst1 : specTree cmd O 1 (tr ++ [true]) = (1, 0) := by
        rw [specTree, hcmd_succ true]
      have hsf1 : specTree cmd O 1 (tr ++ [false]) = (0, 1) := by
        rw [specTree, hcmd_succ false]
      rw [specTree, hcmd_n]
      dsimp only
      rw [hst1, hsf1, clamp01_of_mem_Icc htmem, htval, bernTreeExpect]
      dsimp only [leafProf]
      ring
    | succ k ih =>
      intro tr hlen
      set t := tr.length
      have ht : t < n := by omega
      obtain ⟨hBt, hst⟩ := ih (tr ++ [true]) (by simp; omega)
      obtain ⟨hBf, hsf⟩ := ih (tr ++ [false]) (by simp; omega)
      by_cases heq : t = i.val
      · have hcmd_t : cmd tr = Sum.inr (Sum.inl halfThresh) := by
          have hi := i.isLt
          simp [cmd, gamePlayerCmd, hi, t, heq]
        refine ⟨IsBoundedCmd.step_coin halfThresh hcmd_t hBt hBf, ?_⟩
        have hcl : clamp01 (threshVal halfThresh) = q_step t := by
          rw [threshVal_halfThresh, clamp01_of_mem_Icc ⟨by norm_num, by norm_num⟩]
          simp [q_step, heq]
        rw [specTree, hcmd_t]
        dsimp only
        rw [hcl, hst, hsf, bernTreeExpect]
      · have hcmd_t : cmd tr = Sum.inr (Sum.inr
            (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)) := by
          have hi := i.isLt
          simp [cmd, gamePlayerCmd, hi, ht, t, heq, reflectiveGamePlayer, c]
        refine ⟨IsBoundedCmd.step_query _ hcmd_t hBt hBf, ?_⟩
        have hcl : clamp01 (O (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)) = q_step t := by
          rw [clamp01_of_mem_Icc (hO ⟨t, ht⟩)]
          simp [q_step, ht, heq]
        rw [specTree, hcmd_t]
        dsimp only
        rw [hcl, hst, hsf, bernTreeExpect]
  obtain ⟨hB0, hs0⟩ := htree n [] (Nat.zero_add n)
  obtain ⟨ha, _, hsum⟩ := acceptProb_rejectProb_of_bounded hc hB0 O
  refine ⟨?_, hsum⟩
  rw [ha, hs0, bernTreeExpect_eq_filter_sum n q_step leafProf n [] (Nat.zero_add n)]
  have hflt_univ : (Finset.univ : Finset (Fin n → Bool)).filter
      (fun a => ∀ j : Fin n, j.val < ([] : List Bool).length → a j = ([] : List Bool).getD j.val false) =
      Finset.univ := by
    ext a; simp
  have hpflt_univ : (Finset.univ : Finset (Fin n)).filter
      (fun j => ([] : List Bool).length ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hflt_univ, hpflt_univ]
  -- Relate `∑ a, (∏ j, bern (q_step j) (a j)) * leafProf a` to `unilateralPayoff`:
  let σ' : Fin n → Bool → ℝ := fun j b => if b then q_step j.val else 1 - q_step j.val
  have hσ'_sum : σ' i true + σ' i false = 1 := by simp [σ']
  have hσ'_other : ∀ j ∈ Finset.univ.erase i, ∀ b : Bool, σ' j b = σ j b := by
    intro j hj b
    have hne : j.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    cases b <;> simp [σ', σ, q_step, hne]
  have hbool_ne : ∀ {x y : Bool}, ¬(x = y) → x = !y := by
    intro x y h
    cases x <;> cases y <;> simp at h ⊢
  have hunil_rel : ∀ b₀ : Bool,
      ∑ a : Fin n → Bool,
        (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
      unilateralPayoff (ratThreshGame n u) σ i b₀ := by
    intro b₀
    rw [unilateralPayoff_eq_sum_erase]
    dsimp only [ratThreshGame]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n → Bool => a i = b₀)]
    -- Map `{a | a i ≠ b₀}` bijectively to `{a | a i = b₀}` via `a ↦ Function.update a i b₀`:
    have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬(a i = b₀)),
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
          σ' i (!b₀) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) *
            threshVal (u a i) := by
      refine Finset.sum_bij (fun a _ => Function.update a i b₀)
        (fun a _ => by simp)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          funext j
          by_cases hji : j = i
          · subst hji
            rw [hbool_ne (Finset.mem_filter.1 ha₁).2, hbool_ne (Finset.mem_filter.1 ha₂).2]
          · have h := congrFun heq j
            simpa [Function.update_of_ne hji] using h)
        (fun a ha => by
          refine ⟨Function.update a i (!b₀), ?_, ?_⟩
          · simp [Finset.mem_filter]
          · funext j
            by_cases hji : j = i
            · subst hji
              simp [(Finset.mem_filter.1 ha).2]
            · simp [Function.update_of_ne hji])
        (fun a ha => by
          have hai : a i = !b₀ := hbool_ne (Finset.mem_filter.1 ha).2
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hai]
          have hrest : ∏ j ∈ Finset.univ.erase i, σ' j (a j) =
              ∏ j ∈ Finset.univ.erase i, σ j (Function.update a i b₀ j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [hσ'_other j hj, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, mul_assoc])
    have hpos_part : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
          σ' i b₀ * (∏ j ∈ Finset.univ.erase i, σ j (a j)) *
            threshVal (u a i) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hai : a i = b₀ := (Finset.mem_filter.1 ha).2
      have hupd : Function.update a i b₀ = a := by
        funext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
      rw [hupd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hai]
      have hrest : ∏ j ∈ Finset.univ.erase i, σ' j (a j) =
          ∏ j ∈ Finset.univ.erase i, σ j (a j) :=
        Finset.prod_congr rfl fun j hj => hσ'_other j hj (a j)
      rw [hrest, mul_assoc]
    rw [hpos_part, hbij, ← Finset.sum_add_distrib]
    have hsum1 : σ' i b₀ + σ' i (!b₀) = 1 := by
      cases b₀ <;> simp [σ']
    have hcomb : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
          (σ' i b₀ * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) +
            σ' i (!b₀) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i)) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
          (1 : ℝ) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc _ = (σ' i b₀ + σ' i (!b₀)) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) *
            threshVal (u a i) := by ring
        _ = _ := by rw [hsum1]
    rw [hcomb]
    -- Show RHS equals the same filtered sum by splitting `Finset.univ` on `a i = b₀`:
    symm
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a : Fin n → Bool => a i = b₀)
      (fun a => ((if a i = b₀ then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i))
    -- Note `Classical.decEq Bool` inside `unilateralPayoff_eq_sum_erase` agrees with `=`:
    have hrhs_eq : (∑ a : Fin n → Bool,
        ((@ite ℝ (a i = b₀) (Classical.decEq Bool (a i) b₀) 1 0) *
          ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i)) =
        ∑ a : Fin n → Bool,
          ((if a i = b₀ then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a i = b₀ <;> simp [h]
    rw [hrhs_eq, ← hsplit]
    have hoff : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬(a i = b₀)),
        ((if a i = b₀ then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a i ≠ b₀ := (Finset.mem_filter.1 ha).2
      simp [hne]
    rw [hoff, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a i = b₀ := (Finset.mem_filter.1 ha).2
    simp [hai]
  have htot_prob : ∑ a : Fin n → Bool, (∏ j : Fin n, σ' j (a j)) = 1 := by
    have hprod_sum : ∏ j : Fin n, (∑ b : Bool, σ' j b) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      simp [σ']
    rw [Fintype.prod_sum] at hprod_sum
    exact hprod_sum
  have hexpand : ∑ a : Fin n → Bool,
        (∏ j : Fin n, (if a j then q_step j.val else 1 - q_step j.val)) * leafProf a =
      ((∑ a : Fin n → Bool,
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i true) i)) -
        (∑ a : Fin n → Bool,
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i false) i)) +
        (∑ a : Fin n → Bool, ∏ j : Fin n, σ' j (a j))) / 2 := by
    simp only [leafProf, σ']
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, hunil_rel true, hunil_rel false, htot_prob]

/-- **Fallenstein–Taylor Embedded Reflective Nash Theorem (`1508.04145` Theorem 4.1)**:
In any `n`-player `[0, 1]` rational normal-form game `u`, an oracle `O` valued in `[0, 1]` is
reflective on the finite set of player queries `{(reflectiveGamePlayer n u i, 0, halfThresh) | i}`
**if and only if** the induced mixed-strategy profile
`σ i b = if b then O (E_i, 0, 1/2) else 1 - O (E_i, 0, 1/2)` is a Nash equilibrium of `ratThreshGame n u`. -/
theorem reflective_agents_play_nash {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1)
    {O : Query → ℝ} (hO_mem : ∀ q, O q ∈ Set.Icc (0 : ℝ) 1) :
    let R : Set Query := { q | ∃ i : Fin n, q = (reflectiveGamePlayer n u i, 0, halfThresh) }
    let σ : Fin n → Bool → ℝ := fun i b =>
      if b then O (reflectiveGamePlayer n u i, 0, halfThresh)
      else 1 - O (reflectiveGamePlayer n u i, 0, halfThresh)
    IsReflectiveOracleOn R O ↔ IsNashEquilibrium (ratThreshGame n u) σ := by
  intro R σ
  have hσ_mix : IsMixedProfile σ := by
    refine ⟨fun i b => ?_, fun i => by simp [σ]⟩
    cases b
    · exact sub_nonneg.2 (hO_mem _).2
    · exact (hO_mem _).1
  constructor
  · intro hR
    refine ⟨hσ_mix, fun i b => ?_⟩
    obtain ⟨hacc, hhalts⟩ :=
      reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
    have hR_i : IsReflectiveOracleOn {(reflectiveGamePlayer n u i, 0, halfThresh)} O :=
      ⟨hR.mem_Icc,
        fun _ hq => hR.gt_imp_one ⟨i, Set.mem_singleton_iff.1 hq⟩,
        fun _ hq => hR.lt_imp_zero ⟨i, Set.mem_singleton_iff.1 hq⟩⟩
    obtain ⟨_, hopt⟩ := reflective_cdt_optimal hR_i hacc hhalts
    rw [expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i]
    simp only [Fintype.sum_bool, σ, ↓reduceIte]
    cases b
    · simpa using hopt 0 ⟨le_rfl, zero_le_one⟩
    · simpa using hopt 1 ⟨zero_le_one, le_rfl⟩
  · rintro ⟨_, hnash⟩
    refine ⟨hO_mem, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ hgt
      obtain ⟨hacc, _⟩ := reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
      change threshVal halfThresh < acceptProb (reflectiveGamePlayer n u i) 0 O at hgt
      rw [threshVal_halfThresh, hacc] at hgt
      have hstrict : unilateralPayoff (ratThreshGame n u) σ i false <
          unilateralPayoff (ratThreshGame n u) σ i true := by linarith
      have hexp := expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i
      simp only [Fintype.sum_bool] at hexp
      have hle_true := hnash i true
      rw [hexp] at hle_true
      set p := O (reflectiveGamePlayer n u i, 0, halfThresh)
      have hp_le : p ≤ 1 := (hO_mem _).2
      change unilateralPayoff (ratThreshGame n u) σ i true ≤
        p * unilateralPayoff (ratThreshGame n u) σ i true +
          (1 - p) * unilateralPayoff (ratThreshGame n u) σ i false at hle_true
      nlinarith
    · rintro _ ⟨i, rfl⟩ hlt
      obtain ⟨hacc, hhalts⟩ := reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
      change 1 - threshVal halfThresh < rejectProb (reflectiveGamePlayer n u i) 0 O at hlt
      rw [threshVal_halfThresh] at hlt
      have hstrict : unilateralPayoff (ratThreshGame n u) σ i true <
          unilateralPayoff (ratThreshGame n u) σ i false := by linarith
      have hexp := expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i
      simp only [Fintype.sum_bool] at hexp
      have hle_false := hnash i false
      rw [hexp] at hle_false
      set p := O (reflectiveGamePlayer n u i, 0, halfThresh)
      have hp_nn : 0 ≤ p := (hO_mem _).1
      change unilateralPayoff (ratThreshGame n u) σ i false ≤
        p * unilateralPayoff (ratThreshGame n u) σ i true +
          (1 - p) * unilateralPayoff (ratThreshGame n u) σ i false at hle_false
      nlinarith

/-- **Existence of Reflective Nash Equilibrium (`1508.04145` Theorem 4.1 + Theorem 2.1)**:
there exists a globally reflective oracle `O` under which the mutually quined programs
`reflectiveGamePlayer n u` play an exact Nash equilibrium of `ratThreshGame n u` (and in fact
*every* reflective oracle `O` induces a Nash equilibrium). -/
theorem exists_reflective_nash {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1) :
    ∃ O : Query → ℝ, IsReflectiveOracle O ∧
      IsNashEquilibrium (ratThreshGame n u)
        (fun i b =>
          if b then O (reflectiveGamePlayer n u i, 0, halfThresh)
          else 1 - O (reflectiveGamePlayer n u i, 0, halfThresh)) := by
  obtain ⟨O, hO⟩ := exists_reflectiveOracle
  refine ⟨O, hO, (reflective_agents_play_nash hu hO.mem_Icc).1 ?_⟩
  exact ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩

/-- Rational `[0, 1]` Matching Pennies payoff table for `n = 2`. -/
def mpRatThresh (a : Fin 2 → Bool) (i : Fin 2) : RatThresh :=
  if i = 0 then
    if a 0 = a 1 then (1, 0) else (0, 0)
  else
    if a 0 = a 1 then (0, 0) else (1, 0)

/-- **Reflective Resolution of Matching Pennies (`1508.04145` §1, §4)**: when two Fallenstein–Taylor
reflective agents play Matching Pennies by mutually querying each other through *any* reflective
oracle `O`, both players are forced to randomize `50 / 50` (`O (E_0, 0, 1/2) = 1/2` and
`O (E_1, 0, 1/2) = 1/2`). -/
theorem reflective_matching_pennies_eq_half {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O (reflectiveGamePlayer 2 mpRatThresh 0, 0, halfThresh) = 1 / 2 ∧
    O (reflectiveGamePlayer 2 mpRatThresh 1, 0, halfThresh) = 1 / 2 := by
  have hu : ∀ a i, (mpRatThresh a i).1 ≤ (mpRatThresh a i).2 + 1 := by
    intro a i
    fin_cases i <;> by_cases h : a 0 = a 1 <;> simp [mpRatThresh, h]
  have hR : IsReflectiveOracleOn
      { q | ∃ i : Fin 2, q = (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh) } O :=
    ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩
  have hnash := (reflective_agents_play_nash hu hO.mem_Icc).1 hR
  set p := O (reflectiveGamePlayer 2 mpRatThresh 0, 0, halfThresh)
  set q := O (reflectiveGamePlayer 2 mpRatThresh 1, 0, halfThresh)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
  -- Translate `IsNashEquilibrium` on `Fin 2` into `matching_pennies_mixed_nash_iff`:
  refine (matching_pennies_mixed_nash_iff hp hq).1 ?_
  let σ : Fin 2 → Bool → ℝ := fun i b =>
    if b then O (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh)
    else 1 - O (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh)
  have hmix := (isNashEquilibrium_iff_mixed (ratThreshGame 2 mpRatThresh) hnash.1).1 hnash
  -- Explicit formula for `expectedPayoff` on `Fin 2 → Bool`:
  have hexp0 : ∀ τ₀ : Bool → ℝ,
      expectedPayoff (ratThreshGame 2 mpRatThresh) (Function.update σ 0 τ₀) 0 =
        τ₀ true * q + τ₀ false * (1 - q) := by
    intro τ₀
    unfold expectedPayoff
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_two, finTwoArrowEquiv, ratThreshGame, mpRatThresh, threshVal, σ, q]
  have hexp0_base : expectedPayoff (ratThreshGame 2 mpRatThresh) σ 0 =
      p * q + (1 - p) * (1 - q) := by
    have h := hexp0 (σ 0)
    rw [Function.update_eq_self] at h
    simpa [σ, p] using h
  have hexp1 : ∀ τ₁ : Bool → ℝ,
      expectedPayoff (ratThreshGame 2 mpRatThresh) (Function.update σ 1 τ₁) 1 =
        p * τ₁ false + (1 - p) * τ₁ true := by
    intro τ₁
    unfold expectedPayoff
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_two, finTwoArrowEquiv, ratThreshGame, mpRatThresh, threshVal, σ, p]
  have hexp1_base : expectedPayoff (ratThreshGame 2 mpRatThresh) σ 1 =
      p * (1 - q) + (1 - p) * q := by
    have h := hexp1 (σ 1)
    rw [Function.update_eq_self] at h
    simpa [σ, q] using h
  constructor
  · intro p' hp'
    have h := hmix 0 (fun b => if b then p' else 1 - p')
      (fun b => by cases b <;> simp <;> linarith [hp'.1, hp'.2])
      (by simp)
    rw [hexp0, hexp0_base] at h
    simpa using h
  · intro q' hq'
    have h := hmix 1 (fun b => if b then q' else 1 - q')
      (fun b => by cases b <;> simp <;> linarith [hq'.1, hq'.2])
      (by simp)
    rw [hexp1, hexp1_base] at h
    simpa using h

/-! ### 4.3 Multi-Agent Chronological Environments & Reflective Grain of Truth (`1609.05058`) -/

/-- Auxiliary `O`-completed causal policy evaluator from prefix `preA` against full percept list
`fullE` (`1609.05058` §3.1–3.2). Both actions and percepts are indexed via `Fintype.equivFin` so
no `Primcodable` hypothesis on `A` or `E` is needed. -/
noncomputable def completedPolicyFrom {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) : List A → List E → List A → ℝ≥0∞
  | _, _, [] => 1
  | preA, fullE, a :: as =>
    ENNReal.ofReal
      (stickBreak
        (fun k => completedProb M
          (encode (preA.map (fun x => (Fintype.equivFin A x).val),
            (fullE.take preA.length).map (fun y => (Fintype.equivFin E y).val), k)) O)
        (Fintype.equivFin A a)) *
      completedPolicyFrom M O (preA ++ [a]) fullE as

/-- **Reflectively Completed Causal Policy (`completedPolicy M O`, `1609.05058` §3.2)**:
converts any probabilistic oracle machine `M : Code` into a proper `IsPolicyMeasure` over `(A, E)`. -/
noncomputable def completedPolicy {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  completedPolicyFrom M O [] es as

private theorem completedPolicyFrom_take_congr {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) :
    ∀ (as preA : List A) (es₁ es₂ : List E),
      (∀ t < preA.length + as.length, es₁.take t = es₂.take t) →
      completedPolicyFrom M O preA es₁ as = completedPolicyFrom M O preA es₂ as
  | [], _, _, _, _ => rfl
  | a :: as, preA, es₁, es₂, htake => by
    have hhead : es₁.take preA.length = es₂.take preA.length :=
      htake preA.length (by simp)
    have htail : completedPolicyFrom M O (preA ++ [a]) es₁ as =
        completedPolicyFrom M O (preA ++ [a]) es₂ as :=
      completedPolicyFrom_take_congr M O as (preA ++ [a]) es₁ es₂ fun t ht =>
        htake t (by simp at ht ⊢; omega)
    simp only [completedPolicyFrom, hhead, htail]

private theorem completedPolicyFrom_append_singleton {A E : Type} [Fintype A] [Nonempty A]
    [Fintype E] (M : Code) (O : Query → ℝ) :
    ∀ (as preA : List A) (fullE : List E) (a : A),
      completedPolicyFrom M O preA fullE (as ++ [a]) =
        completedPolicyFrom M O preA fullE as *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode ((preA ++ as).map (fun x => (Fintype.equivFin A x).val),
                  (fullE.take (preA ++ as).length).map (fun y => (Fintype.equivFin E y).val), k)) O)
              (Fintype.equivFin A a))
  | [], preA, fullE, a => by simp [completedPolicyFrom]
  | a₀ :: as, preA, fullE, a => by
    have ih := completedPolicyFrom_append_singleton M O as (preA ++ [a₀]) fullE a
    simp only [List.cons_append, completedPolicyFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isPolicyMeasure_completedPolicy {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) :
    IsPolicyMeasure (completedPolicy (A := A) (E := E) M O) where
  nil := rfl
  percept_invariant as es hlen a e := by
    apply completedPolicyFrom_take_congr
    intro t ht
    simp only [List.length_nil, Nat.zero_add, List.length_append, List.length_singleton] at ht
    exact List.take_append_of_le_length (by omega)
  action_additive as es hlen := by
    have happ : ∀ a : A, completedPolicy M O (as ++ [a]) es =
        completedPolicy M O as es *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (as.map (fun x => (Fintype.equivFin A x).val),
                  es.map (fun y => (Fintype.equivFin E y).val), k)) O)
              (Fintype.equivFin A a)) := by
      intro a
      have h := completedPolicyFrom_append_singleton M O as [] es a
      have htake : es.take as.length = es := by rw [hlen, List.take_length]
      simpa [completedPolicy, htake] using h
    simp only [happ, ← Finset.mul_sum]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val), k)) O
    have hsum1 : ∑ a : A, ENNReal.ofReal (stickBreak f (Fintype.equivFin A a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => stickBreak_nonneg f _)]
      have hbij : ∑ a : A, stickBreak f (Fintype.equivFin A a) =
          ∑ i : Fin (Fintype.card A), stickBreak f i :=
        Fintype.sum_equiv (Fintype.equivFin A) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum1, mul_one]

/-- Two oracle machines whose step evaluations `Code.eval M (encode (x, trace))` agree on every
transcript `trace` induce identical asymptotic `acceptProb` and `rejectProb`. -/
theorem acceptProb_rejectProb_eq_of_eval_eq {M₁ M₂ : Code} {x₁ x₂ : ℕ}
    (heq : ∀ trace : List Bool, Code.eval M₁ (encode (x₁, trace)) =
      Code.eval M₂ (encode (x₂, trace)))
    (O : Query → ℝ) :
    acceptProb M₁ x₁ O = acceptProb M₂ x₂ O ∧
    rejectProb M₁ x₁ O = rejectProb M₂ x₂ O := by
  have hle : ∀ {A B : Code} {y₁ y₂ : ℕ},
      (∀ trace : List Bool, Code.eval A (encode (y₁, trace)) = Code.eval B (encode (y₂, trace))) →
      acceptProb A y₁ O ≤ acceptProb B y₂ O ∧ rejectProb A y₁ O ≤ rejectProb B y₂ O := by
    intro A B y₁ y₂ hAB
    have htree : ∀ (d fuel₁ : ℕ) (trace : List Bool),
        ∃ fuel₂ : ℕ, ∀ f ≥ fuel₂,
          (evalTree fuel₁ A y₁ O d trace).1 ≤ (evalTree f B y₂ O d trace).1 ∧
          (evalTree fuel₁ A y₁ O d trace).2 ≤ (evalTree f B y₂ O d trace).2 := by
      intro d
      induction d with
      | zero => intro _ _; exact ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
      | succ d ih =>
        intro fuel₁ trace
        rcases hev₁ : Code.evaln fuel₁ A (encode (y₁, trace)) with _ | v
        · refine ⟨0, fun f _ => ?_⟩
          obtain ⟨hb1, hb2, _⟩ := evalTree_bounds f B y₂ O (d + 1) trace
          have h0 : evalTree fuel₁ A y₁ O (d + 1) trace = (0, 0) := by
            rw [evalTree, hev₁]; rfl
          rw [h0]
          exact ⟨hb1, hb2⟩
        · have hv_mem : v ∈ Code.eval B (encode (y₂, trace)) := by
            rw [← hAB trace]
            exact Code.evaln_sound hev₁
          obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv_mem
          obtain ⟨Ft, hFt⟩ := ih fuel₁ (trace ++ [true])
          obtain ⟨Ff, hFf⟩ := ih fuel₁ (trace ++ [false])
          refine ⟨max s (max Ft Ff), fun f hf => ?_⟩
          have hev₂ : Code.evaln f B (encode (y₂, trace)) = some v :=
            Option.mem_def.1 (Code.evaln_mono ((le_max_left _ _).trans hf) hs)
          simp only [evalTree, hev₁, hev₂]
          have hbind : (some v >>= decode (α := OracleCmd)) = decode (α := OracleCmd) v := rfl
          rw [hbind]
          obtain ⟨ht1, ht2⟩ := hFt f ((le_max_left _ _).trans ((le_max_right _ _).trans hf))
          obtain ⟨hf1, hf2⟩ := hFf f ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
          rcases decode (α := OracleCmd) v with _ | (b | r | q)
          · exact ⟨le_rfl, le_rfl⟩
          · cases b <;> exact ⟨le_rfl, le_rfl⟩
          · obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
            exact ⟨by nlinarith, by nlinarith⟩
          · obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
            exact ⟨by nlinarith, by nlinarith⟩
    constructor
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).1
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).1
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbTrue B y₂ O) N)
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).2
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).2
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbFalse B y₂ O) N)
  obtain ⟨h12_a, h12_r⟩ := hle heq
  obtain ⟨h21_a, h21_r⟩ := hle (fun tr => (heq tr).symm)
  exact ⟨le_antisymm h12_a h21_a, le_antisymm h12_r h21_r⟩

/-- **Grain of Truth Directly Inside `reflectiveChronM` (`grain_of_truth_in_reflectiveM`,
`1609.05058` Theorem 4 for 2-player simultaneous games)**:
For any reflective oracle `O` and any halting `O`-oracle opponent machine `M₂ : Code`, the
unmodified universal reflective chronological prior `reflectiveChronM A₁ A₂ O` from Section 3
realizes `opponentAsEnv (completedPolicy M₂ O)` as an exact `completedChronEnv M_env O` component
and multiplicatively dominates it with positive weight `2^{-(encode M_env + 1)} > 0`. -/
theorem grain_of_truth_in_reflectiveM {A₁ A₂ : Type}
    [Primcodable A₁] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M₂ : Code) (hhalts : ∀ y : ℕ, acceptProb M₂ y O + rejectProb M₂ y O = 1) :
    (∃ M_env : Code,
      opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O) =
        completedChronEnv (A := A₁) (E := A₂) M_env O) ∧
    ChronDominates (reflectiveChronM A₁ A₂ O)
      (opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O)) := by
  -- Build a `Primrec` finite lookup table for `a₁ ↦ (Fintype.equivFin A₁ a₁).val`:
  let K₁ : ℕ := (Finset.univ : Finset A₁).sup encode + 1
  let idxAt : ℕ → ℕ := fun k =>
    match decode (α := A₁) k with
    | some a => (Fintype.equivFin A₁ a).val
    | none => 0
  let tblA₁ : List ℕ := (List.range K₁).map idxAt
  have htbl_eq : ∀ a : A₁, (tblA₁[encode a]?).getD 0 = (Fintype.equivFin A₁ a).val := by
    intro a
    have hlt : encode a < K₁ :=
      Nat.lt_succ_of_le (Finset.le_sup (f := encode) (Finset.mem_univ a))
    have hlen : tblA₁.length = K₁ := by simp [tblA₁]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hlt)]
    simp [tblA₁, idxAt, encodek]
  have hidx_prim : Primrec fun a : A₁ => (Fintype.equivFin A₁ a).val := by
    refine (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const tblA₁) Primrec.encode)
      (Primrec.const 0)).of_eq htbl_eq
  have hmap_prim : Primrec fun as : List A₁ => as.map (fun a => (Fintype.equivFin A₁ a).val) :=
    Primrec.list_map Primrec.id (hidx_prim.comp Primrec.snd).to₂
  let defTup : List A₁ × List ℕ × A₁ × ℕ := ([], [], Classical.arbitrary A₁, 0)
  let repack : ℕ → ℕ := fun x =>
    let q := (decode (α := List A₁ × List ℕ × A₁ × ℕ) x).getD defTup
    encode (q.2.1, q.1.map (fun a => (Fintype.equivFin A₁ a).val), q.2.2.2)
  have hrepack_comp : Computable repack := by
    have hq : Computable fun x : ℕ =>
        (decode (α := List A₁ × List ℕ × A₁ × ℕ) x).getD defTup :=
      Computable.option_getD Computable.decode (Computable.const defTup)
    exact Computable.encode.comp <|
      Computable.pair (Computable.fst.comp (Computable.snd.comp hq)) <|
        Computable.pair (hmap_prim.to_comp.comp (Computable.fst.comp hq))
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))
  have hprep_comp : Computable fun m : ℕ =>
      let xt := (decode (α := ℕ × List Bool) m).getD (0, [])
      encode (repack xt.1, xt.2) := by
    have hxt : Computable fun m : ℕ => (decode (α := ℕ × List Bool) m).getD (0, []) :=
      Computable.option_getD Computable.decode (Computable.const (0, []))
    exact Computable.encode.comp
      (Computable.pair (hrepack_comp.comp (Computable.fst.comp hxt)) (Computable.snd.comp hxt))
  have hpart : Nat.Partrec fun m : ℕ =>
      Code.eval M₂ (let xt := (decode (α := ℕ × List Bool) m).getD (0, []);
        encode (repack xt.1, xt.2)) :=
    Partrec.nat_iff.1 (Code.eval_part.comp (Computable.const M₂) hprep_comp)
  obtain ⟨M_env, hM_env⟩ := Code.exists_code.1 hpart
  have heval_eq : ∀ (x : ℕ) (trace : List Bool),
      Code.eval M_env (encode (x, trace)) = Code.eval M₂ (encode (repack x, trace)) := by
    intro x trace
    rw [congrFun hM_env (encode (x, trace))]
    simp [encodek]
  have hcomp_eq : ∀ x : ℕ, completedProb M_env x O = completedProb M₂ (repack x) O := by
    intro x
    obtain ⟨ha_eq, hr_eq⟩ := acceptProb_rejectProb_eq_of_eval_eq (heval_eq x) O
    have hhalts_env : acceptProb M_env x O + rejectProb M_env x O = 1 := by
      rw [ha_eq, hr_eq]; exact hhalts (repack x)
    rw [completedProb_eq_acceptProb_of_halts hO hhalts_env,
      completedProb_eq_acceptProb_of_halts hO (hhalts (repack x)), ha_eq]
  have henv_eq : opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O) =
      completedChronEnv (A := A₁) (E := A₂) M_env O := by
    funext as es
    by_cases hlen : as.length = es.length
    · -- Induct on `as` from the right using `List.reverseRecOn`:
      induction as using List.reverseRecOn generalizing es with
      | nil =>
        have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
        subst hes
        simp [opponentAsEnv, completedPolicy, completedPolicyFrom,
          completedChronEnv, completedChronEnvFrom]
      | append_singleton as₀ a₁ ih =>
        rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, a₂, rfl⟩
        · simp at hlen
        · have hlen₀ : as₀.length = es₀.length := by simp at hlen; omega
          have hih := ih es₀ hlen₀
          simp only [opponentAsEnv, hlen₀, ↓reduceIte] at hih
          have hlen_succ : (as₀ ++ [a₁]).length = (es₀ ++ [a₂]).length := by simp [hlen₀]
          simp only [opponentAsEnv, hlen_succ, ↓reduceIte]
          rw [(isPolicyMeasure_completedPolicy M₂ O).percept_invariant es₀ as₀ hlen₀.symm a₂ a₁]
          have hpol_step : completedPolicy M₂ O (es₀ ++ [a₂]) as₀ =
              completedPolicy M₂ O es₀ as₀ *
                ENNReal.ofReal
                  (stickBreak
                    (fun k => completedProb M₂
                      (encode (es₀.map (fun y => (Fintype.equivFin A₂ y).val),
                        as₀.map (fun x => (Fintype.equivFin A₁ x).val), k)) O)
                    (Fintype.equivFin A₂ a₂)) := by
            have h := completedPolicyFrom_append_singleton M₂ O es₀ [] as₀ a₂
            have htake : as₀.take es₀.length = as₀ := by rw [← hlen₀, List.take_length]
            simpa [completedPolicy, htake] using h
          have hchron_step : completedChronEnv M_env O (as₀ ++ [a₁]) (es₀ ++ [a₂]) =
              completedChronEnv M_env O as₀ es₀ *
                ENNReal.ofReal
                  (stickBreak
                    (fun k => completedProb M_env
                      (encode (as₀, es₀.map (fun y => (Fintype.equivFin A₂ y).val), a₁, k)) O)
                    (Fintype.equivFin A₂ a₂)) := by
            simpa [completedChronEnv] using
              completedChronEnvFrom_append_singleton M_env O [] [] as₀ es₀ hlen₀ a₁ a₂
          rw [hpol_step, hchron_step, hih]
          congr 3
          funext k
          rw [hcomp_eq]
          simp [repack, encodek]
    · simp [opponentAsEnv, hlen, (isChronMeasure_completedChronEnv M_env O).length_ne hlen]
  exact ⟨⟨M_env, henv_eq⟩, henv_eq ▸ reflectiveChronM_dominates O M_env⟩

/-! #### General `n`-Player Chronological Environments & `reflectiveGrainPrior` (`1609.05058` §3) -/

/-- Independent `n`-player joint policy `∏_{j : Fin n} π_j(jas_j ‖ jes_j)` (`1609.05058` §3.1). -/
noncomputable def jointPolicy {n : ℕ} {A E : Type}
    (π : Fin n → List A → List E → ℝ≥0∞)
    (jas : List (Fin n → A)) (jes : List (Fin n → E)) : ℝ≥0∞ :=
  ∏ j : Fin n, π j (jas.map (· j)) (jes.map (· j))

theorem isPolicyMeasure_jointPolicy {n : ℕ} {A E : Type} [Fintype A]
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) :
    IsPolicyMeasure (jointPolicy π) where
  nil := by simp [jointPolicy, fun j => (hπ j).nil]
  percept_invariant jas jes hlen ja je := by
    simp only [jointPolicy, List.map_append, List.map_singleton]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hπ j).percept_invariant (jas.map (· j)) (jes.map (· j)) (by simp [hlen]) (ja j) (je j)
  action_additive jas jes hlen := by
    simp only [jointPolicy, List.map_append, List.map_singleton]
    rw [← Fintype.prod_sum (f := fun j x => π j (jas.map (· j) ++ [x]) (jes.map (· j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hπ j).action_additive (jas.map (· j)) (jes.map (· j)) (by simp [hlen])

/-- **Player `i`'s Subjective Chronological Environment `subjEnv σ π i`** (`1609.05058` eq. (2)):
marginalizes the multi-agent environment `σ` against the other players' policies `π_{-i}` over all
joint action/percept histories consistent with `(as_i, es_i)`. -/
noncomputable def subjEnv {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    (σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞)
    (π : Fin n → List A → List E → ℝ≥0∞) (i : Fin n)
    (as_i : List A) (es_i : List E) : ℝ≥0∞ :=
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq E := Classical.decEq E
  letI : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
  letI : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
  if as_i.length = es_i.length then
    ∑ jas ∈ words (Fin n → A) as_i.length,
      if jas.map (· i) = as_i then
        ∑ jes ∈ words (Fin n → E) es_i.length,
          if jes.map (· i) = es_i then
            σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
          else 0
      else 0
  else 0

/-- **`subjEnv σ π i` is a proper `IsChronMeasure`** (`1609.05058` §3.1): causal percept
invariance of `π_{-i}` and chronological additivity of `σ` make `subjEnv σ π i` causal in `as_i`. -/
theorem isChronMeasure_subjEnv {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    {σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞} (hσ : IsChronMeasure σ)
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) (i : Fin n) :
    IsChronMeasure (subjEnv σ π i) where
  nil := by
    simp [subjEnv, words_zero, hσ.nil, fun j => (hπ j).nil]
  length_ne hlen := by simp [subjEnv, hlen]
  chron_additive as_i es_i hlen a_i := by
    let : DecidableEq A := Classical.decEq A
    let : DecidableEq E := Classical.decEq E
    let : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
    let : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
    set t := as_i.length
    have hes_len : es_i.length = t := hlen.symm
    have hstep_len : ∀ e_i : E, (as_i ++ [a_i]).length = (es_i ++ [e_i]).length :=
      fun _ => by simp only [List.length_append, List.length_singleton]; exact congrArg (· + 1) hlen
    -- Unfold `subjEnv` on LHS and RHS:
    change (∑ e_i : E,
        if (as_i ++ [a_i]).length = (es_i ++ [e_i]).length then
          ∑ jas' ∈ words (Fin n → A) (as_i ++ [a_i]).length,
            if jas'.map (· i) = as_i ++ [a_i] then
              ∑ jes' ∈ words (Fin n → E) (es_i ++ [e_i]).length,
                if jes'.map (· i) = es_i ++ [e_i] then
                  σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
                else 0
            else 0
        else 0) =
      if as_i.length = es_i.length then
        ∑ jas ∈ words (Fin n → A) as_i.length,
          if jas.map (· i) = as_i then
            ∑ jes ∈ words (Fin n → E) es_i.length,
              if jes.map (· i) = es_i then
                σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
              else 0
          else 0
      else 0
    rw [ite_eq_left hlen]
    have hlhs_ite : ∀ e_i : E,
        (if (as_i ++ [a_i]).length = (es_i ++ [e_i]).length then
          ∑ jas' ∈ words (Fin n → A) (as_i ++ [a_i]).length,
            if jas'.map (· i) = as_i ++ [a_i] then
              ∑ jes' ∈ words (Fin n → E) (es_i ++ [e_i]).length,
                if jes'.map (· i) = es_i ++ [e_i] then
                  σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
                else 0
            else 0
        else 0) =
        ∑ jas' ∈ words (Fin n → A) (t + 1),
          if jas'.map (· i) = as_i ++ [a_i] then
            ∑ jes' ∈ words (Fin n → E) (t + 1),
              if jes'.map (· i) = es_i ++ [e_i] then
                σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
              else 0
          else 0 := by
      intro e_i
      rw [ite_eq_left (hstep_len e_i)]
      simp only [List.length_append, List.length_singleton, hes_len, t]
    simp only [hlhs_ite, hes_len]
    change (∑ e_i : E,
        ∑ jas' ∈ words (Fin n → A) (t + 1),
          if jas'.map (· i) = as_i ++ [a_i] then
            ∑ jes' ∈ words (Fin n → E) (t + 1),
              if jes'.map (· i) = es_i ++ [e_i] then
                σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
              else 0
          else 0) =
      ∑ jas ∈ words (Fin n → A) t,
        if jas.map (· i) = as_i then
          ∑ jes ∈ words (Fin n → E) t,
            if jes.map (· i) = es_i then
              σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
            else 0
        else 0
    -- Move `∑ e_i : E` inside `∑ jas'` and apply `sum_words_succ` on both `words`:
    rw [Finset.sum_comm]
    -- Helper: `sum_words_succ` for `ℝ≥0∞` (proved by induction or `Finset.sum_image` + `sum_product`):
    have hwords_succA : ∀ F : List (Fin n → A) → ℝ≥0∞,
        ∑ w ∈ words (Fin n → A) (t + 1), F w =
          ∑ jas ∈ words (Fin n → A) t, ∑ ja : (Fin n → A), F (jas ++ [ja]) := by
      intro F
      rw [words, Finset.sum_image, Finset.sum_product]
      rintro ⟨u₁, x₁⟩ - ⟨u₂, x₂⟩ - h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      exact Prod.ext h1 h2
    have hwords_succE : ∀ F : List (Fin n → E) → ℝ≥0∞,
        ∑ w ∈ words (Fin n → E) (t + 1), F w =
          ∑ jes ∈ words (Fin n → E) t, ∑ je : (Fin n → E), F (jes ++ [je]) := by
      intro F
      rw [words, Finset.sum_image, Finset.sum_product]
      rintro ⟨u₁, x₁⟩ - ⟨u₂, x₂⟩ - h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      exact Prod.ext h1 h2
    rw [hwords_succA]
    refine Finset.sum_congr rfl fun jas hjas => ?_
    have hjas_len : jas.length = t := mem_words.1 hjas
    -- Split `(jas ++ [ja]).map (· i) = as_i ++ [a_i]` into `jas.map (· i) = as_i ∧ ja i = a_i`:
    have hmapA : ∀ ja : Fin n → A,
        ((jas ++ [ja]).map (· i) = as_i ++ [a_i]) ↔ (jas.map (· i) = as_i ∧ ja i = a_i) := by
      intro ja
      rw [List.map_append, List.map_singleton]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := List.append_inj' h rfl
        exact ⟨h1, by simpa using h2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hjas_eq : jas.map (· i) = as_i
    · rw [ite_eq_left hjas_eq]
      -- Simplify each `ja` summand:
      have hja_step : ∀ ja : Fin n → A,
          (∑ x : E,
            if (jas ++ [ja]).map (· i) = as_i ++ [a_i] then
              ∑ jes' ∈ words (Fin n → E) (t + 1),
                if jes'.map (· i) = es_i ++ [x] then
                  σ (jas ++ [ja]) jes' *
                    ∏ j ∈ Finset.univ.erase i,
                      π j ((jas ++ [ja]).map (· j)) (jes'.map (· j))
                else 0
            else 0) =
          if ja i = a_i then
            ∑ jes ∈ words (Fin n → E) t,
              if jes.map (· i) = es_i then
                σ jas jes *
                  ∏ j ∈ Finset.univ.erase i,
                    π j (jas.map (· j) ++ [ja j]) (jes.map (· j))
              else 0
          else 0 := by
        intro ja
        by_cases hjai : ja i = a_i
        · have hcondA : (jas ++ [ja]).map (· i) = as_i ++ [a_i] := (hmapA ja).2 ⟨hjas_eq, hjai⟩
          simp only [hcondA, hjai, ↓reduceIte, hwords_succE]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun jes hjes => ?_
          have hjes_len : jes.length = t := mem_words.1 hjes
          have hmapE : ∀ (je : Fin n → E) (x : E),
              ((jes ++ [je]).map (· i) = es_i ++ [x]) ↔ (jes.map (· i) = es_i ∧ je i = x) := by
            intro je x
            rw [List.map_append, List.map_singleton]
            constructor
            · intro h
              obtain ⟨h1, h2⟩ := List.append_inj' h rfl
              exact ⟨h1, by simpa using h2⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hjes_eq : jes.map (· i) = es_i
          · rw [ite_eq_left hjes_eq, Finset.sum_comm]
            have hje_sum : ∀ je : Fin n → E,
                (∑ x : E,
                  if (jes ++ [je]).map (· i) = es_i ++ [x] then
                    σ (jas ++ [ja]) (jes ++ [je]) *
                      ∏ j ∈ Finset.univ.erase i,
                        π j ((jas ++ [ja]).map (· j)) ((jes ++ [je]).map (· j))
                  else 0) =
                σ (jas ++ [ja]) (jes ++ [je]) *
                  ∏ j ∈ Finset.univ.erase i,
                    π j (jas.map (· j) ++ [ja j]) (jes.map (· j)) := by
              intro je
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (je i))]
              have h0 : ∀ x ∈ Finset.univ.erase (je i),
                  (if (jes ++ [je]).map (· i) = es_i ++ [x] then
                    σ (jas ++ [ja]) (jes ++ [je]) *
                      ∏ j ∈ Finset.univ.erase i,
                        π j ((jas ++ [ja]).map (· j)) ((jes ++ [je]).map (· j))
                  else 0) = 0 := by
                intro x hx
                have hne : ¬((jes ++ [je]).map (· i) = es_i ++ [x]) := by
                  rw [hmapE]; rintro ⟨_, heq⟩; exact (Finset.ne_of_mem_erase hx) heq.symm
                rw [ite_eq_right hne]
              rw [Finset.sum_eq_zero h0, add_zero,
                ite_eq_left ((hmapE je (je i)).2 ⟨hjes_eq, rfl⟩)]
              congr 1
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [List.map_append, List.map_singleton]
              exact (hπ j).percept_invariant (jas.map (· j)) (jes.map (· j))
                (by simp [hjas_len, hjes_len]) (ja j) (je j)
            simp only [hje_sum, ← Finset.sum_mul,
              hσ.chron_additive jas jes (hjas_len.trans hjes_len.symm) ja]
          · rw [ite_eq_right hjes_eq]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun je _ => ?_
            have hne : ¬((jes ++ [je]).map (· i) = es_i ++ [x]) := by
              rw [hmapE]; rintro ⟨hc, _⟩; exact hjes_eq hc
            rw [ite_eq_right hne]
        · rw [ite_eq_right hjai]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : ¬((jas ++ [ja]).map (· i) = as_i ++ [a_i]) := by
            rw [hmapA]; rintro ⟨_, hc⟩; exact hjai hc
          rw [ite_eq_right hne]
      simp only [hja_step]
      -- Pull `if ja i = a_i` inside `∑ jes` and factor `∑ ja` via `Fintype.prod_sum`:
      have hpush : ∀ ja : Fin n → A,
          (if ja i = a_i then
            ∑ jes ∈ words (Fin n → E) t,
              if jes.map (· i) = es_i then
                σ jas jes *
                  ∏ j ∈ Finset.univ.erase i,
                    π j (jas.map (· j) ++ [ja j]) (jes.map (· j))
              else 0
          else 0) =
          ∑ jes ∈ words (Fin n → E) t,
            if jes.map (· i) = es_i then
              σ jas jes *
                ((if ja i = a_i then 1 else 0) *
                  ∏ j ∈ Finset.univ.erase i,
                    π j (jas.map (· j) ++ [ja j]) (jes.map (· j)))
            else 0 := by
        intro ja
        by_cases hjai : ja i = a_i
        · simp [hjai]
        · simp [hjai]
      simp only [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jes hjes => ?_
      have hjes_len : jes.length = t := mem_words.1 hjes
      by_cases hjes_eq : jes.map (· i) = es_i
      · simp only [hjes_eq, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        let g : Fin n → A → ℝ≥0∞ := fun j x =>
          if j = i then (if x = a_i then 1 else 0)
          else π j (jas.map (· j) ++ [x]) (jes.map (· j))
        have hg_prod : ∀ ja : Fin n → A,
            (if ja i = a_i then 1 else 0) *
              (∏ j ∈ Finset.univ.erase i,
                π j (jas.map (· j) ++ [ja j]) (jes.map (· j))) =
            ∏ j : Fin n, g j (ja j) := by
          intro ja
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp [g]
          · refine Finset.prod_congr rfl fun j hj => ?_
            simp [g, Finset.ne_of_mem_erase hj]
        simp only [hg_prod, ← Fintype.prod_sum]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hgi : ∑ x : A, g i x = 1 := by simp [g]
        rw [hgi, one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte]
        exact (hπ j).action_additive (jas.map (· j)) (jes.map (· j)) (by simp [hjas_len, hjes_len])
      · simp [hjes_eq]
    · rw [ite_eq_right hjas_eq]
      refine Finset.sum_eq_zero fun ja _ => Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬((jas ++ [ja]).map (· i) = as_i ++ [a_i]) := by
        rw [hmapA]; rintro ⟨hc, _⟩; exact hjas_eq hc
      rw [ite_eq_right hne]

/-- **Coupled Trajectory Marginal Identity (`1609.05058` §3.1)**:
coupling player `i`'s subjective environment `subjEnv σ π i` with player `i`'s own policy `π i`
yields the exact `i`-th player marginal of the full multi-agent trajectory `dual σ (jointPolicy π)`. -/
theorem dual_subjEnv_eq_marginal {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    (σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞)
    (π : Fin n → List A → List E → ℝ≥0∞) (i : Fin n) (h_i : List (A × E)) :
    letI : DecidableEq (A × E) := Classical.decEq (A × E)
    letI : DecidableEq ((Fin n → A) × (Fin n → E)) := Classical.decEq ((Fin n → A) × (Fin n → E))
    dual (subjEnv σ π i) (π i) h_i =
      ∑ jh ∈ words ((Fin n → A) × (Fin n → E)) h_i.length,
        if jh.map (fun p => (p.1 i, p.2 i)) = h_i then
          dual σ (jointPolicy π) jh
        else 0 := by
  let : DecidableEq A := Classical.decEq A
  let : DecidableEq E := Classical.decEq E
  let : DecidableEq (A × E) := Classical.decEq (A × E)
  let : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
  let : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
  let : DecidableEq ((Fin n → A) × (Fin n → E)) := Classical.decEq ((Fin n → A) × (Fin n → E))
  have hzip_id : ∀ l : List ((Fin n → A) × (Fin n → E)),
      List.zip (l.map Prod.fst) (l.map Prod.snd) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  set as_i := h_i.map Prod.fst
  set es_i := h_i.map Prod.snd
  have hlen : as_i.length = es_i.length := by simp [as_i, es_i]
  have ht : as_i.length = h_i.length := by simp [as_i]
  have het : es_i.length = h_i.length := by simp [es_i]
  unfold dual subjEnv jointPolicy
  change π i as_i es_i *
      (if as_i.length = es_i.length then
        ∑ jas ∈ words (Fin n → A) as_i.length,
          if jas.map (· i) = as_i then
            ∑ jes ∈ words (Fin n → E) es_i.length,
              if jes.map (· i) = es_i then
                σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
              else 0
          else 0
      else 0) = _
  rw [ite_eq_left hlen, ht, het, Finset.mul_sum]
  have hpush_jas : ∀ jas ∈ words (Fin n → A) h_i.length,
      π i as_i es_i *
        (if jas.map (· i) = as_i then
          ∑ jes ∈ words (Fin n → E) h_i.length,
            if jes.map (· i) = es_i then
              σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
            else 0
        else 0) =
      ∑ jes ∈ words (Fin n → E) h_i.length,
        if jas.map (· i) = as_i ∧ jes.map (· i) = es_i then
          π i as_i es_i *
            (σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j)))
        else 0 := by
    intro jas _
    by_cases hjas_eq : jas.map (· i) = as_i
    · rw [ite_eq_left hjas_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jes _ => ?_
      by_cases hjes_eq : jes.map (· i) = es_i
      · simp [hjas_eq, hjes_eq]
      · simp [hjes_eq]
    · simp [hjas_eq]
  rw [Finset.sum_congr rfl hpush_jas, ← Finset.sum_product']
  -- Biject `(jas, jes) ∈ words t ×ˢ words t` with `jh = List.zip jas jes ∈ words t`:
  refine Finset.sum_bij (fun p _ => List.zip p.1 p.2)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rw [mem_words, List.length_zip, mem_words.1 h1, mem_words.1 h2, min_self])
    (fun p₁ hp₁ p₂ hp₂ heq => by
      obtain ⟨h1a, h1e⟩ := Finset.mem_product.1 hp₁
      obtain ⟨h2a, h2e⟩ := Finset.mem_product.1 hp₂
      have hl1 : p₁.1.length = p₁.2.length := (mem_words.1 h1a).trans (mem_words.1 h1e).symm
      have hl2 : p₂.1.length = p₂.2.length := (mem_words.1 h2a).trans (mem_words.1 h2e).symm
      have hfst : (List.zip p₁.1 p₁.2).map Prod.fst = (List.zip p₂.1 p₂.2).map Prod.fst :=
        congrArg (List.map Prod.fst) heq
      have hsnd : (List.zip p₁.1 p₁.2).map Prod.snd = (List.zip p₂.1 p₂.2).map Prod.snd :=
        congrArg (List.map Prod.snd) heq
      rw [List.map_fst_zip hl1.le, List.map_fst_zip hl2.le] at hfst
      rw [List.map_snd_zip hl1.ge, List.map_snd_zip hl2.ge] at hsnd
      exact Prod.ext hfst hsnd)
    (fun jh hjh => by
      refine ⟨(jh.map Prod.fst, jh.map Prod.snd), ?_, hzip_id jh⟩
      exact Finset.mem_product.2 ⟨mem_words.2 (by simp [mem_words.1 hjh]),
        mem_words.2 (by simp [mem_words.1 hjh])⟩)
    (fun ⟨jas, jes⟩ hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have hl : jas.length = jes.length := (mem_words.1 h1).trans (mem_words.1 h2).symm
      have hzfst : (List.zip jas jes).map Prod.fst = jas := List.map_fst_zip hl.le
      have hzsnd : (List.zip jas jes).map Prod.snd = jes := List.map_snd_zip hl.ge
      have hcond_iff : (List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i ↔
          (jas.map (· i) = as_i ∧ jes.map (· i) = es_i) := by
        constructor
        · intro heq
          have hf := congrArg (List.map Prod.fst) heq
          have hs := congrArg (List.map Prod.snd) heq
          simp only [List.map_map] at hf hs
          have hf' : (List.zip jas jes).map (Prod.fst ∘ fun p : (Fin n → A) × (Fin n → E) => (p.1 i, p.2 i)) =
              ((List.zip jas jes).map Prod.fst).map (· i) := by
            rw [List.map_map]; rfl
          have hs' : (List.zip jas jes).map (Prod.snd ∘ fun p : (Fin n → A) × (Fin n → E) => (p.1 i, p.2 i)) =
              ((List.zip jas jes).map Prod.snd).map (· i) := by
            rw [List.map_map]; rfl
          rw [hf', hzfst] at hf
          rw [hs', hzsnd] at hs
          exact ⟨hf, hs⟩
        · rintro ⟨ha_eq, he_eq⟩
          apply List.ext_getElem
          · simp [mem_words.1 h1, mem_words.1 h2]
          · intro k hk1 hk2
            have hk_jas : k < jas.length := by rw [mem_words.1 h1]; exact hk2
            have hk_jes : k < jes.length := by rw [mem_words.1 h2]; exact hk2
            have hka : jas[k] i = h_i[k].1 := by
              have := congrArg (fun l => l[k]?) ha_eq
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk_jas,
                List.getElem?_eq_getElem hk2, as_i, Option.map_some, Option.some.injEq] at this
              exact this
            have hke : jes[k] i = h_i[k].2 := by
              have := congrArg (fun l => l[k]?) he_eq
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk_jes,
                List.getElem?_eq_getElem hk2, es_i, Option.map_some, Option.some.injEq] at this
              exact this
            simp only [List.getElem_map, List.getElem_zip]
            exact Prod.ext hka hke
      by_cases hboth : jas.map (· i) = as_i ∧ jes.map (· i) = es_i
      · have hzip_eq : (List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i :=
          hcond_iff.2 hboth
        rw [ite_eq_left hboth, ite_eq_left hzip_eq, hzfst, hzsnd,
          ← hboth.1, ← hboth.2,
          ← Finset.mul_prod_erase Finset.univ (fun j => π j (jas.map (· j)) (jes.map (· j)))
            (Finset.mem_univ i)]
        ring
      · have hzip_ne : ¬((List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i) :=
          fun hc => hboth (hcond_iff.1 hc)
        rw [ite_eq_right hboth, ite_eq_right hzip_ne])

/-- Multi-agent `O`-completed chronological environment over `(Fin n → A, Fin n → E)` indexed via
`Fintype.equivFin` (`1609.05058` §3.2). -/
noncomputable def completedJointEnvFrom {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    List (Fin n → A) → List (Fin n → E) → List (Fin n → A) → List (Fin n → E) → ℝ≥0∞
  | _, _, [], [] => 1
  | preA, preE, ja :: jas, je :: jes =>
    ENNReal.ofReal
      (stickBreak
        (fun k => completedProb M
          (encode (preA.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
            preE.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
            (Fintype.equivFin (Fin n → A) ja).val, k)) O)
        (Fintype.equivFin (Fin n → E) je)) *
      completedJointEnvFrom M O (preA ++ [ja]) (preE ++ [je]) jas jes
  | _, _, _, _ => 0

noncomputable def completedJointEnv {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ)
    (jas : List (Fin n → A)) (jes : List (Fin n → E)) : ℝ≥0∞ :=
  completedJointEnvFrom M O [] [] jas jes

private theorem completedJointEnvFrom_length_ne {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    ∀ (preA : List (Fin n → A)) (preE : List (Fin n → E))
      (jas : List (Fin n → A)) (jes : List (Fin n → E)),
      jas.length ≠ jes.length → completedJointEnvFrom M O preA preE jas jes = 0
  | _, _, [], [] => fun h => absurd rfl h
  | _, _, [], _ :: _ => fun _ => rfl
  | _, _, _ :: _, [] => fun _ => rfl
  | preA, preE, ja :: jas, je :: jes => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [completedJointEnvFrom,
      completedJointEnvFrom_length_ne M O (preA ++ [ja]) (preE ++ [je]) jas jes (by omega)]

private theorem completedJointEnvFrom_append_singleton {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    ∀ (preA : List (Fin n → A)) (preE : List (Fin n → E))
      (jas : List (Fin n → A)) (jes : List (Fin n → E)),
      jas.length = jes.length → ∀ (ja : Fin n → A) (je : Fin n → E),
      completedJointEnvFrom M O preA preE (jas ++ [ja]) (jes ++ [je]) =
        completedJointEnvFrom M O preA preE jas jes *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode ((preA ++ jas).map (fun x => (Fintype.equivFin (Fin n → A) x).val),
                  (preE ++ jes).map (fun y => (Fintype.equivFin (Fin n → E) y).val),
                  (Fintype.equivFin (Fin n → A) ja).val, k)) O)
              (Fintype.equivFin (Fin n → E) je))
  | _, _, [], [], _, _, _ => by simp [completedJointEnvFrom]
  | preA, preE, ja₀ :: jas, je₀ :: jes, hlen, ja, je => by
    simp only [List.length_cons] at hlen
    have ih := completedJointEnvFrom_append_singleton M O (preA ++ [ja₀]) (preE ++ [je₀])
      jas jes (by omega) ja je
    simp only [List.cons_append, completedJointEnvFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isChronMeasure_completedJointEnv {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    IsChronMeasure (completedJointEnv (n := n) (A := A) (E := E) M O) where
  nil := rfl
  length_ne hlen := completedJointEnvFrom_length_ne M O [] [] _ _ hlen
  chron_additive jas jes hlen ja := by
    have happ : ∀ je : Fin n → E, completedJointEnv M O (jas ++ [ja]) (jes ++ [je]) =
        completedJointEnv M O jas jes *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (jas.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
                  jes.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
                  (Fintype.equivFin (Fin n → A) ja).val, k)) O)
              (Fintype.equivFin (Fin n → E) je)) := by
      intro je
      simpa [completedJointEnv] using
        completedJointEnvFrom_append_singleton M O [] [] jas jes hlen ja je
    simp only [happ, ← Finset.mul_sum]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (jas.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
          jes.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
          (Fintype.equivFin (Fin n → A) ja).val, k)) O
    have hsum1 : ∑ je : Fin n → E,
        ENNReal.ofReal (stickBreak f (Fintype.equivFin (Fin n → E) je)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => stickBreak_nonneg f _)]
      have hbij : ∑ je : Fin n → E, stickBreak f (Fintype.equivFin (Fin n → E) je) =
          ∑ k : Fin (Fintype.card (Fin n → E)), stickBreak f k :=
        Fintype.sum_equiv (Fintype.equivFin (Fin n → E)) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum1, mul_one]

/-- **Multi-Agent `O`-Reflective Grain-of-Truth Prior (`reflectiveGrainPrior`, `1609.05058` §3.2)**:
countable Bayesian mixture over all `(c_σ : Code)` and `(c_π : Fin n → Code)` (including partial /
non-halting machines completed by `completedProb`) of player `i`'s subjective environment
`subjEnv (completedJointEnv c_σ O) (fun j => completedPolicy (c_π j) O) i`. -/
noncomputable def reflectiveGrainPrior (n : ℕ) (A E : Type)
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) (as_i : List A) (es_i : List E) : ℝ≥0∞ :=
  ∑' m : ℕ,
    let codes := (decode (α := List ℕ) m).getD []
    let c_σ := ofNat Code (codes.getD 0 0)
    let c_π : Fin n → Code := fun j => ofNat Code (codes.getD (j.val + 1) 0)
    reflectiveWeight m *
      subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ O)
        (fun j => completedPolicy (c_π j) O) i as_i es_i

theorem isChronMeasure_reflectiveGrainPrior (n : ℕ) (A E : Type)
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) :
    IsChronMeasure (reflectiveGrainPrior n A E O i) where
  nil := by
    have hterm : ∀ m : ℕ,
        subjEnv
          (completedJointEnv (n := n) (A := A) (E := E)
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD 0 0)) O)
          (fun j => completedPolicy
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD (j.val + 1) 0)) O)
          i [] [] = 1 := fun m =>
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).nil
    simp only [reflectiveGrainPrior, hterm, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    have hterm : ∀ m : ℕ,
        subjEnv
          (completedJointEnv (n := n) (A := A) (E := E)
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD 0 0)) O)
          (fun j => completedPolicy
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD (j.val + 1) 0)) O)
          i _ _ = 0 := fun m =>
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).length_ne hlen
    simp only [reflectiveGrainPrior, hterm, mul_zero, tsum_zero]
  chron_additive as_i es_i hlen a_i := by
    simp only [reflectiveGrainPrior]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun m => ?_
    rw [← Finset.mul_sum,
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).chron_additive as_i es_i hlen a_i]

/-- **`n`-Player Reflective Grain-of-Truth Theorem (`1609.05058` Theorem 4)**:
for *every* `O`-completed multi-agent environment `completedJointEnv c_σ O` and *every* profile of
`O`-completed policies `fun j => completedPolicy (c_π j) O` (including `O`-reflective Bayesian /
Thompson agents that simulate one another), `reflectiveGrainPrior n A E O i` multiplicatively
dominates player `i`'s exact subjective environment with positive prior weight. -/
theorem grain_of_truth_in_reflectiveGrainPrior {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) (c_σ : Code) (c_π : Fin n → Code) :
    ChronDominates (reflectiveGrainPrior n A E O i)
      (subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ O)
        (fun j => completedPolicy (c_π j) O) i) := by
  let L : List ℕ := encode c_σ :: (List.finRange n).map (fun j => encode (c_π j))
  let m₀ : ℕ := encode L
  refine ⟨reflectiveWeight m₀, pow_ne_zero _ (by simp), by simp [reflectiveWeight],
    fun as_i es_i => ?_⟩
  have hle := le_tsum
    (fun m : ℕ =>
      let codes := (decode (α := List ℕ) m).getD []
      let c_σ' := ofNat Code (codes.getD 0 0)
      let c_π' : Fin n → Code := fun j => ofNat Code (codes.getD (j.val + 1) 0)
      reflectiveWeight m *
        subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ' O)
          (fun j => completedPolicy (c_π' j) O) i as_i es_i)
    m₀
  have hdec : (decode (α := List ℕ) m₀).getD [] = L := by simp [m₀]
  have hc0 : ofNat Code (L.getD 0 0) = c_σ := by simp [L, ofNat_encode]
  have hcj : ∀ j : Fin n, ofNat Code (L.getD (j.val + 1) 0) = c_π j := by
    intro j
    have hj_len : j.val < ((List.finRange n).map (fun k => encode (c_π k))).length := by
      simp [j.isLt]
    have hget : L.getD (j.val + 1) 0 = encode (c_π j) := by
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hj_len, List.getElem_map, List.getElem_finRange,
        Option.getD_some]
      exact congrArg (fun k => encode (c_π k)) (Fin.ext rfl)
    rw [hget, ofNat_encode]
  dsimp only at hle
  rw [hdec, hc0] at hle
  simpa only [reflectiveGrainPrior, hcj] using hle

/-! #### Simultaneous-Move Regret, Asymptotic `ε`-Nash, and Merging Along Play (`1609.05058` §4) -/

/-- A chronological environment `ν` is **simultaneous-move** when the step-`(t + 1)` percept
(the opponents' round-`(t + 1)` action profile) does not causally depend on player `i`'s
simultaneous round-`(t + 1)` action `a`. -/
def IsSimultaneousEnv {A E : Type*} (ν : List A → List E → ℝ≥0∞) : Prop :=
  ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ (a a' : A) (e : E), ν (as ++ [a]) (es ++ [e]) = ν (as ++ [a']) (es ++ [e])

theorem isSimultaneousEnv_opponentAsEnv {A₁ A₂ : Type*} [Fintype A₂]
    {π₂ : List A₂ → List A₁ → ℝ≥0∞}
    (hπ₂ : IsPolicy π₂) : IsSimultaneousEnv (opponentAsEnv π₂) := by
  intro as es hlen a a' e
  have h1 : (as ++ [a]).length = (es ++ [e]).length := by simp [hlen]
  have h2 : (as ++ [a']).length = (es ++ [e]).length := by simp [hlen]
  simp only [opponentAsEnv, h1, h2, ↓reduceIte]
  rw [hπ₂.percept_invariant es as hlen.symm e a, hπ₂.percept_invariant es as hlen.symm e a']

/-- Mixture of simultaneous-move opponent policies `completedPolicy (ofNat Code k) O` viewed as a
simultaneous-move Bayesian prior for Player 1. -/
noncomputable def reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁]
    (O : Query → ℝ) (as : List A₁) (es : List A₂) : ℝ≥0∞ :=
  ∑' k : ℕ, reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es

theorem isChronMeasure_reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) :
    IsChronMeasure (reflectiveOpponentPrior A₁ A₂ O) where
  nil := by
    simp only [reflectiveOpponentPrior,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy _ O)).nil, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    simp only [reflectiveOpponentPrior,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy _ O)).length_ne hlen,
      mul_zero, tsum_zero]
  chron_additive as es hlen a := by
    simp only [reflectiveOpponentPrior]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun k => ?_
    rw [← Finset.mul_sum,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy (ofNat Code k) O)).chron_additive
        as es hlen a]

theorem isSimultaneousEnv_reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) :
    IsSimultaneousEnv (reflectiveOpponentPrior A₁ A₂ O) := by
  intro as es hlen a a' e
  simp only [reflectiveOpponentPrior]
  refine tsum_congr fun k => ?_
  congr 1
  exact isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy (ofNat Code k) O).isPolicy
    as es hlen a a' e

theorem reflectiveOpponentPrior_dominates {A₁ A₂ : Type}
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) (M₂ : Code) :
    ChronDominates (reflectiveOpponentPrior A₁ A₂ O)
      (opponentAsEnv (completedPolicy M₂ O)) := by
  refine ⟨(2⁻¹ : ℝ≥0∞) ^ (encode M₂ + 1), pow_ne_zero _ (by simp), by simp, fun as es => ?_⟩
  have h := le_tsum
    (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
    (encode M₂)
  simpa [reflectiveOpponentPrior, reflectiveWeight, ofNat_encode] using h

/-- Predicted conditional probability of percept `e : E` after history `h : List (A × E)` under a
simultaneous-move chronological distribution `ν` (evaluated at a canonical action `a₀ : A`). -/
noncomputable def simStepCond {A E : Type} [Nonempty A]
    (ν : List A → List E → ℝ≥0∞) (h : List (A × E)) (e : E) : ℝ :=
  (ν (h.map Prod.fst ++ [Classical.arbitrary A]) (h.map Prod.snd ++ [e])).toReal /
    (ν (h.map Prod.fst) (h.map Prod.snd)).toReal

/-- Expected stage-game payoff of action `a' : A` against `ν`'s predicted opponent distribution at `h`. -/
noncomputable def stageExpectedPayoff {A E : Type} [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (ν : List A → List E → ℝ≥0∞) (h : List (A × E)) (a' : A) : ℝ :=
  ∑ e : E, simStepCond ν h e * u a' e

/-- A causal policy `π` is **stage-game Bayesian optimal** for `(u, ξ)` when at every history `h`
of positive `(dual ξ π)`-mass, `π`'s conditional action distribution achieves at least the stage
expected payoff of every pure action `a' : A` under `ξ`. -/
def IsStageBayesOptimal {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (ξ π : List A → List E → ℝ≥0∞) : Prop :=
  ∀ (h : List (A × E)), 0 < (dual ξ π h).toReal →
    ∀ a' : A,
      stageExpectedPayoff u ξ h a' ≤
        ∑ a : A,
          ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
            (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
          stageExpectedPayoff u ξ h a

/-- True stage-game regret of policy `π` against simultaneous-move environment `μ` at history `h`:
`max_{a' : A} U_μ(a', h) - E_{a ~ π(·|h)}[U_μ(a, h)]` on positive-`(dual μ π)` histories, `0` otherwise. -/
noncomputable def stageRegret {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (μ π : List A → List E → ℝ≥0∞) (h : List (A × E)) : ℝ :=
  if 0 < (dual μ π h).toReal then
    (Finset.univ.sup' Finset.univ_nonempty fun a' : A => stageExpectedPayoff u μ h a') -
      ∑ a : A,
        ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
        stageExpectedPayoff u μ h a
  else 0

theorem stageRegret_nonneg {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (μ : List A → List E → ℝ≥0∞) {π : List A → List E → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) (h : List (A × E)) :
    0 ≤ stageRegret u μ π h := by
  unfold stageRegret
  split_ifs with hpos
  · have hlen : (h.map Prod.fst).length = (h.map Prod.snd).length := by simp
    have hπ_pos : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal := by
      unfold dual at hpos
      rw [ENNReal.toReal_mul] at hpos
      by_contra hc
      have h0 : (π (h.map Prod.fst) (h.map Prod.snd)).toReal = 0 :=
        le_antisymm (not_lt.1 hc) ENNReal.toReal_nonneg
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hsum_w : ∑ a : A,
        (π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal = 1 := by
      rw [← Finset.sum_div,
        ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
        hπ.action_additive _ _ hlen, div_self hπ_pos.ne']
    set M := Finset.univ.sup' Finset.univ_nonempty fun a' : A => stageExpectedPayoff u μ h a'
    have hle : ∑ a : A,
        ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
        stageExpectedPayoff u μ h a ≤ M := by
      calc _ ≤ ∑ a : A,
            ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
              (π (h.map Prod.fst) (h.map Prod.snd)).toReal) * M :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun a' : A => stageExpectedPayoff u μ h a') (Finset.mem_univ a))
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = M := by rw [← Finset.sum_mul, hsum_w, one_mul]
    linarith
  · exact le_rfl

/-- **Exact Simultaneous-Move `ℓ¹` Factorization**: on any history `h` with `(dual μ π h).toReal > 0`
and `(dual ξ π h).toReal > 0`, the one-step coupled `blockL1Dist` equals `∑ e, |P_μ(e|h) - P_ξ(e|h)|`
because `∑ a, π(a|h) = 1` factors out cleanly. -/
theorem blockL1Dist_dual_simultaneous_eq {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ_sim : IsSimultaneousEnv μ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π)
    {h : List (A × E)}
    (hμ_pos : 0 < (dual μ π h).toReal) (hξ_pos : 0 < (dual ξ π h).toReal) :
    blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 =
      ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| := by
  set as := h.map Prod.fst
  set es := h.map Prod.snd
  have hlen : as.length = es.length := by simp [as, es]
  -- Extract positivity of `π as es`, `μ as es`, and `ξ as es`:
  have hπ_ne : (π as es).toReal ≠ 0 := by
    intro hc; unfold dual at hμ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hμ_pos
  have hμ_ne : (μ as es).toReal ≠ 0 := by
    intro hc; unfold dual at hμ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hμ_pos
  have hξ_ne : (ξ as es).toReal ≠ 0 := by
    intro hc; unfold dual at hξ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hξ_pos
  have hw_sum : ∑ a : A, (π (as ++ [a]) es).toReal / (π as es).toReal = 1 := by
    rw [← Finset.sum_div,
      ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
      hπ.action_additive as es hlen, div_self hπ_ne]
  -- Rewrite `words (A × E) 1` as `(a, e) ∈ A × E` via `Finset.sum_bij`:
  have hw1_sum :
      blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 =
      ∑ a : A, ∑ e : E,
        |condProb (fun x => (dual μ π x).toReal) h [(a, e)] -
          condProb (fun x => (dual ξ π x).toReal) h [(a, e)]| := by
    rw [blockL1Dist, ← Fintype.sum_prod_type
      (f := fun p : A × E =>
        |condProb (fun x => (dual μ π x).toReal) h [p] -
          condProb (fun x => (dual ξ π x).toReal) h [p]|)]
    symm
    refine Finset.sum_bij (fun (p : A × E) _ => [p])
      (fun p _ => by simp)
      (fun p₁ _ p₂ _ heq => by simpa using heq)
      (fun l hl => by
        rw [mem_words] at hl
        rcases l with _ | ⟨p, _ | _⟩
        · simp at hl
        · exact ⟨p, Finset.mem_univ p, rfl⟩
        · simp at hl)
      (fun _ _ => rfl)
  rw [hw1_sum]
  -- Show each `(a, e)` term factors as `(π(a|h)) * |simStepCond μ h e - simStepCond ξ h e|`:
  have hterm : ∀ (a : A) (e : E),
      |condProb (fun x => (dual μ π x).toReal) h [(a, e)] -
        condProb (fun x => (dual ξ π x).toReal) h [(a, e)]| =
      ((π (as ++ [a]) es).toReal / (π as es).toReal) *
        |simStepCond μ h e - simStepCond ξ h e| := by
    intro a e
    have hc_μ : condProb (fun x => (dual μ π x).toReal) h [(a, e)] =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) * simStepCond μ h e := by
      simp only [condProb, dual, List.map_append, List.map_singleton, simStepCond]
      change (π (as ++ [a]) (es ++ [e]) * μ (as ++ [a]) (es ++ [e])).toReal /
          (π as es * μ as es).toReal =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) *
          ((μ (as ++ [Classical.arbitrary A]) (es ++ [e])).toReal / (μ as es).toReal)
      rw [hπ.percept_invariant as es hlen a e,
        hμ_sim as es hlen a (Classical.arbitrary A) e,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      field_simp
    have hc_ξ : condProb (fun x => (dual ξ π x).toReal) h [(a, e)] =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) * simStepCond ξ h e := by
      simp only [condProb, dual, List.map_append, List.map_singleton, simStepCond]
      change (π (as ++ [a]) (es ++ [e]) * ξ (as ++ [a]) (es ++ [e])).toReal /
          (π as es * ξ as es).toReal =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) *
          ((ξ (as ++ [Classical.arbitrary A]) (es ++ [e])).toReal / (ξ as es).toReal)
      rw [hπ.percept_invariant as es hlen a e,
        hξ_sim as es hlen a (Classical.arbitrary A) e,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      field_simp
    rw [hc_μ, hc_ξ, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp only [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]

/-- **Kalai–Lehrer / Grain-of-Truth Cumulative Squared Regret Bound (`1609.05058` §§1, 4)**:
In any simultaneous-move repeated game with stage payoff `|u a e| ≤ B` (`0 ≤ B`), if player `i`'s
prior `ξ` dominates the true opponent environment `μ` (`c * μ ≤ ξ` with `0 < c`) and player `i`
plays a stage-game Bayesian best-response policy `π`, then across *every* horizon `T : ℕ`,
`∑_{t < T} E[stageRegret_t^2] ≤ 8 * B^2 * log (1 / c)`. -/
theorem kalai_lehrer_repeated_game_regret_le {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {u : A → E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu_bdd : ∀ a e, |u a e| ≤ B)
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hμ_sim : IsSimultaneousEnv μ)
    (hξ : IsChronSemimeasure ξ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π) (hopt : IsStageBayesOptimal u ξ π)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ as es, c * (μ as es).toReal ≤ (ξ as es).toReal)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 ≤
      8 * B ^ 2 * Real.log (1 / c) := by
  -- Coupled `IsSeqMeasure` and `IsSeqSemimeasure` on `List (A × E)`:
  have hdual_μ : IsSeqMeasure (fun h => (dual μ π h).toReal) := by
    have hm := isMeasure_dual hμ hπ
    refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [hm.nil], fun h => ?_⟩
    have hf : ∀ p : A × E, dual μ π (h ++ [p]) ≠ ⊤ :=
      fun p => hm.isSemimeasure.ne_top (h ++ [p])
    rw [← ENNReal.toReal_sum (fun p _ => hf p), hm.additive h]
  have hdual_ξ : IsSeqSemimeasure (fun h => (dual ξ π h).toReal) := by
    have hs := isSemimeasure_dual hξ hπ.isPolicy
    refine ⟨fun _ => ENNReal.toReal_nonneg, ?_, fun h => ?_⟩
    · exact ENNReal.toReal_mono ENNReal.one_ne_top hs.nil_le |>.trans_eq ENNReal.toReal_one
    · have hf : ∀ p : A × E, dual ξ π (h ++ [p]) ≠ ⊤ := fun p => hs.ne_top (h ++ [p])
      rw [← ENNReal.toReal_sum (fun p _ => hf p)]
      exact ENNReal.toReal_mono (hs.ne_top h) (hs.superadditive h Finset.univ)
  have hdom_dual : ∀ h : List (A × E),
      c * (dual μ π h).toReal ≤ (dual ξ π h).toReal := by
    intro h
    simp only [dual, ENNReal.toReal_mul]
    calc c * ((π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (μ (h.map Prod.fst) (h.map Prod.snd)).toReal)
        = (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (c * (μ (h.map Prod.fst) (h.map Prod.snd)).toReal) := by ring
      _ ≤ (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (ξ (h.map Prod.fst) (h.map Prod.snd)).toReal :=
          mul_le_mul_of_nonneg_left (hdom _ _) ENNReal.toReal_nonneg
  -- Pointwise bound: `stageRegret h ≤ 2 * B * blockL1Dist ... h 1`:
  have hreg_le : ∀ h : List (A × E),
      stageRegret u μ π h ≤
        2 * B * blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 := by
    intro h
    by_cases hpos : 0 < (dual μ π h).toReal
    · have hξ_pos : 0 < (dual ξ π h).toReal := (mul_pos hc hpos).trans_le (hdom_dual h)
      have hl1_eq := blockL1Dist_dual_simultaneous_eq hμ_sim hξ_sim hπ hpos hξ_pos
      rw [hl1_eq]
      set L1 := ∑ e : E, |simStepCond μ h e - simStepCond ξ h e|
      -- Payoff sensitivity bound `|U_μ(a', h) - U_ξ(a', h)| ≤ B * L1`:
      have hpay_diff : ∀ a' : A,
          |stageExpectedPayoff u μ h a' - stageExpectedPayoff u ξ h a'| ≤ B * L1 := by
        intro a'
        simp only [stageExpectedPayoff, ← Finset.sum_sub_distrib, ← sub_mul]
        calc |∑ e : E, (simStepCond μ h e - simStepCond ξ h e) * u a' e|
            ≤ ∑ e : E, |(simStepCond μ h e - simStepCond ξ h e) * u a' e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| * |u a' e| := by
              refine Finset.sum_congr rfl fun e _ => abs_mul _ _
          _ ≤ ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| * B :=
              Finset.sum_le_sum fun e _ =>
                mul_le_mul_of_nonneg_left (hu_bdd a' e) (abs_nonneg _)
          _ = B * L1 := by rw [← Finset.sum_mul, mul_comm]
      -- Probability weights `w a := π(a|h)` are nonneg and sum to `1`:
      set as := h.map Prod.fst
      set es := h.map Prod.snd
      have hlen : as.length = es.length := by simp [as, es]
      have hπ_ne : (π as es).toReal ≠ 0 := by
        intro hc'; unfold dual at hpos; simp [as, es, ENNReal.toReal_mul, hc'] at hpos
      let w : A → ℝ := fun a => (π (as ++ [a]) es).toReal / (π as es).toReal
      have hw_nn : ∀ a, 0 ≤ w a := fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hw_sum : ∑ a : A, w a = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div,
          ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
          hπ.action_additive as es hlen, div_self hπ_ne]
      have hpol_diff :
          ∑ a : A, w a * stageExpectedPayoff u ξ h a -
            ∑ a : A, w a * stageExpectedPayoff u μ h a ≤ B * L1 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ a : A, (w a * stageExpectedPayoff u ξ h a - w a * stageExpectedPayoff u μ h a)
            = ∑ a : A, w a * (stageExpectedPayoff u ξ h a - stageExpectedPayoff u μ h a) := by
              refine Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm
          _ ≤ ∑ a : A, w a * (B * L1) :=
              Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left
                  (by linarith [(neg_le_abs _).trans (hpay_diff a)])
                  (hw_nn a)
          _ = B * L1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
      unfold stageRegret
      rw [ite_eq_left hpos]
      rw [sub_le_iff_le_add']
      refine Finset.sup'_le _ _ fun a' _ => ?_
      have h1 : stageExpectedPayoff u μ h a' ≤ stageExpectedPayoff u ξ h a' + B * L1 := by
        have := (le_abs_self _).trans (hpay_diff a')
        linarith
      have h2 : stageExpectedPayoff u ξ h a' ≤ ∑ a : A, w a * stageExpectedPayoff u ξ h a :=
        hopt h hξ_pos a'
      change stageExpectedPayoff u μ h a' ≤
        (∑ a : A, w a * stageExpectedPayoff u μ h a) + 2 * B * L1
      linarith
    · unfold stageRegret
      rw [ite_eq_right hpos]
      exact mul_nonneg (mul_nonneg zero_le_two hB0)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- Square and sum across `t < T` using `sum_expectedSqBlockDist_le` with `k = 1`:
  have hsq_step : ∀ t : ℕ,
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 ≤
      4 * B ^ 2 * expectedSqBlockDist
        (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 := by
    intro t
    rw [expectedSqBlockDist, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have hsq : stageRegret u μ π h ^ 2 ≤
        (2 * B * blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1) ^ 2 :=
      pow_le_pow_left₀ (stageRegret_nonneg u μ hπ h) (hreg_le h) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (ENNReal.toReal_nonneg (a := dual μ π h))
    linarith [show (dual μ π h).toReal *
        (2 * B * blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1) ^ 2 =
      4 * B ^ 2 * ((dual μ π h).toReal *
        blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1 ^ 2) by ring]
  have hpinsker := sum_expectedSqBlockDist_le hdual_μ hdual_ξ hc hdom_dual T 1
  calc ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2
      ≤ ∑ t ∈ Finset.range T,
          4 * B ^ 2 * expectedSqBlockDist
            (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 :=
        Finset.sum_le_sum fun t _ => hsq_step t
    _ = 4 * B ^ 2 * ∑ t ∈ Finset.range T,
          expectedSqBlockDist
            (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * B ^ 2 * (2 * (1 : ℕ) * Real.log (1 / c)) :=
        mul_le_mul_of_nonneg_left hpinsker (by positivity)
    _ = 8 * B ^ 2 * Real.log (1 / c) := by push_cast; ring

/-- **Finite `ε`-Best-Response Violation Bound Across All Horizons (`1609.05058` Theorem 1)**:
for any `ε > 0`, the expected number of rounds `t < T` at which `stageRegret u μ π h > ε` is
uniformly bounded by `(8 * B^2 * log (1 / c)) / ε^2` for all `T : ℕ`. -/
theorem sum_prob_not_epsBestResponse_le {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {u : A → E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu_bdd : ∀ a e, |u a e| ≤ B)
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hμ_sim : IsSimultaneousEnv μ)
    (hξ : IsChronSemimeasure ξ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π) (hopt : IsStageBayesOptimal u ξ π)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ as es, c * (μ as es).toReal ≤ (ξ as es).toReal)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
        (dual μ π h).toReal ≤
      (8 * B ^ 2 * Real.log (1 / c)) / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ hε2]
  have hmarkov : ∀ t : ℕ,
      (∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
        (dual μ π h).toReal) * ε ^ 2 ≤
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 := by
    intro t
    rw [Finset.sum_mul]
    calc ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
          (dual μ π h).toReal * ε ^ 2
        ≤ ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
            (dual μ π h).toReal * stageRegret u μ π h ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hgt : ε < stageRegret u μ π h := (Finset.mem_filter.1 hh).2
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hgt.le 2) ENNReal.toReal_nonneg
      _ ≤ ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  calc (∑ t ∈ Finset.range T,
        ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
          (dual μ π h).toReal) * ε ^ 2
      = ∑ t ∈ Finset.range T,
          (∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
            (dual μ π h).toReal) * ε ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ t ∈ Finset.range T,
          ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 :=
        Finset.sum_le_sum fun t _ => hmarkov t
    _ ≤ 8 * B ^ 2 * Real.log (1 / c) :=
        kalai_lehrer_repeated_game_regret_le hB0 hu_bdd hμ hμ_sim hξ hξ_sim hπ hopt hc hdom T

/-- **Mutual Reflective Grain-of-Truth & Simultaneous Regret Convergence (`1609.05058` Theorems 1 & 4)**:
When two `O`-reflective agents `(M₁, M₂ : Code)` interact in any repeated simultaneous-move game
`(u₁, u₂)` with bounded payoffs `≤ B` by playing stage-game Bayesian best responses under
`reflectiveOpponentPrior`, *both* agents assign positive prior weight to each other's exact
reflective policies and achieve simultaneously bounded cumulative squared regret across all time `T`. -/
theorem reflective_grain_of_truth {A₁ A₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    (O : Query → ℝ) (M₁ M₂ : Code)
    {u₁ : A₁ → A₂ → ℝ} {u₂ : A₂ → A₁ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hu₁ : ∀ a₁ a₂, |u₁ a₁ a₂| ≤ B) (hu₂ : ∀ a₂ a₁, |u₂ a₂ a₁| ≤ B)
    (hopt₁ : IsStageBayesOptimal u₁ (reflectiveOpponentPrior A₁ A₂ O) (completedPolicy M₁ O))
    (hopt₂ : IsStageBayesOptimal u₂ (reflectiveOpponentPrior A₂ A₁ O) (completedPolicy M₂ O)) :
    let π₁ := completedPolicy (A := A₁) (E := A₂) M₁ O
    let π₂ := completedPolicy (A := A₂) (E := A₁) M₂ O
    let ξ₁ := reflectiveOpponentPrior A₁ A₂ O
    let ξ₂ := reflectiveOpponentPrior A₂ A₁ O
    ChronDominates ξ₁ (opponentAsEnv π₂) ∧
    ChronDominates ξ₂ (opponentAsEnv π₁) ∧
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A₁ × A₂) t,
          (dual (opponentAsEnv π₂) π₁ h).toReal * stageRegret u₁ (opponentAsEnv π₂) π₁ h ^ 2 ≤
        8 * B ^ 2 * ((encode M₂ + 1 : ℝ) * Real.log 2)) ∧
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A₂ × A₁) t,
          (dual (opponentAsEnv π₁) π₂ h).toReal * stageRegret u₂ (opponentAsEnv π₁) π₂ h ^ 2 ≤
        8 * B ^ 2 * ((encode M₁ + 1 : ℝ) * Real.log 2)) := by
  intro π₁ π₂ ξ₁ ξ₂
  refine ⟨reflectiveOpponentPrior_dominates O M₂, reflectiveOpponentPrior_dominates O M₁,
    fun T => ?_, fun T => ?_⟩
  · have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M₂ + 1) := by positivity
    have hdom : ∀ as es,
        (2⁻¹ : ℝ) ^ (encode M₂ + 1) * (opponentAsEnv π₂ as es).toReal ≤ (ξ₁ as es).toReal := by
      intro as es
      have hle := le_tsum
        (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
        (encode M₂)
      have hne : ξ₁ as es ≠ ⊤ :=
        (isChronMeasure_reflectiveOpponentPrior A₁ A₂ O).isChronSemimeasure.ne_top as es
      have hr := ENNReal.toReal_mono hne hle
      simpa [reflectiveWeight, ofNat_encode, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, π₂] using hr
    have hkl := kalai_lehrer_repeated_game_regret_le hB0 hu₁
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy M₂ O))
      (isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy M₂ O).isPolicy)
      (isChronMeasure_reflectiveOpponentPrior A₁ A₂ O).isChronSemimeasure
      (isSimultaneousEnv_reflectiveOpponentPrior A₁ A₂ O)
      (isPolicyMeasure_completedPolicy M₁ O) hopt₁ hc hdom T
    rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at hkl
  · have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M₁ + 1) := by positivity
    have hdom : ∀ as es,
        (2⁻¹ : ℝ) ^ (encode M₁ + 1) * (opponentAsEnv π₁ as es).toReal ≤ (ξ₂ as es).toReal := by
      intro as es
      have hle := le_tsum
        (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
        (encode M₁)
      have hne : ξ₂ as es ≠ ⊤ :=
        (isChronMeasure_reflectiveOpponentPrior A₂ A₁ O).isChronSemimeasure.ne_top as es
      have hr := ENNReal.toReal_mono hne hle
      simpa [reflectiveWeight, ofNat_encode, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, π₁] using hr
    have hkl := kalai_lehrer_repeated_game_regret_le hB0 hu₂
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy M₁ O))
      (isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy M₁ O).isPolicy)
      (isChronMeasure_reflectiveOpponentPrior A₂ A₁ O).isChronSemimeasure
      (isSimultaneousEnv_reflectiveOpponentPrior A₂ A₁ O)
      (isPolicyMeasure_completedPolicy M₂ O) hopt₂ hc hdom T
    rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at hkl

/-- **Almost-Sure Multi-Step Merging Along Play in Reflective Multi-Agent Interaction
(`1609.05058` §3–4)**:
In any binary-alphabet `n`-player `O`-reflective game `(c_σ, c_π)`, along
`seqMeasure (dualSeq (subjEnv ...) (π i))`-almost every infinite interaction trajectory `z : Tape`,
the coupled multi-step predictions of `dualSeq (reflectiveGrainPrior n Bool Bool O i) (π i)` merge
uniformly over all horizons `k` with the true interaction trajectory. -/
theorem ae_mergesAlong_reflective_game {n : ℕ} (O : Query → ℝ) (i : Fin n)
    (c_σ : Code) (c_π : Fin n → Code) :
    let μ_i := subjEnv (completedJointEnv (n := n) (A := Bool) (E := Bool) c_σ O)
      (fun j => completedPolicy (c_π j) O) i
    let ξ_i := reflectiveGrainPrior n Bool Bool O i
    let π_i := completedPolicy (A := Bool) (E := Bool) (c_π i) O
    ∀ᵐ z ∂seqMeasure (dualSeq μ_i π_i),
      MergesAlong (fun x => (dualSeq ξ_i π_i x).toReal)
        (prefixMass (seqMeasure (dualSeq μ_i π_i))) z := by
  intro μ_i ξ_i π_i
  have hμ_i : IsChronMeasure μ_i :=
    isChronMeasure_subjEnv (isChronMeasure_completedJointEnv c_σ O)
      (fun j => isPolicyMeasure_completedPolicy (c_π j) O) i
  have hξ_i : IsChronMeasure ξ_i := isChronMeasure_reflectiveGrainPrior n Bool Bool O i
  have hπ_i : IsPolicyMeasure π_i := isPolicyMeasure_completedPolicy (c_π i) O
  have hm_true : IsMeasure (dualSeq μ_i π_i) := isMeasure_dualSeq hμ_i hπ_i
  have hm_pred : IsMeasure (dualSeq ξ_i π_i) := isMeasure_dualSeq hξ_i hπ_i
  set P := seqMeasure (dualSeq μ_i π_i)
  have hadd_true : ∀ x, dualSeq μ_i π_i (x ++ [false]) + dualSeq μ_i π_i (x ++ [true]) =
      dualSeq μ_i π_i x := fun x => by
    have h := hm_true.additive x
    rwa [Fintype.sum_bool, add_comm] at h
  have : IsProbabilityMeasure P := isProbabilityMeasure_seqMeasure hm_true.nil
  have hν_bit : IsBitSemimeasure (fun x => (dualSeq ξ_i π_i x).toReal) := by
    refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [hm_pred.nil], fun x => ?_⟩
    have h := hm_pred.additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, dualSeq ξ_i π_i y ≠ ⊤ := hm_pred.isSemimeasure.ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]
  obtain ⟨c_enn, hc0, hctop, hdom_enn⟩ :=
    grain_of_truth_in_reflectiveGrainPrior (A := Bool) (E := Bool) O i c_σ c_π
  have hc_pos : 0 < c_enn.toReal := ENNReal.toReal_pos hc0 hctop
  have hdom_real : ∀ x : List Bool,
      c_enn.toReal * prefixMass P x ≤ (dualSeq ξ_i π_i x).toReal := by
    intro x
    have hP : prefixMass P x = (dualSeq μ_i π_i x).toReal := by
      rw [prefixMass_eq, measureReal_def,
        seqMeasure_cyl (hm_true.isSemimeasure.ne_top []) hadd_true x]
    rw [hP]
    have hle_enn : c_enn * dualSeq μ_i π_i x ≤ dualSeq ξ_i π_i x := by
      simp only [dualSeq]
      calc c_enn * (π_i (splitAlt x).1 (splitAlt x).2 *
              μ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2)
          = π_i (splitAlt x).1 (splitAlt x).2 *
              (c_enn * μ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2) := by ring
        _ ≤ π_i (splitAlt x).1 (splitAlt x).2 *
              ξ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2 :=
            mul_le_mul_right (hdom_enn _ _) _
    have hr := ENNReal.toReal_mono (hm_pred.isSemimeasure.ne_top x) hle_enn
    simpa [ENNReal.toReal_mul] using hr
  exact ae_mergesAlong hν_bit hc_pos hdom_real

end ReflectiveGamesAndGrainOfTruth

end SOA.Agency

/-! ## Axiom Verification on Headline Results -/

#print axioms SOA.Agency.odd_card_panchromatic_kuhnSimplex
#print axioms SOA.Agency.exists_fixedPoint_iccCube
#print axioms SOA.Agency.exists_fixedPoint_pi_icc
#print axioms SOA.Agency.no_deterministic_reflective_oracle
#print axioms SOA.Agency.reflective_liar_eq_half
#print axioms SOA.Agency.exists_reflectiveOracleOn_extending
#print axioms SOA.Agency.exists_reflectiveOracle
#print axioms SOA.Agency.isMeasure_reflectiveM
#print axioms SOA.Agency.reflectiveM_dominates_semimeasure
#print axioms SOA.Agency.reflectiveM_dominates_embedded_liar
#print axioms SOA.Agency.sum_expectedSqError_reflectiveM_le
#print axioms SOA.Agency.sum_expectedSqBlockDist_reflectiveM_le
#print axioms SOA.Agency.ae_mergesAlong_reflectiveM
#print axioms SOA.Agency.sum_expectedSqIntervalDist_le
#print axioms SOA.Agency.no_computable_matching_pennies_best_responder
#print axioms SOA.Agency.no_computable_symmetric_grain_of_truth
#print axioms SOA.Agency.no_deterministic_repeated_matching_pennies_equilibrium
#print axioms SOA.Agency.exists_nashEquilibrium
#print axioms SOA.Agency.reflective_cdt_optimal
#print axioms SOA.Agency.reflective_agents_play_nash
#print axioms SOA.Agency.exists_reflective_nash
#print axioms SOA.Agency.reflective_matching_pennies_eq_half
#print axioms SOA.Agency.grain_of_truth_in_reflectiveM
#print axioms SOA.Agency.isChronMeasure_subjEnv
#print axioms SOA.Agency.dual_subjEnv_eq_marginal
#print axioms SOA.Agency.grain_of_truth_in_reflectiveGrainPrior
#print axioms SOA.Agency.kalai_lehrer_repeated_game_regret_le
#print axioms SOA.Agency.sum_prob_not_epsBestResponse_le
#print axioms SOA.Agency.reflective_grain_of_truth
#print axioms SOA.Agency.ae_mergesAlong_reflective_game



