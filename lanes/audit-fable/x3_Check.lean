import SOA.Solomonoff.Search.Levin
import SOA.Selection.CosmologicalSelection

open Finset

namespace SOA.Solomonoff.Search
variable {P : Type*} {S : ProgramSpace P}

theorem twoStage_lt_direct' (hS : Full S) {W Θ ΘW : Task P} (hW : kt S W ≠ ⊤)
    (hΘW : kt S ΘW ≠ ⊤) (hΘ : kt S Θ ≠ ⊤) (h₁ : kt S W + 4 ≤ kt S Θ)
    (h₂ : kt S ΘW + 4 ≤ kt S Θ) :
    searchCost S W + searchCost S ΘW < searchCostLB S Θ := by
  set a := (kt S W).toNat
  set b := (kt S ΘW).toNat
  set c := (kt S Θ).toNat
  have hc : max a b + 4 ≤ c := by
    have e₁ := h₁
    have e₂ := h₂
    rw [← ENat.natCast_toNat hW, ← ENat.natCast_toNat hΘ] at e₁
    rw [← ENat.natCast_toNat hΘW, ← ENat.natCast_toNat hΘ] at e₂
    have f₁ : a + 4 ≤ c := by exact_mod_cast e₁
    have f₂ : b + 4 ≤ c := by exact_mod_cast e₂
    omega
  have ha : searchCost S W < 2 ^ (max a b + 1) :=
    (costBefore_lt S (a + 1)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : searchCost S ΘW < 2 ^ (max a b + 1) :=
    (costBefore_lt S (b + 1)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hl : 2 ^ (max a b + 2) ≤ searchCostLB S Θ :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (le_costBefore hS (by omega))
  have : 2 ^ (max a b + 1) + 2 ^ (max a b + 1) = 2 ^ (max a b + 2) := by
    rw [pow_succ 2 (max a b + 1)]; omega
  omega

/-- The margin 4 cannot be lowered to 3 by this argument? Check a concrete instance instead:
non-vacuity on `gamma`. -/
theorem gammaLen_one : gammaLen 1 = 3 := by
  have : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
  simp [gammaLen, this]

theorem gammaLen_zero : gammaLen 0 = 1 := by simp [gammaLen]

theorem kt_fast : kt gamma Example.fast = 3 := by
  refine le_antisymm ?_ ?_
  · have := kt_le (S := gamma) (show Example.fast.ok 1 1 from ⟨rfl, le_rfl⟩)
    have e : gamma.len 1 + Nat.clog 2 1 = 3 := by
      show gammaLen 1 + _ = 3; rw [gammaLen_one]; simp
    rw [e] at this; exact_mod_cast this
  · exact le_kt fun q b h => by
      obtain ⟨rfl, hb⟩ := h
      show 3 ≤ gammaLen 1 + _
      rw [gammaLen_one]; omega

theorem kt_slow : kt gamma Example.slow = 11 := by
  refine le_antisymm ?_ ?_
  · have := kt_le (S := gamma) (show Example.slow.ok 0 (2 ^ 10) from ⟨rfl, le_rfl⟩)
    have e : gamma.len 0 + Nat.clog 2 (2 ^ 10) = 11 := by
      show gammaLen 0 + _ = 11; rw [gammaLen_zero, Nat.clog_pow 2 _ (by norm_num)]
    rw [e] at this; exact_mod_cast this
  · exact le_kt fun q b h => by
      obtain ⟨rfl, hb⟩ := h
      have := Nat.clog_mono_right 2 hb
      rw [Nat.clog_pow 2 _ (by norm_num)] at this
      show 11 ≤ gammaLen 0 + _
      rw [gammaLen_zero]; omega

theorem twoStage_instance :
    searchCost gamma Example.fast + searchCost gamma Example.fast < searchCostLB gamma Example.slow :=
  twoStage_lt_direct gamma_full (by simp [kt_fast]) (by simp [kt_fast]) (by simp [kt_slow])
    (by rw [kt_fast, kt_slow]; decide) (by rw [kt_fast, kt_slow]; decide)

end SOA.Solomonoff.Search

open scoped ENNReal
namespace SOA.Selection
open SOA.Stream
variable {T : Type*} [Fintype T] {N : T → ℝ≥0∞} {m₀ : T → ℝ≥0∞}

theorem ssa_observerModel_noMutation [DecidableEq T] (hm : ∀ t, m₀ t ≠ ⊤) (hN : ∀ t, N t ≠ ⊤)
    (n : ℕ) (h0 : ∑ t, m₀ t * N t ^ n ≠ 0) (o : T → ℕ) (hp) :
    (observerModel (law (gen N (fun s t => if s = t then 1 else 0) m₀ n)) hp o).ssa {()} () =
      tilt m₀ fun t => N t ^ n * (if o t = 0 then 0 else 1) := by
  rw [ssa_observerModel, law_gen_noMutation, tilt_tilt _ _ _ h0]
  exact ENNReal.sum_ne_top.2 fun t _ => ENNReal.mul_ne_top (hm t) (ENNReal.pow_ne_top (hN t))

end SOA.Selection

#print axioms SOA.Solomonoff.Search.twoStage_lt_direct'
#print axioms SOA.Solomonoff.Search.twoStage_instance
#print axioms SOA.Selection.ssa_observerModel_noMutation
