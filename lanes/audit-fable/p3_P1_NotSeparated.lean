import SOA.Problems.SailorValidation

/-!
Audit check P1. What `SailorValidation` separates is "marked pair" from "unmarked crowd member",
not Beauty from the Sailor's Child.

1. `markedSailor`: two children with disjoint, unrelated experiences (no cheap map between the
   lives is used) whose lives both start with a symbol below 2 ("child of this sailor / told the
   story"); a bystander does not. The module's own theorems give it the SAME constants `c₁ c₂`
   as `earlyBeauty`.
2. `beautyCrowd`: early-label Beauty whose possible copy is in one of `m+1` rooms occupied by
   people with the same experiences. The module's crowd theorem applies verbatim.
3. Reversal: by the module's own `exists_crowd_cred_lt_cred`, some crowd Beauty has strictly
   LESS credence in heads than the marked Sailor's child.
4. With no bystanders (the problem as stated), the crowd bound is `1`.
-/

open scoped ENNReal
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Problems SOA.Problems.SailorValidation

namespace AuditP3

/-- Amsterdam child: `[0, 5, 7|8]`. Boston child: `[1, 60, 61, 62]` (different length, different
symbols, independent of `ω`). Bystander: `[9, 5, 7|8]` (shares A's experiences!). -/
noncomputable def markedSailor : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Unit
  subject ω s := match s with
    | .A => [0, 5, if ω then 7 else 8]
    | .B => [1, 60, 61, 62]
  other ω _ := [9, 5, if ω then 7 else 8]

theorem markedSailor_exclusive : markedSailor.Exclusive [0, 5] := by
  intro ω; simp [markedSailor]

theorem markedSailor_possible : markedSailor.Possible [0, 5] :=
  ⟨true, by simp [markedSailor], by simp [markedSailor]⟩

/-- Same `c₁`, same `c₂`: the module's Beauty interval holds for this Sailor's child. -/
theorem markedSailor_same_interval {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ,
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ earlyBeauty.cred (testWeight U) [0, 2] ∧
        earlyBeauty.cred (testWeight U) [0, 2] ≤ (2 + 2⁻¹ ^ c₂)⁻¹) ∧
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ markedSailor.cred (testWeight U) [0, 5] ∧
        markedSailor.cred (testWeight U) [0, 5] ≤ (2 + 2⁻¹ ^ c₂)⁻¹) := by
  obtain ⟨c₁, h₁⟩ := exists_inv_le_cred_of_subjectClass hU (computable_headI_lt 2)
  obtain ⟨c₂, h₂⟩ := exists_cred_le_of_label hU (computable_headI_lt 1)
  refine ⟨c₁, c₂, ⟨h₁ _ _ earlyBeauty_exclusive earlyBeauty_possible ?_ ?_,
    h₂ _ _ earlyBeauty_exclusive ?_ ?_⟩,
    ⟨h₁ _ _ markedSailor_exclusive markedSailor_possible ?_ ?_,
    h₂ _ _ markedSailor_exclusive ?_ ?_⟩⟩
  · intro ω s; cases s <;> simp [earlyBeauty]
  · intro ω i; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]
  · intro ω s; cases s <;> simp [markedSailor]
  · intro ω i; simp [markedSailor]
  · intro ω; simp [markedSailor]
  · intro ω; simp [markedSailor]

/-- Early-label Beauty in a crowd: copy `A` is `[0, 2, 3|4]`, the possible copy is one of the
`m+1` occupants of rooms `1 … m+1`, all with the identical validating experiences. The map
`h_A ↦ h_B` is "replace the first symbol": Armstrong's §1.8 condition 4 holds for every `j`. -/
noncomputable abbrev beautyCrowd (m : ℕ) (j : Fin (m + 1)) : Scenario ℕ :=
  crowdScenario (Ω := Bool) (fun _ => 2⁻¹) sum_bool_inv_two
    (fun ω => [0, 2, if ω then 3 else 4]) (fun ω i => [(i : ℕ) + 1, 2, if ω then 3 else 4]) j

theorem beautyCrowd_exclusive (m : ℕ) (ω : Bool) (i : Fin (m + 1)) :
    ¬[0, 2] <+: [(i : ℕ) + 1, 2, if ω then 3 else 4] := by
  simp

/-- The "Sailor" theorem holds verbatim for Beauty. -/
theorem beautyCrowd_cred (U : MonoMachine Code) (m : ℕ) :
    ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] ≤ (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ :=
  exists_crowd_cred_le (μ := fun _ : Bool => 2⁻¹) (hμ := sum_bool_inv_two)
    (a := fun ω => [0, 2, if ω then 3 else 4]) U (h := [0, 2])
    (pool := fun ω (i : Fin (m + 1)) => [(i : ℕ) + 1, 2, if ω then 3 else 4])
    (fun ω i => beautyCrowd_exclusive m ω i)

/-- **Reversal.** The module's separation theorem, with the roles exchanged: some crowd Beauty
has strictly less credence in heads than the (marked) Sailor's child. -/
theorem beautyCrowd_cred_lt_markedSailor_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c : ℕ, ∀ m : ℕ, 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
      ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] <
        markedSailor.cred (testWeight U) [0, 5] := by
  obtain ⟨c, hc⟩ := exists_crowd_cred_lt_cred hU (computable_headI_lt 2)
  refine ⟨c, fun m hm => hc markedSailor [0, 5] markedSailor_exclusive markedSailor_possible ?_ ?_
    _ _ m _ _ [0, 2] (fun ω i => beautyCrowd_exclusive m ω i) hm⟩
  · intro ω s; cases s <;> simp [markedSailor]
  · intro ω i; simp [markedSailor]

/-- With no bystanders the crowd bound is `1`; with one it is `1/2` (already `cred_le_half`). -/
example : (3 - 2 * (((0 + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
  have : (3 : ℝ≥0∞) - 2 = 1 := by
    rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num]; exact ENNReal.add_sub_cancel_right (by simp)
  simp [this]

end AuditP3

#print axioms AuditP3.markedSailor_same_interval
#print axioms AuditP3.beautyCrowd_cred
#print axioms AuditP3.beautyCrowd_cred_lt_markedSailor_cred
