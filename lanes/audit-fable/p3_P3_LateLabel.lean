import SOA.Problems.SailorValidation

/-!
Audit check P3. Late-label Beauty (§1.6: validation first, room label last).

* After the label, the evidence is exclusive and the module's theorems apply unchanged: same
  open interval as early-label Beauty.
* BEFORE the label (shared evidence `[2]`, genuine anthropic uncertainty, the one case where
  Armstrong's halfer is the textbook SSA answer), the model still contains thirder bridges,
  because tests read complete lives: the test "my label will be 0" is silent in the heads world
  where only `B` exists. Concentrated on that test the credence in heads at `[2]` is `1/3`.
-/

open scoped ENNReal
open Nat.Partrec (Code)
open Finset SOA.Solomonoff SOA.Problems SOA.Problems.SailorValidation

namespace AuditP3

/-- Late-label Beauty: both copies see `2`, then `3` or `4`, then their label. No bystander. -/
noncomputable def lateBeauty : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Empty
  subject ω s := [2, if ω then 3 else 4, match s with | .A => 0 | .B => 1]
  other _ i := i.elim

theorem computable_label (n : ℕ) : Computable fun x : List ℕ => decide (x.getD 2 7 < n) :=
  (Primrec.nat_lt.comp ((Primrec.list_getD 7).comp Primrec.id (Primrec.const 2))
    (Primrec.const n)).decide.to_comp

theorem lateBeauty_exclusive (ω₀ : Bool) :
    lateBeauty.Exclusive [2, if ω₀ then 3 else 4, 0] := by
  intro ω
  refine ⟨?_, fun i => i.elim⟩
  cases ω <;> cases ω₀ <;> simp [lateBeauty]

/-- After the label: the same two-sided bound as `earlyBeauty_cred`. -/
theorem lateBeauty_cred_after {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ, (3 - 2⁻¹ ^ c₁)⁻¹ ≤ lateBeauty.cred (testWeight U) [2, 3, 0] ∧
      lateBeauty.cred (testWeight U) [2, 3, 0] ≤ (2 + 2⁻¹ ^ c₂)⁻¹ := by
  obtain ⟨c₁, h₁⟩ := exists_inv_le_cred_of_subjectClass hU (computable_label 2)
  obtain ⟨c₂, h₂⟩ := exists_cred_le_of_label hU (computable_label 1)
  have hex : lateBeauty.Exclusive [2, 3, 0] := lateBeauty_exclusive true
  refine ⟨c₁, c₂, h₁ _ _ hex ⟨true, by simp [lateBeauty], by simp [lateBeauty]⟩ ?_ ?_,
    h₂ _ _ hex ?_ ?_⟩
  · intro ω s; cases s <;> simp [lateBeauty]
  · intro ω i; exact i.elim
  · intro ω; simp [lateBeauty]
  · intro ω; simp [lateBeauty]

open Classical in
/-- Before the label, the "my label will be 0" test alone is a thirder. -/
theorem lateBeauty_cred_before_eq_third :
    ∃ wt : Code → ℝ≥0∞, ∑' e, wt e ≤ 1 ∧ lateBeauty.cred wt [2] = 3⁻¹ := by
  obtain ⟨eA, hA⟩ := exists_code_accepts (computable_label 1)
  have accA : ∀ ω, Accepts eA (lateBeauty.subject ω .A) := fun ω =>
    (hA _).2 (by simp [lateBeauty])
  have accB : ∀ ω, ¬Accepts eA (lateBeauty.subject ω .B) := fun ω hacc => by
    have := (hA _).1 hacc
    simp [lateBeauty] at this
  have hsum : ∑' e, (if e = eA then (1 : ℝ≥0∞) else 0) = 1 := tsum_ite_eq eA 1
  have hmass : ∀ w, lateBeauty.mass (fun e => if e = eA then (1 : ℝ≥0∞) else 0) w [2] =
      lateBeauty.rho eA w [2] := fun w => by
    unfold Scenario.mass
    rw [tsum_eq_single eA (fun e he => by simp [he])]
    simp
  -- selection masses
  have hsel : ∀ (w : World) (ω : lateBeauty.Ω), lateBeauty.selMass eA w ω [2] =
      if w.coin = .T ∨ w.aux = .A then 1 else 0 := fun w ω => by
    have hall : ∀ inst : DecidablePred fun p : lateBeauty.Person => [2] <+: lateBeauty.life ω p,
        @Finset.filter _ (fun p => [2] <+: lateBeauty.life ω p) inst (lateBeauty.passers eA w ω) =
        lateBeauty.passers eA w ω := by
      intro inst
      refine filter_true_of_mem fun p _ => ?_
      rcases p with s | i
      · cases s <;> simp [Scenario.life, lateBeauty]
      · exact i.elim
    have hcrowd : lateBeauty.crowd eA ω = 0 := by
      unfold Scenario.crowd
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun i => i.elim
    rw [Scenario.selMass, hall, Scenario.card_passers, hcrowd]
    by_cases hw : w.coin = .T ∨ w.aux = .A <;> simp [hw, accA ω, accB ω]
  have hrho : ∀ w : World, lateBeauty.rho eA w [2] =
      4⁻¹ * (if w.coin = .T ∨ w.aux = .A then 1 else 0) := fun w => by
    unfold Scenario.rho
    simp only [hsel]
    rw [← Finset.sum_mul, lateBeauty.sum_μ, one_mul]
  refine ⟨_, hsum.le, ?_⟩
  simp only [Scenario.cred, Scenario.headsMass, Scenario.tailsMass, hmass, hrho]
  simp only [reduceCtorEq, false_or, ↓reduceIte, mul_one, mul_zero, add_zero, true_or]
  rw [four_inv_add_four_inv, ENNReal.div_eq_inv_mul]
  have e4 : (4 : ℝ≥0∞)⁻¹ + 2⁻¹ = 3 * 4⁻¹ := by
    rw [← four_inv_add_four_inv]; ring
  rw [e4, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end AuditP3

#print axioms AuditP3.lateBeauty_cred_after
#print axioms AuditP3.lateBeauty_cred_before_eq_third
