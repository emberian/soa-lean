import SOA.Validation
/-! Check 1. Two bridges, each satisfying Validation.lean's factorisation hypothesis
(sel (x,v) o = bX x o * β v), world = (past coin v, current coin x), the observer sees the past
coin.  Under EACH bridge alone the posterior on the current coin ignores the history.  Under their
mixture it does not: the history moves the bridge weights. -/
open MeasureTheory
open scoped ENNReal
namespace Audit
open SOA.General

/-- worlds: (current coin x, past coin v); true = heads. -/
abbrev Wd := Bool × Bool
def addr : Bridge Wd Unit := ⟨fun _ _ => 1⟩
/-- census in each experiment: weight 1/2 on tails of each coin. -/
noncomputable def cen : Bridge Wd Unit :=
  ⟨fun w _ => (bif w.1 then 1 else 2⁻¹) * (bif w.2 then 1 else 2⁻¹)⟩
/-- the observer has seen the past coin. -/
def sees : Wd → Unit → Bool → ℝ≥0∞ := fun w _ h => if h = w.2 then 1 else 0
def curHeads : Set Wd := {w | w.1 = true}

theorem jd (b : Bridge Wd Unit) (h : Bool) (E : Set Wd) [DecidablePred (· ∈ E)] :
    jointDep Measure.count b sees h E =
      ∑ w : Wd, if w ∈ E then b.sel w () * sees w () h else 0 := by
  rw [jointDep, lintegral_restrict_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ E <;> simp [hw]

instance : DecidablePred (· ∈ curHeads) := fun w => by unfold curHeads; exact inferInstanceAs (Decidable (w.1 = true))

noncomputable def mx : Bridge Wd Unit := mix ![1, 1] ![addr, cen]

-- single bridges: numerator/denominator, both histories (posterior 1/2 resp. 2/3 either way)
example : jointDep Measure.count addr sees true curHeads = 1 ∧
    jointDep Measure.count addr sees true Set.univ = 1 + 1 ∧
    jointDep Measure.count addr sees false curHeads = 1 ∧
    jointDep Measure.count addr sees false Set.univ = 1 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [jd] <;>
    simp [Fintype.sum_prod_type, addr, sees, curHeads] <;>
    (rw [one_add_one_eq_two]; exact_mod_cast (by decide : Finset.card (Finset.univ.filter _) = 2))
example : jointDep Measure.count cen sees true curHeads = 1 ∧
    jointDep Measure.count cen sees true Set.univ = 1 + 2⁻¹ ∧
    jointDep Measure.count cen sees false curHeads = 2⁻¹ * 1 ∧
    jointDep Measure.count cen sees false Set.univ = 2⁻¹ * (1 + 2⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [jd] <;>
    simp [Fintype.sum_prod_type, cen, sees, curHeads] <;> ring

-- mixture: history `true` (past heads) vs `false` (past tails)
theorem mx_true : jointDep Measure.count mx sees true curHeads = 1 + 1 ∧
    jointDep Measure.count mx sees true Set.univ = 1 + 1 + (1 + 2⁻¹) := by
  constructor <;> rw [jd] <;>
    simp [Fintype.sum_prod_type, mx, mix, addr, cen, sees, curHeads]
theorem mx_false : jointDep Measure.count mx sees false curHeads = 1 + 2⁻¹ ∧
    jointDep Measure.count mx sees false Set.univ = 1 + 2⁻¹ + (1 + 2⁻¹ * 2⁻¹) := by
  constructor <;> rw [jd] <;>
    simp [Fintype.sum_prod_type, mx, mix, addr, cen, sees, curHeads]
end Audit
