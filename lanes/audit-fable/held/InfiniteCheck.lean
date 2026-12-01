import SOA.Infinite
open MeasureTheory Finset SOA SOA.Infinite
open scoped ENNReal

/-- One prefix code for observer addresses (address `o` costs `o+1` bits), used in both worlds.
World `false` has one observer, world `true` infinitely many. -/
noncomputable def addr : General.Bridge Bool ℕ :=
  ⟨fun w o => if w = true ∨ o = 0 then 2⁻¹ ^ (o + 1) else 0⟩

theorem addr_true : ∑' o, addr.sel true o = 1 := by
  simpa [addr] using tsum_halves

theorem addr_false : ∑' o, addr.sel false o = 2⁻¹ := by
  have : ∀ o : ℕ, addr.sel false o = if o = 0 then 2⁻¹ else 0 := fun o => by
    by_cases h : o = 0 <;> simp [addr, h]
  simp only [this, tsum_ite_eq]

/-- (I1) The bridge obeys Kraft in every world (`tjoint_le`'s hypothesis). -/
example : ∀ w, ∑' o, addr.sel w o ≤ 1 := by
  intro w; cases w
  · rw [addr_false]; exact ENNReal.inv_le_one.mpr one_le_two
  · rw [addr_true]

/-- (I2) Yet, all observers observing alike, the infinite world gets twice the weight of the
one-observer world from equal priors: posterior 2/3, not 1/2. -/
example : tjoint Measure.count addr (fun _ (_ : Unit) => 1) () {true} = 1 ∧
    tjoint Measure.count addr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ := by
  constructor
  · simp only [tjoint, mul_one, lintegral_singleton, addr_true, Measure.count_singleton]
  · simp only [tjoint, mul_one, lintegral_singleton, addr_false, Measure.count_singleton]
