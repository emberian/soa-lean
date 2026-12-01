import SOA.DutchBooks
import SOA.Impossibility

open SOA SOA.DutchBooks

/-- Sunday acceptance at credence `q` in heads (the module hardcodes `q = 1/2`). -/
def SundayAcceptsAt (q : ℚ) (u : BetQ) : Prop := 0 < q * u .H + (1 - q) * u .T

/-- (1) The repo's own slot stream theory has Sunday credence 1/3 (`DSB.slot_sunday`).
A causal thirder who ALSO prices the Sunday bet at 1/3 is Dutch-booked in Hitchcock's `net`. -/
example : ∃ u₀ u₁ : BetQ, SundayAcceptsAt (1/3) u₀ ∧ 0 < cdtEV (1/3) u₁ ∧
    net u₀ u₁ .H < 0 ∧ net u₀ u₁ .T < 0 := by
  refine ⟨fun c => match c with | .H => -6 | .T => 7/2,
          fun c => match c with | .H => 5 | .T => -2, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [SundayAcceptsAt, cdtEV, net]

#check @SOA.Impossibility.DSB.slot_sunday

/-- (1b) More generally: ANY agent using one credence p∈(0,1) both on Sunday and (causally) at
awakenings is booked. Stream theories have this property (Sunday and waking are both prefixes of
every life). -/
example (p : ℚ) (h0 : 0 < p) (h1 : p < 1) : ∃ u₀ u₁ : BetQ, SundayAcceptsAt p u₀ ∧
    0 < cdtEV p u₁ ∧ net u₀ u₁ .H < 0 ∧ net u₀ u₁ .T < 0 := by
  -- u₁ = ((1-p)+δ', -p) scaled; choose explicit
  refine ⟨fun c => match c with | .H => -(3*(1-p)) | .T => 3*p + p/2,
          fun c => match c with | .H => 2*(1-p) + (1-p)/2 | .T => -(2*p), ?_, ?_, ?_, ?_⟩
  · simp only [SundayAcceptsAt]; nlinarith
  · simp only [cdtEV]; nlinarith
  · simp only [net]; nlinarith
  · simp only [net]; nlinarith

/-- (2) Hitchcock's book is not a sure loss in the currency `Decision.lean` assigns the census
egoist (average over awakenings): on tails she nets `16 + avg(-9,-9) = 7 > 0`. -/
example : hitchcockSunday .T + (hitchcockWake .T + hitchcockWake .T) / 2 = 7 := by
  norm_num [hitchcockSunday, hitchcockWake]
