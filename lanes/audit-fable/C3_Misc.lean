import SOA.InfoCriterion
import SOA.Sculpture
/-! Check 3: gauge-dependence of `GIrrelevant`, the sculpture "principle" is "be a thirder",
negative mixture weights, and a world-reading bridge that is a halfer with a sculpture. -/
open SOA SOA.InfoCriterion SOA.Sculpture

/-- census and tracking have the SAME weight on (coin, location, stream); they differ only in
the dummy variable `G`.  Yet `GIrrelevant census .T` and `¬ GIrrelevant tracking .T`. -/
example {Hist : Type} (K : Side → Hist → ℚ) (c : Coin) (x : Side) (s : Hist) :
    ∑ g, mass census K (c, g, (x, s)) = ∑ g, mass tracking K (c, g, (x, s)) := by
  rw [Side.sum_eq, Side.sum_eq]
  cases c <;> cases x <;> simp [mass, census, tracking, occupied] <;> ring

/-- a bridge under which `G` is relevant given tails and the answer is 1/3. -/
def skew : Bridge := ⟨fun w x => match w.coin with
  | .H => 1 / 2
  | .T => if x = w.aux then 2 / 3 else 1 / 3⟩
example : labelPost skew = 1 / 3 := by norm_num [labelPost, sHA, sTA, sTB, skew]
example : ¬ TailsBlind skew := by
  intro h; have := h .A; norm_num [skew] at this

/-- the sculpture principle is literally "answer 1/3". -/
example (ρ : Rule) (h : ρ.weight {.A} .A ≠ 0) :
    SculptureInvariant ρ ↔ labelPost (ρ.bridge occupants) = 1 / 3 := by
  rw [SculptureInvariant, labelPost_sculpted ρ h]

/-- a bridge supported on the sculpted population (B never an observer) that reads the WORLD
(counts what the sailor made, child or ship model) is a halfer: not expressible as a `Rule`. -/
def countsCreations : Bridge :=
  ⟨fun w r => if r ∈ sculpted w then (match w.coin with | .H => 1 | .T => 1 / 2) else 0⟩
example : labelPost countsCreations = 1 / 2 := by
  norm_num [labelPost, sHA, sTA, sTB, countsCreations, sculpted, occupants]
example : ∀ w, countsCreations.sel w .B = 0 := by
  rintro ⟨c, g⟩; cases c <;> cases g <;> simp [countsCreations, sculpted, occupants]

/-- `labelPost_mix_slot_census` admits a negative "program weight"; the value leaves [1/3,1/2]. -/
example : labelPost (mix (-1) 2 slot census) = 3 / 5 := by
  rw [labelPost_mix_slot_census (-1) 2 (by norm_num) (by norm_num)]; norm_num

/-- the "divergent lives" Sailor kernel is invariant under swapping the label: it is §1.8 Beauty. -/
example (n : ℕ) (r : Side) : divergentLives r.swap (n, r.swap) = divergentLives r (n, r) := by
  cases r <;> simp [divergentLives, Side.swap]
