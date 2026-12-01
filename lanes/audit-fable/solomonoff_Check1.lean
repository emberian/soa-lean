import SOA.Solomonoff.Coding
import SOA.Solomonoff.Levin

open SOA.Solomonoff
open scoped ENNReal

/-- A machine that prints `true` as soon as it has read one bit, whatever the bit. -/
def delay : MonoMachine Bool where
  run p := if p = [] then [] else [true]
  mono p q h := by
    by_cases hp : p = []
    · simp [hp]
    · have hq : q ≠ [] := by
        rintro rfl; exact hp (List.prefix_nil.1 h)
      simp [hp, hq]
  comp := (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
    (Primrec.const []) (Primrec.const [true])).to_comp

/-- The empty program is a cylinder program for `[true]`, although `delay.run [] = []`:
`Km` is not `min {|q| : h <+: U.run q}`. -/
example : Km delay [true] = 0 ∧ ¬ ([true] <+: delay.run []) := by
  refine ⟨le_antisymm (Km_le_of_describes (q := []) fun ω _ => ⟨1, ?_⟩) bot_le, by simp [delay]⟩
  have : ω.take 1 ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  simp [delay, this]

/-- `LowerSemicomputable` admits the value `⊤` through a zero denominator. -/
example : LowerSemicomputable (fun _ : ℕ => (⊤ : ℝ≥0∞)) :=
  ⟨fun _ _ => (1, 0), (Computable.const (1, 0)).to₂, fun _ => monotone_const, fun _ => by simp⟩

/-- ... and a `0/0` stage counts as `0`. -/
example : LowerSemicomputable (fun _ : ℕ => (0 : ℝ≥0∞)) :=
  ⟨fun _ _ => (0, 0), (Computable.const (0, 0)).to₂, fun _ => monotone_const, fun _ => by simp⟩

#print axioms SOA.Solomonoff.exists_monoMachine_M_eq_iff
#print axioms SOA.Solomonoff.Universal.twoPowNeg_KP_le_M_and_M_le
#print axioms SOA.Solomonoff.sum_expectedSqError_M_le
#print axioms SOA.Solomonoff.universalMachine_universal
