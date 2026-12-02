module

public import Mathlib

set_option autoImplicit false

/-!
# Solomonoff's universal semimeasure: the shared definitions

These are the shared definitions every other file builds on; changing any of them is a change
to what every theorem in `SOA.Solomonoff` means.

Model: monotone machines on fair-coin input tapes (Solomonoff 1964, Zvonkin–Levin 1970).

* A machine maps each finite input prefix to a finite output prefix. It is monotone (more
  input never retracts output), total and computable. Partiality is output that stops
  growing.
* `M U h` is the fair-coin probability that `U`'s output on a random infinite tape
  eventually begins with `h`. Stuart Armstrong's `P_L(h) = Σ_{q → h} 2^{-|q|}` for a
  prefix-free language `L` is the special case where a machine first reads one complete
  program and then streams its output.

## Main definitions

`Tape`, `coin`, `tapeMeasure`, `Tape.take`, `Tape.prepend`, `MonoMachine`, `Produces`, `M`,
`cond`, `Simulates`, `Universal`. Their measure theory is in `SOA.Solomonoff.Measure`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-- Infinite input tapes. -/
abbrev Tape := ℕ → Bool

/-- A fair coin: the Bernoulli measure on `Bool` giving mass `1/2` to `true` (and so `1/2` to
`false`). `SOA.Solomonoff.coin_singleton` in `Measure.lean` proves `coin {b} = 2⁻¹`. -/
noncomputable def coin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure coin := by
  unfold coin; infer_instance

/-- Fair-coin measure on tapes. -/
noncomputable def tapeMeasure : Measure Tape := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure tapeMeasure := by
  unfold tapeMeasure; infer_instance

/-- The first `n` bits of a tape. -/
def Tape.take (ω : Tape) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i

/-- The tape that reads `c` first and then `ω`. -/
def Tape.prepend (c : List Bool) (ω : Tape) : Tape :=
  fun i => if h : i < c.length then c.get ⟨i, h⟩ else ω (i - c.length)

/-- A monotone machine with output alphabet `α`. -/
structure MonoMachine (α : Type) [Primcodable α] where
  run : List Bool → List α
  mono : ∀ p q : List Bool, p <+: q → run p <+: run q
  comp : Computable run

variable {α : Type} [Primcodable α]

/-- The tapes on which `U` eventually outputs something beginning with `h`. -/
def Produces (U : MonoMachine α) (h : List α) : Set Tape :=
  {ω | ∃ n, h <+: U.run (ω.take n)}

/-- Solomonoff's semimeasure for `U`: `M U h = P(U's output begins with h)`. -/
noncomputable def M (U : MonoMachine α) (h : List α) : ℝ≥0∞ :=
  tapeMeasure (Produces U h)

/-- SOA's predictive probability `P_L(h' | h) = P_L(h ++ h') / P_L(h)`. -/
noncomputable def cond (U : MonoMachine α) (h h' : List α) : ℝ≥0∞ :=
  M U (h ++ h') / M U h

/-- `U` simulates `T` after reading the prefix `c`: on every tape, `U` run on `c` followed by
the tape eventually produces exactly what `T` produces on the tape. -/
def Simulates (U T : MonoMachine α) (c : List Bool) : Prop :=
  ∀ (ω : Tape) (h : List α),
    (∃ n, h <+: U.run ((Tape.prepend c ω).take n)) ↔ (∃ n, h <+: T.run (ω.take n))

/-- A universal monotone machine: it simulates every monotone machine after some prefix. -/
def Universal (U : MonoMachine α) : Prop :=
  ∀ T : MonoMachine α, ∃ c : List Bool, Simulates U T c

end SOA.Solomonoff

end
