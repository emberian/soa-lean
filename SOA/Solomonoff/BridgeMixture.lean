import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

/-!
# Bridge rules and the joint weight of a world event and a history

The three definitions that tie a world measure, a bridge and a life kernel into one weight.
`SOA.Solomonoff.Decomposition` shows that a composite monotone machine has exactly this shape.

## Main definitions

* `SOA.Solomonoff.Bridge W O`: the program weight `sel w o` for "given world `w`, output observer
  `o`'s stream".
* `SOA.Solomonoff.Bridge.joint μ b K h E = ∫⁻ w in E, Σ_o b.sel w o * K o h ∂μ`: the weight of
  "the world lies in `E` and the output begins with `h`".
* `SOA.Solomonoff.Bridge.post μ b K h E = joint μ b K h E / joint μ b K h univ`.

Reference: `P_L` is from Armstrong's post (`source/post.md`).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff

variable {W O H : Type*}

/-- A bridge rule: program weight for "given world `w`, output observer `o`'s stream". -/
structure Bridge (W O : Type*) where
  /-- `sel w o`: program weight for "in world `w`, output observer `o`'s stream". -/
  sel : W → O → ℝ≥0∞

namespace Bridge

/-- `P_L`-weight of: the world lies in `E`, and the output stream begins with `h`. -/
noncomputable def joint [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * K o h ∂μ

/-- `P(world ∈ E | h)`. -/
noncomputable def post [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  joint μ b K h E / joint μ b K h Set.univ

end Bridge

end SOA.Solomonoff
