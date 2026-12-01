import SOA.Solomonoff.Randomness.Prediction
import SOA.Solomonoff.Randomness.Incompleteness
import SOA.Solomonoff.Randomness.Dichotomy

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

variable {U : MonoMachine Bool}

/-- one-bit form (Lattimore–Hutter Thm 3 as stated) -/
theorem Universal.exists_isMLRandom_not_tendsto_bit' (hU : Universal U) :
    ∃ α : Tape, IsMLRandom tapeMeasure α ∧
      ¬∀ b : Bool, Tendsto (fun n => (cond U (α.take n) [b]).toReal) atTop (𝓝 2⁻¹) := by
  refine ⟨hmSeq U, hU.isMLRandom_hmSeq, fun hconv => ?_⟩
  obtain ⟨k, hk⟩ := hU.frequently_cond_add_le
  have hsum := (hconv false).add (hconv true)
  have hlim : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  rw [hlim] at hsum
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
  have hev := hsum.eventually (lt_mem_nhds (sub_lt_self 1 hpos))
  obtain ⟨n, hle, hgt⟩ := (hk.and_eventually hev).exists
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U ((hmSeq U).take n) [false])
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U ((hmSeq U).take n) [true])
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hf, ht⟩) (by simp), ENNReal.toReal_add hf ht,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
  norm_num at h1 hgt
  linarith

theorem Universal.exists_isMLRandom_not_tendsto'' (hU : Universal U) :
    ∃ α : Tape, IsMLRandom tapeMeasure α ∧
      ¬∀ y : List Bool,
        Tendsto (fun n => (cond U (α.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) := by
  obtain ⟨α, hα, h⟩ := hU.exists_isMLRandom_not_tendsto_bit'
  exact ⟨α, hα, fun hconv => h fun b => by simpa using hconv [b]⟩

/-- universality of `U` cannot be dropped from Levin's form -/
theorem not_levin_schnorr_of_not_universal' :
    (∀ n : ℕ, M copyMachine (Tape.take (fun _ => false) n) ≤
        2 ^ 0 * tapeMeasure (cyl (Tape.take (fun _ => false) n))) ∧
      ¬IsMLRandom tapeMeasure fun _ => false :=
  ⟨fun n => by rw [M_copyMachine, tapeMeasure_cyl, pow_zero, one_mul], not_isMLRandom_const false⟩

/-- sanity: a computable measure has finite cylinders -/
example {μ : Measure Tape} (h : IsComputableMeasure μ) (σ : List Bool) : μ (cyl σ) ≠ ⊤ := by
  obtain ⟨q, -, hpos, hinf⟩ := h.upper
  have := hinf σ
  simp only at this
  rw [this]
  refine ne_top_of_le_ne_top ?_ (iInf_le _ 0)
  exact ENNReal.div_ne_top (by simp) (by exact_mod_cast hpos σ 0)

/-- sanity: a test for the zero measure fails everyone, so nobody is random for `0`. -/
example (ω : Tape) : ¬IsMLRandom (0 : Measure Tape) ω :=
  not_isMLRandom_of_measure_cyl_eq_zero (k := 0) (by simp)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.Universal.exists_isMLRandom_not_tendsto_bit'
#print axioms SOA.Solomonoff.not_levin_schnorr_of_not_universal'
