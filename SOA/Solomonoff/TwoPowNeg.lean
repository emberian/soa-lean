import SOA.Solomonoff.Complexity

/-!
# Arithmetic of `twoPowNeg`

`twoPowNeg k = 2^{-k}` for `k : ℕ∞` (defined in `SOA.Solomonoff.Complexity`) turns sums of
complexities into products of weights.

## Main results

* `twoPowNeg_add`: `twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b`. This is the canonical form;
  `twoPowNeg_add_natCast` (in `SOA.Solomonoff.Coding`) and `twoPowNeg_add_nat` (in
  `SOA.ContentAddressed`) are the case `b = (c : ℕ)`.
* `twoPowNeg_zero`, `twoPowNeg_le_one`, `twoPowNeg_ne_top`, `twoPowNeg_eq_zero_iff`,
  `two_pow_mul_twoPowNeg_add`.
-/

namespace SOA.Solomonoff

open scoped ENNReal

@[simp] theorem twoPowNeg_zero : twoPowNeg 0 = 1 := by
  rw [← Nat.cast_zero, twoPowNeg_coe, pow_zero]

/-- `2^{-(a+b)} = 2^{-a} * 2^{-b}`. -/
theorem twoPowNeg_add (a b : ℕ∞) : twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe m =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe n => rw [← Nat.cast_add, twoPowNeg_coe, twoPowNeg_coe, twoPowNeg_coe, pow_add]

theorem twoPowNeg_le_one (k : ℕ∞) : twoPowNeg k ≤ 1 := by
  simpa using twoPowNeg_antitone (zero_le (a := k))

theorem twoPowNeg_ne_top (k : ℕ∞) : twoPowNeg k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (twoPowNeg_le_one k)

@[simp] theorem twoPowNeg_eq_zero_iff {k : ℕ∞} : twoPowNeg k = 0 ↔ k = ⊤ := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe n => simp

/-- Multiplying by `2 ^ c` undoes adding `c` to the exponent. -/
theorem two_pow_mul_twoPowNeg_add (k : ℕ∞) (c : ℕ) :
    2 ^ c * twoPowNeg (k + c) = twoPowNeg k := by
  rw [twoPowNeg_add, twoPowNeg_coe, mul_comm, mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]

/-- The two existing special cases follow from `twoPowNeg_add`. -/
example (k : ℕ∞) (c : ℕ) : twoPowNeg (k + c) = 2⁻¹ ^ c * twoPowNeg k := by
  rw [twoPowNeg_add, twoPowNeg_coe, mul_comm]

end SOA.Solomonoff
