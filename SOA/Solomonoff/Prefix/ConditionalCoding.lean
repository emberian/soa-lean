import SOA.Solomonoff.Prefix.Semicomputable
import SOA.Solomonoff.SymmetryOfInformation

/-!
# The conditional coding theorem

Gács states the coding theorem `K(x) = -log m(x) + O(1)` (his Theorem 1.6.5) and then its
conditional generalisation, formula (1.6.13):

> The Coding Theorem can be straightforwardly generalized as follows. Let `f(x, y)` be a lower
> semicomputable nonnegative function. Then we have `K(y | x) <⁺ -log f(x, y)` for all `x` with
> `∑_y f(x, y) ≤ 1`. The proof is the same.

This file proves that statement, with the quantifiers in the order the source has them: one
constant for all conditions, and the conclusion at each condition `z` whose row
`y ↦ μ z y` is a semimeasure. No hypothesis is made on the other rows. That is what makes the
theorem usable for conditions like `(x, K(x))`, where the rows indexed by a wrong guess
`(x, k)` overflow (see `SOA.Solomonoff.Prefix.ShortestProgram`).

## Main results

* `CondPrefixMachine.ofSemimeasure`: the conditional Kraft–Chaitin machine of a lower
  semicomputable `μ : γ → β → ℝ≥0∞`.
* `CondPrefixMachine.K_ofSemimeasure_le`, `CondPrefixMachine.le_twoPowNeg_K_ofSemimeasure`:
  on that machine, `μ z y ≤ 4 * 2^{-K(y | z)}` at every `z` with `∑' y, μ z y ≤ 1`.
* `CondPrefixMachine.Optimal.le_twoPowNeg_K`: **conditional coding theorem**, weight form.
* `CondPrefixMachine.Optimal.K_le_of_le`: the same in complexity form:
  `2^{-k} ≤ μ z y → K(y | z) ≤ k + c`.
* `CondPrefixMachine.Optimal.isUniversal`: `(z, y) ↦ 2^{-K(y | z)}` is lower semicomputable,
  each of its rows sums to at most `1`, and it dominates every lower semicomputable `μ` on the
  rows of `μ` that sum to at most `1`.
* `PrefixMachine.Optimal.KP_le_of_le`: the unconditional coding theorem in complexity form.
* `twoPowNeg_le_twoPowNeg_iff`, `le_add_of_twoPowNeg_le`: passing between weights and
  complexities.

## Fidelity

* Source claim: Gács (1.6.13), quoted above. Proved: `Optimal.le_twoPowNeg_K` and
  `Optimal.K_le_of_le`. Assumed: nothing beyond the source's hypotheses. `K(y | x)` is the
  complexity of an optimal conditional prefix machine (`CondPrefixMachine.Optimal`), which exists
  (`CondPrefixMachine.exists_optimal`).
* Negative test: the row condition cannot be dropped. The closing `example` shows that for the
  constant function `1` on `ℕ` no constant works at any condition.
* Non-vacuity: the closing `example` rederives `K(z | z) = O(1)` from the theorem with the
  point masses `μ z y = [y = z]`.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (`source/w3/gacs-ait-notes.pdf`), Theorem 1.6.5 and formula (1.6.13).
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable KraftChaitin

/-! ### Weights and complexities -/

/-- `2^{-a} ≤ 2^{-b}` exactly when `b ≤ a`, for finite `a`. -/
theorem twoPowNeg_le_twoPowNeg_iff {a b : ℕ∞} (ha : a ≠ ⊤) :
    twoPowNeg a ≤ twoPowNeg b ↔ b ≤ a := by
  refine ⟨fun h => ?_, twoPowNeg_antitone⟩
  lift a to ℕ using ha
  induction b using ENat.recTopCoe with
  | top => simp [twoPowNeg_coe] at h
  | coe m =>
    rw [twoPowNeg_coe, twoPowNeg_coe, ← ENNReal.inv_pow, ← ENNReal.inv_pow,
      ENNReal.inv_le_inv] at h
    have h' : ((2 ^ m : ℕ) : ℝ≥0∞) ≤ ((2 ^ a : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    exact_mod_cast (Nat.pow_le_pow_iff_right (by norm_num)).1 (Nat.cast_le.1 h')

/-- From a bound on weights to a bound on complexities:
`2^{-a} ≤ 2 ^ c * 2^{-b}` gives `b ≤ a + c`. -/
theorem le_add_of_twoPowNeg_le {a b : ℕ∞} {c : ℕ} (h : twoPowNeg a ≤ 2 ^ c * twoPowNeg b) :
    b ≤ a + c := by
  by_cases ha : a = ⊤
  · simp [ha]
  refine (twoPowNeg_le_twoPowNeg_iff (by simp [ha])).1 ?_
  calc twoPowNeg (a + c) = 2⁻¹ ^ c * twoPowNeg a := by
        rw [twoPowNeg_add, twoPowNeg_coe, mul_comm]
    _ ≤ 2⁻¹ ^ c * (2 ^ c * twoPowNeg b) := mul_le_mul_right h _
    _ = twoPowNeg b := by
        rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]

/-- From a bound on complexities to a bound on weights. -/
theorem twoPowNeg_le_of_le_add {a b : ℕ∞} {c : ℕ} (h : b ≤ a + c) :
    twoPowNeg a ≤ 2 ^ c * twoPowNeg b := by
  rw [← two_pow_mul_twoPowNeg_add a c]
  exact mul_le_mul_right (twoPowNeg_antitone h) _

/-- If a quantity `m ≤ 1` forces `K ≤ k + 1` whenever `2^{-k} < m`, then `m ≤ 4 * 2^{-K}`. -/
theorem le_four_mul_twoPowNeg {m : ℝ≥0∞} {K : ℕ∞} (hm : m ≤ 1)
    (h : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k < m → K ≤ (k + 1 : ℕ)) : m ≤ 4 * twoPowNeg K := by
  by_contra hcon
  rw [not_le] at hcon
  have h4 : (4 : ℝ≥0∞) * 2⁻¹ ^ 2 = 1 := by
    rw [← ENNReal.inv_pow]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  induction K using ENat.recTopCoe with
  | top =>
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt (pos_of_gt hcon).ne'
    exact absurd (h k hk) (by simp)
  | coe K =>
    rw [twoPowNeg_coe] at hcon
    obtain hlt | ⟨j, rfl⟩ : K < 2 ∨ ∃ j, K = j + 2 := by
      rcases Nat.lt_or_ge K 2 with h | h
      · exact .inl h
      · exact .inr ⟨K - 2, by omega⟩
    · have : (1 : ℝ≥0∞) ≤ 4 * 2⁻¹ ^ K :=
        calc (1 : ℝ≥0∞) = 4 * 2⁻¹ ^ 2 := h4.symm
          _ ≤ 4 * 2⁻¹ ^ K :=
            mul_le_mul_right (pow_le_pow_right_of_le_one' (by norm_num) hlt.le) _
      exact absurd (hcon.trans_le hm) (not_lt.2 this)
    · rw [pow_add, mul_comm, mul_assoc, mul_comm _ (4 : ℝ≥0∞), h4, mul_one] at hcon
      have := h j hcon
      have : j + 2 ≤ j + 1 := by exact_mod_cast this
      omega

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-! ### Requests depending on a condition -/

/-- The coding-theorem requests of the row `y ↦ q (z, y)` are computable uniformly in `z`. -/
theorem Coding.computable₂_requests {q : γ × β → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable₂ fun (z : γ) (n : ℕ) => Coding.requests (fun y s => q (z, y) s) n := by
  have h1 : Computable fun a : (γ × ℕ) × β =>
      (Coding.requests q (Nat.pair (encode (a.1.1, a.2)) a.1.2.unpair.2)).map
        fun r : ℕ × γ × β => (r.1, r.2.2) :=
    Computable.option_map
      ((Coding.computable_requests hq).comp (Primrec₂.natPair.to_comp.comp
        (Computable.encode.comp
          (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))))
      (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.snd))).to₂
  have h2 : Computable fun a : γ × ℕ => (decode₂ β a.2.unpair.1).bind fun y =>
      (Coding.requests q (Nat.pair (encode (a.1, y)) a.2.unpair.2)).map
        fun r : ℕ × γ × β => (r.1, r.2.2) :=
    Computable.option_bind
      (Primrec.decode₂.to_comp.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      h1.to₂
  have hrfl : ∀ (z : γ) (y : β) (k s : ℕ),
      Coding.issued (fun y s => q (z, y) s) y k s = Coding.issued q (z, y) k s :=
    fun _ _ _ _ => rfl
  refine h2.of_eq fun a => ?_
  simp only [Coding.requests, Nat.unpair_pair, decode₂_encode, Option.bind_some, hrfl]
  rcases decode₂ β a.2.unpair.1 with - | y
  · rfl
  · simp only [Option.bind_some]
    rcases Coding.issued q (a.1, y) a.2.unpair.2.unpair.1 a.2.unpair.2.unpair.2 <;> rfl

namespace CondPrefixMachine

open Coding

/-- The conditional prefix machine of a lower semicomputable `μ : γ → β → ℝ≥0∞`: under the
condition `z`, the Kraft–Chaitin machine of the requests "a program of length `k + 1` for `y`",
one for each `k` such that a rational lower approximation of `μ z y` is seen to exceed
`2^{-k}`. -/
noncomputable def ofSemimeasure {μ : γ → β → ℝ≥0∞}
    (hμ : LowerSemicomputable fun p : γ × β => μ p.1 p.2) : CondPrefixMachine γ β :=
  ofRequests (fun z n => requests (fun y s => hμ.choose (z, y) s) n)
    (computable₂_requests hμ.choose_spec.1)

variable {μ : γ → β → ℝ≥0∞} (hμ : LowerSemicomputable fun p : γ × β => μ p.1 p.2)

/-- **Conditional coding theorem, program form.** At a condition `z` whose row is a semimeasure,
if `2^{-k} < μ z y` then `y` has a program of length `k + 1` given `z`. -/
theorem K_ofSemimeasure_le {z : γ} (hsum : ∑' y, μ z y ≤ 1) {y : β} {k : ℕ}
    (h : (2⁻¹ : ℝ≥0∞) ^ k < μ z y) : (ofSemimeasure hμ).K z y ≤ (k + 1 : ℕ) := by
  obtain ⟨-, hmono, hsup⟩ := hμ.choose_spec
  have hmono' : ∀ y, Monotone fun n =>
      ((hμ.choose (z, y) n).1 : ℝ≥0∞) / (hμ.choose (z, y) n).2 := fun y => hmono (z, y)
  have hsup' : ∀ y, μ z y = ⨆ n, ((hμ.choose (z, y) n).1 : ℝ≥0∞) / (hμ.choose (z, y) n).2 :=
    fun y => hsup (z, y)
  obtain ⟨s, hs⟩ := exists_issued hsup' h
  exact K_ofRequests_le (r := fun z n => requests (fun y s => hμ.choose (z, y) s) n)
    (computable₂_requests hμ.choose_spec.1)
    ((tsum_reqWeight_requests_le hmono' hsup').trans hsum) (requests_pair hs)

/-- **Conditional coding theorem, weight form**, on the machine of `μ`. -/
theorem le_twoPowNeg_K_ofSemimeasure {z : γ} (hsum : ∑' y, μ z y ≤ 1) (y : β) :
    μ z y ≤ 4 * twoPowNeg ((ofSemimeasure hμ).K z y) :=
  le_four_mul_twoPowNeg ((le_tsum (μ z) y).trans hsum) fun _ hk =>
    K_ofSemimeasure_le hμ hsum hk

namespace Optimal

variable {W : CondPrefixMachine γ β}

include hμ in
/-- **Conditional coding theorem** (Gács, formula (1.6.13)). Let `μ z y` be lower semicomputable
in `(z, y)` and `W` an optimal conditional prefix machine. There is a constant `c` such that at
every condition `z` whose row `y ↦ μ z y` sums to at most `1`,

  `μ z y ≤ 2 ^ c * 2^{-K(y | z)}`  for all `y`.

Nothing is assumed about the other rows. -/
theorem le_twoPowNeg_K (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z, ∑' y, μ z y ≤ 1 → ∀ y, μ z y ≤ 2 ^ c * twoPowNeg (W.K z y) := by
  obtain ⟨c, hc⟩ := hW (ofSemimeasure hμ)
  refine ⟨c + 2, fun z hz y => (le_twoPowNeg_K_ofSemimeasure hμ hz y).trans ?_⟩
  calc 4 * twoPowNeg ((ofSemimeasure hμ).K z y)
      ≤ 4 * (2 ^ c * twoPowNeg (W.K z y)) := mul_le_mul_right (twoPowNeg_le_of_le_add (hc z y)) _
    _ = 2 ^ (c + 2) * twoPowNeg (W.K z y) := by
        rw [← mul_assoc, pow_add, mul_comm ((2 : ℝ≥0∞) ^ c)]
        norm_num

include hμ in
/-- **Conditional coding theorem, complexity form.** `K(y | z) ≤ k + c` whenever
`2^{-k} ≤ μ z y`, at every condition `z` whose row sums to at most `1`. -/
theorem K_le_of_le (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z, ∑' y, μ z y ≤ 1 → ∀ (y : β) (k : ℕ∞), twoPowNeg k ≤ μ z y →
      W.K z y ≤ k + c := by
  obtain ⟨c, hc⟩ := hW.le_twoPowNeg_K hμ
  exact ⟨c, fun z hz y k hk => le_add_of_twoPowNeg_le (hk.trans (hc z hz y))⟩

/-- **`2^{-K(y | z)}` is a universal conditional semimeasure.** For an optimal conditional prefix
machine it is lower semicomputable in `(z, y)`, each row sums to at most `1`, and it dominates
every lower semicomputable `μ` on all rows of `μ` that sum to at most `1`. -/
theorem isUniversal (hW : W.Optimal) :
    (LowerSemicomputable fun p : γ × β => twoPowNeg (W.K p.1 p.2)) ∧
      (∀ z, ∑' y, twoPowNeg (W.K z y) ≤ 1) ∧
      ∀ μ : γ → β → ℝ≥0∞, (LowerSemicomputable fun p : γ × β => μ p.1 p.2) →
        ∃ c : ℕ, ∀ z, ∑' y, μ z y ≤ 1 → ∀ y, μ z y ≤ 2 ^ c * twoPowNeg (W.K z y) :=
  ⟨W.lowerSemicomputable_twoPowNeg_K, W.tsum_twoPowNeg_K_le_one,
    fun _ hμ => hW.le_twoPowNeg_K hμ⟩

end Optimal

end CondPrefixMachine

/-- **Coding theorem, complexity form.** For an optimal prefix machine `V` and a lower
semicomputable discrete semimeasure `μ`: `K(x) ≤ k + c` whenever `2^{-k} ≤ μ x`. -/
theorem PrefixMachine.Optimal.KP_le_of_le {V : PrefixMachine α} (hV : V.Optimal)
    {μ : α → ℝ≥0∞} (hμ : LowerSemicomputable μ) (hsum : ∑' x, μ x ≤ 1) :
    ∃ c : ℕ, ∀ (x : α) (k : ℕ∞), twoPowNeg k ≤ μ x → V.KP x ≤ k + c := by
  obtain ⟨c, hc⟩ := hV.le_twoPowNeg_KP hμ hsum
  exact ⟨c, fun x k hk => le_add_of_twoPowNeg_le (hk.trans (hc x))⟩

/-! ### Instances -/

/-- Non-vacuity: the point masses `μ z y = [y = z]` are lower semicomputable and every row sums
to `1`, and the theorem returns `K(z | z) = O(1)`. -/
example {W : CondPrefixMachine γ γ} (hW : W.Optimal) : ∃ c : ℕ, ∀ z, W.K z z ≤ c := by
  classical
  have hμ : LowerSemicomputable fun p : γ × γ =>
      if decide (p.2 = p.1) = true then (1 : ℝ≥0∞) else 0 :=
    .ite (Primrec.eq.decide.comp Primrec.snd Primrec.fst).to_comp .const_one .const_zero
  obtain ⟨c, hc⟩ := hW.K_le_of_le (μ := fun z y => if decide (y = z) = true then 1 else 0) hμ
  refine ⟨c, fun z => ?_⟩
  have := hc z (by rw [tsum_eq_single z fun y hy => by simp [hy]]; simp) z 0 (by simp)
  simpa using this

/-- Negative test: the row condition `∑' y, μ z y ≤ 1` cannot be dropped. For the constant
function `1` on `ℕ` (lower semicomputable, every row sums to `⊤`), no constant works at any
condition, by Kraft's inequality. -/
example (W : CondPrefixMachine γ ℕ) (z : γ) :
    ¬∃ c : ℕ, ∀ y, (1 : ℝ≥0∞) ≤ 2 ^ c * twoPowNeg (W.K z y) := by
  rintro ⟨c, h⟩
  have hle : ∑' _ : ℕ, ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ ∑' y, twoPowNeg (W.K z y) :=
    tsum_le_tsum fun y => by
      rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
      exact h y
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)] at hle
  exact absurd (hle.trans (W.tsum_twoPowNeg_K_le_one z)) (by simp)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.le_twoPowNeg_K
#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.K_le_of_le
#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.isUniversal
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_le_of_le
