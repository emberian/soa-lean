import SOA.Solomonoff.Complexity

set_option autoImplicit false

/-!
# The Solomonoff normalisation of `M` (Müller's "algorithmic prior" `P`)

`M U` is only a semimeasure: `∑ b, M U (x ++ [b])` may be strictly less than `M U x`. Müller
(*Law without law*, Quantum 4, 301 (2020), after his Lemma 2.6) works with the *Solomonoff
normalisation*

  `P(ε) = 1`,  `P(xa) = P(x) · M(xa) / ∑_b M(xb)`,

which he calls an *algorithmic prior*. This file defines it over any finite alphabet and
proves the two inequalities he quotes, `P(x) ≥ M(x)` and `P(a | x) ≥ M(a | x)`, and that `P` is
a probability measure on cylinders when `U` is universal.

## Main definitions

* `normCond U x a = M U (x ++ [a]) / ∑ b, M U (x ++ [b])`: the one-step transition probability
  of the algorithmic prior.
* `algPrior U x`: the product of `normCond` along `x`.

## Main results

* `Universal.M_pos`: a universal machine gives every finite string positive probability.
* `cond_singleton_le_normCond`: `M(a | x) ≤ P(a | x)`.
* `M_le_algPrior`: `M U x ≤ algPrior U x`.
* `sum_algPrior_append_singleton_le`, `Universal.sum_algPrior_append_singleton`: `P` is a
  semimeasure, and for universal `U` it is additive.
-/

open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-- A universal machine gives every finite string positive probability. -/
theorem Universal.M_pos {U : MonoMachine α} (hU : Universal U) (h : List α) : 0 < M U h := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hU.Km_lt_top h).ne
  refine lt_of_lt_of_le ?_ (twoPowNeg_Km_le_M U h)
  rw [← hn, twoPowNeg_coe]
  exact ENNReal.pow_pos (by simp) n

theorem M_ne_top (U : MonoMachine α) (h : List α) : M U h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U h)

variable [Fintype α]

/-- The one-step transition probability of the Solomonoff normalisation:
`P(a | x) = M(xa) / ∑_b M(xb)`. -/
noncomputable def normCond (U : MonoMachine α) (x : List α) (a : α) : ℝ≥0∞ :=
  M U (x ++ [a]) / ∑ b, M U (x ++ [b])

/-- `algPrior` on the reversed string. -/
private noncomputable def algPriorRev (U : MonoMachine α) : List α → ℝ≥0∞
  | [] => 1
  | a :: r => algPriorRev U r * normCond U r.reverse a

/-- The **Solomonoff normalisation** of `M U` (Müller's *algorithmic prior* `P`):
`P(ε) = 1` and `P(xa) = P(x) · M(xa) / ∑_b M(xb)`; see `algPrior_nil` and
`algPrior_append_singleton`. -/
noncomputable def algPrior (U : MonoMachine α) (x : List α) : ℝ≥0∞ := algPriorRev U x.reverse

@[simp] theorem algPrior_nil (U : MonoMachine α) : algPrior U [] = 1 := rfl

theorem algPrior_append_singleton (U : MonoMachine α) (x : List α) (a : α) :
    algPrior U (x ++ [a]) = algPrior U x * normCond U x a := by
  simp only [algPrior, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, algPriorRev, List.reverse_reverse]

theorem sum_M_append_singleton_ne_top (U : MonoMachine α) (x : List α) :
    ∑ b, M U (x ++ [b]) ≠ ⊤ :=
  ne_top_of_le_ne_top (M_ne_top U x) (sum_M_append_singleton_le U x Finset.univ)

theorem sum_normCond_le_one (U : MonoMachine α) (x : List α) : ∑ a, normCond U x a ≤ 1 := by
  simp only [normCond, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact ENNReal.div_self_le_one

theorem sum_normCond (U : MonoMachine α) (x : List α) (h : ∑ b, M U (x ++ [b]) ≠ 0) :
    ∑ a, normCond U x a = 1 := by
  simp only [normCond, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact ENNReal.div_self h (sum_M_append_singleton_ne_top U x)

theorem normCond_le_one (U : MonoMachine α) (x : List α) (a : α) : normCond U x a ≤ 1 :=
  (Finset.single_le_sum (f := normCond U x) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
    (sum_normCond_le_one U x)

/-- `M(a | x) ≤ P(a | x)`: normalising only raises the one-step predictions. -/
theorem cond_singleton_le_normCond (U : MonoMachine α) (x : List α) (a : α) :
    cond U x [a] ≤ normCond U x a :=
  ENNReal.div_le_div_left (sum_M_append_singleton_le U x Finset.univ) _

/-- `M(x) ≤ P(x)`: the algorithmic prior dominates the semimeasure it normalises. -/
theorem M_le_algPrior (U : MonoMachine α) (x : List α) : M U x ≤ algPrior U x := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [algPrior_append_singleton]
    have hS := sum_M_append_singleton_le U x Finset.univ
    rcases eq_or_ne (∑ b, M U (x ++ [b])) 0 with h0 | h0
    · have : M U (x ++ [a]) = 0 := by
        simpa using (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ a)
      rw [this]
      exact zero_le
    · calc M U (x ++ [a]) = (∑ b, M U (x ++ [b])) * normCond U x a := by
            rw [normCond, ENNReal.mul_div_cancel h0 (sum_M_append_singleton_ne_top U x)]
        _ ≤ algPrior U x * normCond U x a := mul_le_mul_left (hS.trans ih) _

/-- The algorithmic prior is a semimeasure. -/
theorem sum_algPrior_append_singleton_le (U : MonoMachine α) (x : List α) :
    ∑ a, algPrior U (x ++ [a]) ≤ algPrior U x := by
  simp only [algPrior_append_singleton]
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (zero_le) (sum_normCond_le_one U x)

theorem algPrior_append_singleton_le (U : MonoMachine α) (x : List α) (a : α) :
    algPrior U (x ++ [a]) ≤ algPrior U x :=
  (Finset.single_le_sum (f := fun a => algPrior U (x ++ [a])) (fun _ _ => zero_le)
    (Finset.mem_univ a)).trans (sum_algPrior_append_singleton_le U x)

theorem algPrior_le_one (U : MonoMachine α) (x : List α) : algPrior U x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih => exact (algPrior_append_singleton_le U x a).trans ih

/-- For a universal machine over a nonempty alphabet the algorithmic prior is additive: it is a
probability measure on cylinders. -/
theorem Universal.sum_algPrior_append_singleton [Nonempty α] {U : MonoMachine α}
    (hU : Universal U) (x : List α) : ∑ a, algPrior U (x ++ [a]) = algPrior U x := by
  simp only [algPrior_append_singleton]
  rw [← Finset.mul_sum, sum_normCond, mul_one]
  obtain ⟨a⟩ := ‹Nonempty α›
  exact fun h => (hU.M_pos (x ++ [a])).ne' ((Finset.sum_eq_zero_iff.1 h) a (Finset.mem_univ a))

end SOA.Solomonoff
