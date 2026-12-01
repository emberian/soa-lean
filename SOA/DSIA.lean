import Mathlib

/-!
# D-SIA, distributional SIA (Armstrong, post III)

Armstrong's "III. Anthropic reasoning has issues with infinite worlds; D-SIA can fix this"
(`source/armstrong/wZFxgrQmA8Gfmw7AG.md`). Each world `w` carries a distribution `q w` over
agent types; D-SIA reweights the prior from `p(w)` to `p(w) / q_w²`, where `q_w² = ∑ₐ q_w(a)²`
is the Simpson index.

## Main results

* `simpson_uniform`, `dsiaPost_uniform`: uniform `q_w` on `n_w` types gives `q_w² = 1/n_w`,
  so D-SIA reduces to counting SIA (C-SIA).
* `simpson_prod`, `dsiaPost_refine`: invariance under even refinements, `(q × r)² = q² r²`.
* `sum_qObs_mul_anchorRatio`: the anchor ratio `D_w(O) = q_w(O) (q_w|O)² / q_w²` (early-anchor
  weight over late-anchor weight) satisfies `E_q[D] = ∑_O q_w(O) D_w(O) = 1` (Armstrong's
  footnote "ratioproof", verbatim); `anchorRatio_uniform`: `D` is identically `1` for uniform
  `q_w`; `anchorRatio_example`: not for general `q_w`.
* Delaying the anchor multiplies `w`'s weight by `1/D`, not `D`, and `E_q[1/D] ≠ 1` in general:
  on `q = (1/2, 1/4, 1/4)` it is `9/8` (`sum_qObs_mul_inv_anchorRatio_example`), and the world's
  total weight is `8/3` with the early anchor against `3` with the late one
  (`anchor_total_weights_example`). Armstrong's post III says delaying the anchor "doesn't change
  the expected weight on w"; what the footnote proves is `E_q[D] = 1`, which is not that claim
  (possibly a slip in the post).
* `sq_le_simpson_of_le`: `λ`-modal control bounds the reweighting by `1/λ²`.
* `simpson_tsum_pos`, `simpson_tsum_le_one`: for a distribution over countably many types,
  `q_w²` is a positive number at most `1`, so `1/q_w²` is finite even with infinitely many agents.
* `not_summable_csia_divergent`: C-SIA's divergent reweighting (`4ⁿ` copies with prior `2⁻ⁿ`).
* `dsiaPost_errors`: Infinite Sleeping Beauty with errors, tails gets exactly `2/(3 + ε²)`.
-/

namespace SOA.DSIA

open Finset

/-- The Simpson index `q² = ∑ₐ q(a)²`, the expected probability of the agent type. -/
def simpson {A : Type*} [Fintype A] (q : A → ℝ) : ℝ :=
  ∑ a, q a ^ 2

/-- D-SIA's posterior over worlds: `p(w)` reweighted to `p(w)/q_w²` and normalised. -/
noncomputable def dsiaPost {W A : Type*} [Fintype W] [Fintype A] (p : W → ℝ) (q : W → A → ℝ)
    (E : Finset W) : ℝ :=
  (∑ w ∈ E, p w / simpson (q w)) / ∑ w, p w / simpson (q w)

/-- The uniform distribution on a nonempty finite set of types `S`. -/
noncomputable def unif {A : Type*} (S : Finset A) [DecidableEq A] : A → ℝ :=
  fun a => if a ∈ S then 1 / S.card else 0

theorem simpson_uniform {A : Type*} [Fintype A] [DecidableEq A] {S : Finset A}
    (hS : S.Nonempty) : simpson (unif S) = 1 / S.card := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp only [simpson, unif, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

/-- **Uniform `q_w` gives C-SIA**: D-SIA weighs world `w` by `p(w) · n_w`. -/
theorem dsiaPost_uniform {W A : Type*} [Fintype W] [Fintype A] [DecidableEq A] (p : W → ℝ)
    (S : W → Finset A) (hS : ∀ w, (S w).Nonempty) (E : Finset W) :
    dsiaPost p (fun w => unif (S w)) E =
      (∑ w ∈ E, p w * (S w).card) / ∑ w, p w * (S w).card := by
  simp only [dsiaPost, simpson_uniform (hS _), div_div_eq_mul_div, div_one]

/-- `(q × r)² = q² r²`. -/
theorem simpson_prod {A B : Type*} [Fintype A] [Fintype B] (q : A → ℝ) (r : B → ℝ) :
    simpson (fun x : A × B => q x.1 * r x.2) = simpson q * simpson r := by
  simp only [simpson, mul_pow, Fintype.sum_prod_type, sum_mul_sum]

/-- **Even refinements change nothing**: splitting every agent type of every world by the same
distribution `r` leaves D-SIA's posterior unchanged. -/
theorem dsiaPost_refine {W A B : Type*} [Fintype W] [Fintype A] [Fintype B] (p : W → ℝ)
    (q : W → A → ℝ) (r : B → ℝ) (hr : simpson r ≠ 0) (E : Finset W) :
    dsiaPost p (fun w (x : A × B) => q w x.1 * r x.2) E = dsiaPost p q E := by
  simp only [dsiaPost, simpson_prod, div_mul_eq_div_div, ← sum_div]
  rw [div_div_div_cancel_right₀ hr]

/-! ### The anchor ratio -/

section Anchor

variable {A Ω : Type*} [Fintype A] [Fintype Ω] [DecidableEq Ω] (q : A → ℝ) (obs : A → Ω)

/-- `q(O)`: the probability of the types that observe `O`. -/
def qObs (o : Ω) : ℝ := ∑ a, if obs a = o then q a else 0

/-- `q²_O = ∑_{a observes O} q(a)²`. -/
def simpsonObs (o : Ω) : ℝ := ∑ a, if obs a = o then q a ^ 2 else 0

/-- The conditional distribution `q | O`. -/
noncomputable def condObs (o : Ω) : A → ℝ := fun a => if obs a = o then q a / qObs q obs o else 0

/-- Armstrong's ratio of early-anchor to late-anchor weight,
`D(O) = q(O) (q|O)² / q²`. -/
noncomputable def anchorRatio (o : Ω) : ℝ :=
  qObs q obs o * simpson (condObs q obs o) / simpson q

omit [Fintype Ω] in
theorem simpson_condObs (o : Ω) :
    simpson (condObs q obs o) = simpsonObs q obs o / qObs q obs o ^ 2 := by
  simp only [simpson, condObs, simpsonObs, ite_pow, div_pow, sum_div]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem sum_simpsonObs : ∑ o, simpsonObs q obs o = simpson q := by
  simp only [simpsonObs, simpson]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_ite_eq]; simp

omit [Fintype Ω] in
theorem simpsonObs_eq_zero_of_qObs {o : Ω} (hq : ∀ a, 0 ≤ q a) (h0 : qObs q obs o = 0) :
    simpsonObs q obs o = 0 := by
  have hz : ∀ a, obs a = o → q a = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun a _ => (by split_ifs <;> [exact hq a; exact le_rfl] :
      0 ≤ if obs a = o then q a else 0)).1 h0
    intro a ha; simpa [ha] using this a (mem_univ a)
  simp only [simpsonObs]
  refine sum_eq_zero fun a _ => ?_
  split_ifs with ha
  · simp [hz a ha]
  · rfl

/-- **`E_q[D] = 1`** (Armstrong's footnote "ratioproof"): with `D(O)` the ratio of early-anchor
weight to late-anchor weight, `∑_O q(O) D(O) = 1`. Delaying the anchor multiplies the weight by
`1/D(O)`, whose expectation is not `1` in general (`sum_qObs_mul_inv_anchorRatio_example`). -/
theorem sum_qObs_mul_anchorRatio (hq : ∀ a, 0 ≤ q a) (hs : simpson q ≠ 0) :
    ∑ o, qObs q obs o * anchorRatio q obs o = 1 := by
  have : ∀ o, qObs q obs o * anchorRatio q obs o = simpsonObs q obs o / simpson q := fun o => by
    rw [anchorRatio, simpson_condObs]
    by_cases h0 : qObs q obs o = 0
    · simp [h0, simpsonObs_eq_zero_of_qObs q obs hq h0]
    · field_simp
  rw [sum_congr rfl fun o _ => this o, ← sum_div, sum_simpsonObs, div_self hs]

omit [Fintype Ω] in
/-- **For uniform `q` (C-SIA) the anchor ratio is identically `1`** on every observation some
type makes. -/
theorem anchorRatio_uniform [DecidableEq A] {S : Finset A} (hS : S.Nonempty) (o : Ω)
    (ho : qObs (unif S) obs o ≠ 0) : anchorRatio (unif S) obs o = 1 := by
  set m : ℝ := ((S.filter fun a => obs a = o).card : ℝ)
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hcard :
      (univ.filter fun a => obs a = o ∧ a ∈ S).card = (S.filter fun a => obs a = o).card := by
    congr 1; ext a; simp [and_comm]
  have key : ∀ c : ℝ, (∑ a, if obs a = o then (if a ∈ S then c else 0) else 0) = m * c :=
      fun c => by
    rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, filter_filter, hcard]
  have hq : qObs (unif S) obs o = m * (1 / S.card) := key _
  have hsO : simpsonObs (unif S) obs o = m * (1 / S.card) ^ 2 := by
    rw [← key]; simp only [simpsonObs, unif]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hm : m ≠ 0 := by rw [hq] at ho; intro h; exact ho (by rw [h, zero_mul])
  rw [anchorRatio, simpson_condObs, hq, hsO, simpson_uniform hS]
  field_simp

end Anchor

/-- **The anchor ratio is not identically `1`**: `q = (1/2, 1/4, 1/4)` with the first type
observing `O₁` and the others `O₂` gives `D(O₁) = 4/3`. So D-SIA's answer depends on the anchor
(`E_q[D] = 1`, but the expected weight is not preserved:
`sum_qObs_mul_inv_anchorRatio_example`). -/
theorem anchorRatio_example :
    anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] false = 4 / 3 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three]
  norm_num

/-- `D(O₂) = 2/3` in the same example. -/
theorem anchorRatio_example_true :
    anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] true = 2 / 3 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three]
  norm_num

/-- **Delaying the anchor changes the expected weight** (Fable audit, 2026-11-30): delaying
multiplies the weight by `1/D(O)`, and for `q = (1/2, 1/4, 1/4)` its expectation under `q` is
`9/8`, not `1`. -/
theorem sum_qObs_mul_inv_anchorRatio_example :
    ∑ o : Bool, qObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o *
      (anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] o)⁻¹ = 9 / 8 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three]
  norm_num

/-- **The world's total weight depends on the anchor** (Fable audit, 2026-11-30): for
`q = (1/2, 1/4, 1/4)`, the early-anchor weight summed over observations is `1/q² = 8/3`, the
late-anchor weight `∑_O 1/(q|O)²` is `3`. -/
theorem anchor_total_weights_example :
    (∑ o : Bool, qObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o /
        simpson ![(1 : ℝ) / 2, 1 / 4, 1 / 4]) = 8 / 3 ∧
      (∑ o : Bool, (simpson (condObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o))⁻¹)
        = 3 := by
  constructor <;>
  · simp [condObs, simpson, qObs, Fin.sum_univ_three]
    norm_num

/-- **`λ`-modal control**: if some type has probability at least `λ ≥ 0`, then `q² ≥ λ²`, so the
reweighting `1/q²` is at most `1/λ²`. -/
theorem sq_le_simpson_of_le {A : Type*} [Fintype A] (q : A → ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    {a : A} (ha : lam ≤ q a) : lam ^ 2 ≤ simpson q :=
  (pow_le_pow_left₀ hl ha 2).trans
    (single_le_sum (f := fun a => q a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))

/-! ### Infinitely many agent types -/

/-- **`1/q²` is finite with infinitely many agent types**: for any probability distribution over
a countable set of types, `q² = ∑' q(a)²` is summable, positive, and at most `1`. -/
theorem simpson_tsum_pos {A : Type*} (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : Summable q)
    (h1 : ∑' a, q a = 1) : Summable (fun a => q a ^ 2) ∧ 0 < ∑' a, q a ^ 2 := by
  have hle : ∀ a, q a ≤ 1 := fun a => h1 ▸ hs.le_tsum a fun b _ => hq b
  have hsq : Summable (fun a => q a ^ 2) :=
    hs.of_nonneg_of_le (fun a => sq_nonneg _) fun a => by
      nlinarith [hq a, hle a]
  refine ⟨hsq, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, q a ≠ 0 := by
    by_contra h; push Not at h; simp [h] at h1
  exact lt_of_lt_of_le (by positivity) (hsq.le_tsum a fun b _ => sq_nonneg _)

theorem simpson_tsum_le_one {A : Type*} (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : Summable q)
    (h1 : ∑' a, q a = 1) : ∑' a, q a ^ 2 ≤ 1 := by
  have hle : ∀ a, q a ≤ 1 := fun a => h1 ▸ hs.le_tsum a fun b _ => hq b
  calc ∑' a, q a ^ 2 ≤ ∑' a, q a :=
        Summable.tsum_le_tsum (fun a => by nlinarith [hq a, hle a])
          (simpson_tsum_pos q hq hs h1).1 hs
    _ = 1 := h1

/-- **C-SIA's divergent reweighting** (post III, problem 1): world `n ≥ 1` with prior `2⁻ⁿ`
and `4ⁿ` copies gets SIA weight `2⁻ⁿ · 4ⁿ = 2ⁿ`, which is not summable, though the prior is. -/
theorem not_summable_csia_divergent :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) ∧ ¬ Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * 4 ^ n) := by
  refine ⟨summable_geometric_of_lt_one (by norm_num) (by norm_num), fun h => ?_⟩
  have : (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * 4 ^ n) = fun n => 2 ^ n := by
    ext n; rw [← mul_pow]; norm_num
  rw [this] at h
  have := h.tendsto_atTop_zero
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ (by norm_num)
  have := ge_of_tendsto' this h1
  norm_num at this

/-! ### Infinite Sleeping Beauty with errors -/

/-- Galaxy-density type distributions in Infinite Sleeping Beauty with errors. World `true` is
tails: room 1 with `1/2 + ε/2` (a fraction `ε` of galaxies are erroneous and have only room 1),
room 2 with `1/2 - ε/2`. World `false` is heads: everyone in room 1. -/
noncomputable def errorsQ (ε : ℝ) (w : Bool) : Fin 2 → ℝ :=
  if w then ![1 / 2 + ε / 2, 1 / 2 - ε / 2] else ![1, 0]

/-- **Infinite Sleeping Beauty with errors**: with a fair coin, D-SIA gives tails exactly
`2/(3 + ε²)`; `ε = 0` is the error-free `2/3`. -/
theorem dsiaPost_errors (ε : ℝ) :
    dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} = 2 / (3 + ε ^ 2) := by
  have h1 : simpson (errorsQ ε true) = (1 + ε ^ 2) / 2 := by
    simp [simpson, errorsQ, Fin.sum_univ_two]; ring
  have h0 : simpson (errorsQ ε false) = 1 := by simp [simpson, errorsQ, Fin.sum_univ_two]
  have hp : (0 : ℝ) < 1 + ε ^ 2 := by positivity
  simp only [dsiaPost, sum_singleton, Fintype.sum_bool, h0, h1]
  field_simp
  ring

/-- Armstrong's numbers for `ε = 10⁻¹²`: tails is within `10⁻²⁷` of `2/3 - 2.222 × 10⁻²⁵`. -/
theorem dsiaPost_errors_trillion :
    |dsiaPost (fun _ => 1 / 2) (errorsQ (1 / 10 ^ 12)) {true} - (2 / 3 - 2.222e-25)| < 1e-27 := by
  rw [dsiaPost_errors, abs_lt]; constructor <;> norm_num

end SOA.DSIA
