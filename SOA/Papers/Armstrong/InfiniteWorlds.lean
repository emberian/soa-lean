import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import SOA.Papers.Neal.Infinite
import SOA.Solomonoff.BridgeMixture

set_option autoImplicit false

/-!
# Infinite worlds: SIA, SSA, D-SIA and Kraft (Armstrong, post III)

Stuart Armstrong, "III. Anthropic reasoning has issues with infinite worlds; D-SIA can fix this",
LessWrong (2025), read at `source/armstrong/wZFxgrQmA8Gfmw7AG.md`; and Armstrong's SOA post §3.2
(`source/post.md`). FNC in infinite worlds (Neal 2006, arXiv:math/0608592, §6 and §7.2) is
`SOA.Papers.Neal.Infinite`, whose ratio tools and Armstrong's `4ᵐ`/`2⁻ᵐ` example this file reuses.

## D-SIA on finitely many worlds

Each world `w` carries a distribution `q w` over agent types; D-SIA reweights the prior from
`p(w)` to `p(w) / q_w²`, where `q_w² = ∑ₐ q_w(a)²` is the Simpson index.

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

## Infinite worlds

* **SIA** (post III, problem 1). `tendsto_countPost_trunc_zero`,
  `countPost_fourPowTrunc_tendsto_zero`: with infinite expected population SIA loses every
  bounded hypothesis along every truncation (no limit distribution; Armstrong's `4ⁿ`/`2⁻ⁿ`
  example).
* **Windows** (post III, problem 2). `countPost_window`, `ssaPost_window`,
  `window_answers_differ`, `countPost_window_scale`, `mem_window_eventually`: on exhausting
  windows of Infinite Sleeping Beauty SIA gives heads `α/(2α+β)` and SSA (room 1)
  `(α+β)/(2α+β)`, so the same infinite world gives different answers depending on the
  exhaustion. The dependence appears only for windows that split galaxies (`α ≠ β`); every
  exhaustion by whole galaxies gives SIA `1/3`.
* **D-SIA in the infinite world.** `errorsQ_window`, `dsiaPost_errors_mem`: D-SIA's answer for
  Infinite Sleeping Beauty lies in `[1/2, 2/3]` and is `2/3` exactly at `ε = 0`.
  `lintegral_dsiaW_le`: modal control bounds the total by `1/λ²`. `lamStar_sum`,
  `lamStar_mode_ge`, `lamStar_of_le`, `simpson_le_lamStar`: Armstrong's `λ ⋆ q` is a modally
  controlled distribution, equal to `q` for small `λ`, approximating from below.
  `tendsto_dsiaPostC_lamStar`: the approximations converge when D-SIA is finite;
  `tendsto_dsiaPostC_lamStar_zero` with `dsia_fourPow`: when it is not, every world's
  probability tends to `0`.
* **Complete per-world codes = census, by construction** (cf. post §3.2). `tjoint_le`: a bridge
  obeying Kraft's inequality gives no world more than its prior. `tjoint_copied`,
  `tjoint_copied_same`: with a complete code for the copy index (`∑ c = 1`), one world, `n`
  copies and infinitely many copies get the same weight; this is the census, assumed through
  the code. Kraft alone does not give it: one shared prefix code for addresses obeys Kraft in
  every world and gives an infinite world `2/3` against a one-observer world from a `1/2`
  prior (`sharedAddr_post`). `tjoint_copied_one_eq_top`: SIA's weight-one-per-copy bridge breaks
  Kraft and gives infinite weight.

## Fidelity

* Armstrong's footnote proves `E_q[D] = 1` (`sum_qObs_mul_anchorRatio`), but the post claims
  that delaying the anchor "doesn't change the expected weight on w"; delaying multiplies by
  `1/D`, and `E_q[1/D] = 9/8` on `(1/2, 1/4, 1/4)` (`sum_qObs_mul_inv_anchorRatio_example`).
  This looks like a slip in the post.
* Armstrong says the `λ ⋆ q` approximations converge to D-SIA; proved under the hypothesis that
  D-SIA is finite and nonzero (`tendsto_dsiaPostC_lamStar`). The hypothesis is necessary:
  his own divergent example has infinite D-SIA weight and every world's probability tends to
  `0` (`dsia_fourPow`, the non-vacuity instance of `tendsto_dsiaPostC_lamStar_zero`).
* §3.2's "SOA is indifferent to population" is not derived from Kraft: `sharedAddr_post` is the
  counterexample, `tjoint_copied_same` the census-by-construction statement.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Papers.Armstrong.InfiniteWorlds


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

/-- **Delaying the anchor changes the expected weight**: delaying
multiplies the weight by `1/D(O)`, and for `q = (1/2, 1/4, 1/4)` its expectation under `q` is
`9/8`, not `1`. -/
theorem sum_qObs_mul_inv_anchorRatio_example :
    ∑ o : Bool, qObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o *
      (anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] o)⁻¹ = 9 / 8 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three]
  norm_num

/-- **The world's total weight depends on the anchor**: for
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


/-! ## Infinite worlds -/

open SOA.Papers.Neal.FNC

variable {W : Type*} [MeasurableSpace W]

/-! ### SIA in infinite worlds (post III, problem 1) -/

/-- **SIA, by contrast, loses every hypothesis whose population stays bounded.** If the
truncated counts `a k` converge to populations with infinite expected size (`∫ n = ∞`: an
infinite world of positive prior, or Armstrong's finite worlds with `4ⁿ` people and prior
`2⁻ⁿ`), every event whose truncated SIA weight stays bounded gets SIA probability `→ 0`, for
every truncation scheme. -/
theorem tendsto_countPost_trunc_zero (μ : Measure W) {n : W → ℕ∞} {a : ℕ → W → ℕ}
    (ha : ∀ k, Measurable (a k)) (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w)))
    (hinf : ∫⁻ w, (n w : ℝ≥0∞) ∂μ = ∞) {E : Set W} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hE : ∀ k, ∫⁻ w in E, (a k w : ℝ≥0∞) ∂μ ≤ C) :
    Tendsto (fun k => countPost μ (a k) E) atTop (𝓝 0) := by
  refine tendsto_ratio_zero μ (F := fun k w => (a k w : ℝ≥0∞)) (f := fun w => (n w : ℝ≥0∞))
    (fun k => (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp (ha k)) (fun w => ?_)
    hinf hC hE
  have := (ENat.continuous_toENNReal.tendsto _).comp (hlim w)
  simpa [Function.comp_def] using this

/-- Truncation of Armstrong's example at world `k`: worlds beyond `k` are dropped. -/
def fourPowTrunc (k m : ℕ) : ℕ := if m ≤ k then 4 ^ m else 0

/-- **Armstrong's divergent reweighting, for SIA**: along the truncations, every world's SIA
probability tends to `0`, so SIA has no limit distribution although every world is finite. -/
theorem countPost_fourPowTrunc_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k => countPost halvingPrior (fourPowTrunc k) {m₀}) atTop (𝓝 0) := by
  refine tendsto_countPost_trunc_zero halvingPrior (n := fun m => (fourPow m : ℕ∞))
    (fun _ => measurable_of_countable _) (fun m => ?_) (by simpa using lintegral_fourPow)
    (C := 4 ^ m₀ * halvingPrior {m₀})
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) fun k => ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    simp [fourPowTrunc, hk, fourPow]
  · rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun m hm => ?_
    rw [Set.mem_singleton_iff] at hm
    subst hm
    unfold fourPowTrunc; split_ifs <;> simp

/-! ## SIA, SSA and D-SIA in Infinite Sleeping Beauty (Armstrong, post III) -/

/-- SSA with reference class `R w`, for the evidence "I am `o`": each world's prior weight is
split evenly over `R w`. -/
noncomputable def ssaPost {O : Type*} [DecidableEq O] (μ : Measure W) (R : W → Finset O) (o : O)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ) /
    ∫⁻ w, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ

section InfiniteBeauty

/-- An agent of Infinite Sleeping Beauty: `(galaxy, room)`, with room `false` = room 1. -/
abbrev Agent := ℕ × Bool

/-- Heads (`true`): every galaxy has a Beauty in room 1 only; tails: in both rooms. -/
def isbAlive (w : Bool) (x : Agent) : Prop := w = false ∨ x.2 = false

instance (w : Bool) (x : Agent) : Decidable (isbAlive w x) := by unfold isbAlive; infer_instance

/-- A finite window of the infinite world: room 1 of the first `a` galaxies and room 2 of the
first `b`. Every agent lies in all large enough windows of the family `a = α(k+1)`,
`b = β(k+1)` (`mem_window_eventually`). -/
def window (a b : ℕ) : Finset Agent := range a ×ˢ {false} ∪ range b ×ˢ {true}

/-- The Beauties of world `w` inside the window. -/
def isbRef (a b : ℕ) (w : Bool) : Finset Agent := (window a b).filter (isbAlive w)

theorem isbRef_true (a b : ℕ) : isbRef a b true = range a ×ˢ {false} := by
  ext x; rcases x with ⟨g, r⟩; cases r <;> simp [isbRef, window, isbAlive]

theorem isbRef_false (a b : ℕ) : isbRef a b false = window a b := by
  ext x; simp [isbRef, isbAlive]

theorem card_isbRef_true (a b : ℕ) : (isbRef a b true).card = a := by
  simp [isbRef_true]

theorem card_isbRef_false (a b : ℕ) : (isbRef a b false).card = a + b := by
  rw [isbRef_false, window, card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; rintro ⟨g, r⟩ h1 h2; simp_all

/-- The windows `α(k+1) × β(k+1)` exhaust the infinite population. -/
theorem mem_window_eventually {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (x : Agent) :
    ∀ᶠ k in atTop, x ∈ window (α * (k + 1)) (β * (k + 1)) := by
  filter_upwards [eventually_ge_atTop x.1] with k hk
  rcases x with ⟨g, r⟩
  have h1 : g < α * (k + 1) := by nlinarith
  have h2 : g < β * (k + 1) := by nlinarith
  cases r <;> simp [window, h1, h2]

theorem inv_div_inv_add {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ∞) (hy0 : y ≠ 0) (hyt : y ≠ ∞) :
    x⁻¹ / (x⁻¹ + y⁻¹) = y / (x + y) := by
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hxyt : x * y ≠ ∞ := ENNReal.mul_ne_top hxt hyt
  rw [← ENNReal.mul_div_mul_left _ _ hxy0 hxyt, mul_add, mul_comm x y, mul_assoc,
    ENNReal.mul_inv_cancel hx0 hxt, mul_one, mul_comm y x, mul_assoc,
    ENNReal.mul_inv_cancel hy0 hyt, mul_one, add_comm]

/-- **SIA on a window**: `a` heads-Beauties against `a + b` tails-Beauties give heads
`a/(2a + b)`. Along the exhausting windows `α(k+1) × β(k+1)` this is the constant
`α/(2α + β)`: every rational in `(0, 1/2)` is the SIA "answer" for the *same* infinite world,
depending only on how it is exhausted (post III, problem 2). The dependence needs windows that
split galaxies (`α ≠ β`); exhausting by whole galaxies (`α = β`) always gives `1/3`. -/
theorem countPost_window (a b : ℕ) :
    countPost (uniform Bool) (fun w => (isbRef a b w).card) {true} =
      (a : ℝ≥0∞) / (2 * a + b) := by
  rw [countPost_bool, card_isbRef_true, card_isbRef_false]
  push_cast; ring_nf

/-- **SSA on a window**, reference class "the Beauties", for "I am the Beauty in room 1 of
galaxy 0": heads `(a + b)/(2a + b)`; along exhausting windows any rational in `(1/2, 1)`.
SSA's `|D|/|C|` ratios are `1/∞` in the infinite world, and their truncations depend on the
exhaustion. -/
theorem ssaPost_window {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ssaPost (uniform Bool) (isbRef a b) ((0 : ℕ), false) {true} =
      ((a + b : ℕ) : ℝ≥0∞) / (2 * a + b) := by
  have hmem : ∀ w, ((0 : ℕ), false) ∈ isbRef a b w := fun w => by
    cases w
    · rw [isbRef_false]; simp [window, ha]
    · rw [isbRef_true]; simp [ha]
  rw [ssaPost, lintegral_singleton, lintegral_fintype]
  simp only [hmem, ↓reduceIte, Fintype.sum_bool, uniform_singleton, Fintype.card_bool,
    card_isbRef_true, card_isbRef_false, ← add_mul]
  rw [ENNReal.mul_div_mul_right _ _ (by simp) (by simp),
    inv_div_inv_add (by exact_mod_cast ha.ne') (by simp) (by simp; omega) (by simp)]
  push_cast; ring_nf

/-- The galaxy pairing `α = β` gives SIA `1/3` and SSA (room 1) `2/3`; `α = 2β` gives `2/5` and
`3/5`. The infinite world alone does not determine either theory's answer once windows that split
galaxies are allowed; every exhaustion by whole galaxies gives the `α = β` values. -/
theorem window_answers_differ :
    countPost (uniform Bool) (fun w => (isbRef 1 1 w).card) {true} = 3⁻¹ ∧
      countPost (uniform Bool) (fun w => (isbRef 2 1 w).card) {true} = 2 / 5 ∧
      ssaPost (uniform Bool) (isbRef 1 1) ((0 : ℕ), false) {true} = 2 / 3 ∧
      ssaPost (uniform Bool) (isbRef 2 1) ((0 : ℕ), false) {true} = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countPost_window]; norm_num
  · rw [countPost_window]; norm_num
  · rw [ssaPost_window one_pos]; norm_num
  · rw [ssaPost_window two_pos]; norm_num

/-- The scaled windows give the same answer at every stage `k`, so each scale is an
exhaustion with its own SIA limit. -/
theorem countPost_window_scale (α β k : ℕ) :
    countPost (uniform Bool) (fun w => (isbRef (α * (k + 1)) (β * (k + 1)) w).card)
      {true} = countPost (uniform Bool) (fun w => (isbRef α β w).card) {true} := by
  rw [countPost_window, countPost_window]
  push_cast
  rw [show (2 : ℝ≥0∞) * (α * (k + 1)) + β * (k + 1) = (k + 1) * (2 * α + β) by ring,
    show (α : ℝ≥0∞) * (k + 1) = (k + 1) * α by ring]
  exact ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)

end InfiniteBeauty

/-! ## D-SIA (Armstrong, post III) in infinite worlds -/

section DSIA

/-- **Window frequencies in the form of the "errors" distribution** (a reparametrisation). The
room frequencies of `window a b` in the tails world, `(a/(a+b), b/(a+b))`, are `errorsQ ε true`
with `ε = (a - b)/(a + b)`. Armstrong aggregates by density, which on the error-free world gives
`a = b`, i.e. `ε = 0`, uniquely; windows with `a ≠ b` split galaxies and are not density
aggregations. -/
theorem errorsQ_window {a b : ℕ} (h : 0 < a + b) :
    errorsQ (((a : ℝ) - b) / (a + b)) true = ![(a : ℝ) / (a + b), (b : ℝ) / (a + b)] := by
  have hab : (a : ℝ) + b ≠ 0 := by exact_mod_cast h.ne'
  ext i; fin_cases i <;> simp [errorsQ] <;> field_simp <;> ring

/-- **D-SIA on Infinite Sleeping Beauty with room-1 frequency `(1 + ε)/2` lies in
`[1/2, 2/3]`**: tails gets `2/(3 + ε²)` (`dsiaPost_errors`), at least `1/2` and at most
`2/3`, with `2/3` exactly at `ε = 0`. Armstrong's density aggregation of the error-free world is
`ε = 0`; values below `2/3` arise only from genuine errors or from non-density windows
(`errorsQ_window` with `a ≠ b`); the latter he excludes. C-SIA's window answers range over all of
`(1/2, 1)` for tails (`countPost_window`), again only for windows splitting galaxies. -/
theorem dsiaPost_errors_mem {ε : ℝ} (h : ε ^ 2 ≤ 1) :
    1 / 2 ≤ dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ∧
      dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ≤ 2 / 3 ∧
      (dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} = 2 / 3 ↔ ε = 0) := by
  rw [dsiaPost_errors]
  have h0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · constructor
    · intro h2
      rw [div_eq_div_iff (by positivity) (by norm_num)] at h2
      have : ε ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · rintro rfl; norm_num

/-! ### Modal control -/

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- A modal (most probable) type of `q`. -/
noncomputable def mode (q : A → ℝ) : A := (exists_max_image univ q univ_nonempty).choose

omit [DecidableEq A] in
theorem le_mode (q : A → ℝ) (a : A) : q a ≤ q (mode q) :=
  (exists_max_image univ q univ_nonempty).choose_spec.2 a (mem_univ a)

/-- Armstrong's `λ ⋆ q`: if the modal type has probability below `λ`, raise it to `λ` and scale
the others by `C = (1 - λ)/(1 - q(mode))`. -/
noncomputable def lamStar (lam : ℝ) (q : A → ℝ) : A → ℝ :=
  if lam ≤ q (mode q) then q
  else fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a

omit [Nonempty A] in
theorem simpson_eq_mode_add (f : A → ℝ) (m : A) :
    simpson f = f m ^ 2 + ∑ a ∈ univ.erase m, f a ^ 2 := by
  rw [simpson, ← add_sum_erase _ _ (mem_univ m)]

/-- `λ ⋆ q` is modally controlled: its modal value is at least `λ` (when `λ ≤ 1`... and in
fact whenever it changes `q`). -/
theorem lamStar_mode_ge (lam : ℝ) (q : A → ℝ) : lam ≤ lamStar lam q (mode q) := by
  unfold lamStar; split_ifs with h
  · exact h
  · simp

/-- `λ ⋆ q = q` once `λ` is below the modal probability: the approximation is eventually exact
in every world as `λ → 0`. -/
theorem lamStar_of_le {lam : ℝ} {q : A → ℝ} (h : lam ≤ q (mode q)) : lamStar lam q = q := by
  simp [lamStar, h]

theorem lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) :
    lamStar lam q = fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a := by
  simp [lamStar, not_le.mpr h]

theorem sum_lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) (g : ℝ → ℝ) :
    ∑ a, g (lamStar lam q a) =
      g lam + ∑ a ∈ univ.erase (mode q), g ((1 - lam) / (1 - q (mode q)) * q a) := by
  rw [← add_sum_erase _ _ (mem_univ (mode q)), lamStar_of_lt h]
  congr 1
  · simp
  · exact sum_congr rfl fun a ha => by simp [ne_of_mem_erase ha]

/-- `λ ⋆ q` is a probability distribution. -/
theorem lamStar_sum {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq1 : ∑ a, q a = 1) :
    ∑ a, lamStar lam q a = 1 := by
  by_cases h : lam ≤ q (mode q)
  · rw [lamStar_of_le h, hq1]
  push Not at h
  have hm1 : q (mode q) < 1 := h.trans_le hl
  have hrest : ∑ a ∈ univ.erase (mode q), q a = 1 - q (mode q) := by
    rw [← hq1, ← add_sum_erase _ _ (mem_univ (mode q))]; ring
  have := sum_lamStar_of_lt h id
  simp only [id] at this
  rw [this]
  simp only [← mul_sum, hrest, div_mul_cancel₀ _ (show 1 - q (mode q) ≠ 0 by linarith)]
  ring

/-- **`λ ⋆ q` approximates from below**: its D-SIA reweighting `1/(λ⋆q)²` never exceeds
`1/q²`, because `(λ⋆q)² ≥ q²`. -/
theorem simpson_le_lamStar {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) : simpson q ≤ simpson (lamStar lam q) := by
  by_cases h : lam ≤ q (mode q)
  · rw [lamStar_of_le h]
  push Not at h
  have hlam : simpson (lamStar lam q) =
      lam ^ 2 + ((1 - lam) / (1 - q (mode q))) ^ 2 * ∑ a ∈ univ.erase (mode q), q a ^ 2 := by
    rw [simpson, sum_lamStar_of_lt h (· ^ 2)]
    simp only [mul_pow, ← mul_sum]
  rw [hlam]
  set m := q (mode q) with hm
  have hm1 : m < 1 := h.trans_le hl
  have hm0 : 0 ≤ m := hq _
  set S := ∑ a ∈ univ.erase (mode q), q a ^ 2
  have hT : ∑ a ∈ univ.erase (mode q), q a = 1 - m := by
    rw [← hq1, ← add_sum_erase _ _ (mem_univ (mode q))]; ring
  have hS : S ≤ m * (1 - m) := by
    calc S ≤ ∑ a ∈ univ.erase (mode q), m * q a :=
          sum_le_sum fun a _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (le_mode q a) (hq a)
      _ = m * (1 - m) := by rw [← mul_sum, hT]
  set C := (1 - lam) / (1 - m) with hC
  rw [simpson_eq_mode_add _ (mode q)]
  have h1m : 0 < 1 - m := by linarith
  have hC0 : 0 ≤ C := div_nonneg (by linarith) h1m.le
  have hC1 : C ≤ 1 := (div_le_one h1m).mpr (by linarith)
  -- `(1 - C²) S ≤ (1 - C²) m (1 - m) ≤ λ² - m²`
  have key : (1 - C ^ 2) * (m * (1 - m)) ≤ lam ^ 2 - m ^ 2 := by
    have hCm : C * (1 - m) = 1 - lam := by rw [hC, div_mul_cancel₀ _ h1m.ne']
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr h.le), hCm]
  have hCC : 0 ≤ 1 - C ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hS hCC]

omit [DecidableEq A] in
theorem mode_pos {q : A → ℝ} (hq1 : ∑ a, q a = 1) : 0 < q (mode q) := by
  by_contra h
  push Not at h
  have : ∑ a, q a ≤ 0 := sum_nonpos fun a _ => (le_mode q a).trans h
  linarith

omit [DecidableEq A] in
theorem simpson_pos {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) : 0 < simpson q :=
  lt_of_lt_of_le (pow_pos (mode_pos hq1) 2) (sq_le_simpson_of_le q (hq _) le_rfl)

/-! ### D-SIA over countably many worlds -/

variable [MeasurableSingletonClass W] [Countable W] {B : W → Type*} [∀ w, Fintype (B w)]
  [∀ w, Nonempty (B w)] [∀ w, DecidableEq (B w)]

/-- D-SIA's weight of world `w` (world `w` has its own finite set of agent types `B w`):
prior `p w` times `1/q_w²`. -/
noncomputable def dsiaW (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (w : W) : ℝ≥0∞ :=
  p w * ENNReal.ofReal (simpson (q w))⁻¹

/-- D-SIA's posterior over countably many worlds, `Σ_{w ∈ E} p(w)/q_w² / Σ_w p(w)/q_w²`
(integrals against counting measure are sums, `lintegral_count`). -/
noncomputable def dsiaPostC (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, dsiaW p q w ∂Measure.count) / ∫⁻ w, dsiaW p q w ∂Measure.count

omit [∀ w, Nonempty (B w)] [∀ w, DecidableEq (B w)] [MeasurableSingletonClass W]
  [Countable W] in
/-- **Modal control makes D-SIA well defined for every prior** (Armstrong): if every world has
a type of probability at least `λ > 0`, the total D-SIA weight is at most `1/λ²` times the
total prior. -/
theorem lintegral_dsiaW_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hmod : ∀ w, ∃ a, lam ≤ q w a) :
    ∫⁻ w, dsiaW p q w ∂Measure.count ≤ (∫⁻ w, p w ∂Measure.count) * ENNReal.ofReal (lam ^ 2)⁻¹ := by
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  unfold dsiaW
  gcongr p w * ENNReal.ofReal ?_
  obtain ⟨a, ha⟩ := hmod w
  exact inv_anti₀ (by positivity) (sq_le_simpson_of_le _ hl.le ha)

omit [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W] in
/-- The `λ ⋆ q` weights are below the D-SIA weights and eventually equal to them as `λ → 0`. -/
theorem dsiaW_lamStar_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) {lam : ℝ} (hl : lam ≤ 1) (w : W) :
    dsiaW p (fun w => lamStar lam (q w)) w ≤ dsiaW p q w := by
  unfold dsiaW
  gcongr p w * ENNReal.ofReal ?_
  exact inv_anti₀ (simpson_pos (hq w) (hq1 w)) (simpson_le_lamStar hl (hq w) (hq1 w))

/-- **Armstrong's approximation from below.** Replace every `q_w` by `λ ⋆ q_w` (each stage is
modally controlled, so well defined by `lintegral_dsiaW_le`) and let `λ → 0⁺`. If D-SIA is
well defined for the original `q` (finite nonzero total), the approximations converge to it. -/
theorem tendsto_dsiaPostC_lamStar {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hfin : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ ∞)
    (hpos : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ 0) (E : Set W) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0)
      (𝓝 (dsiaPostC p q E)) := by
  have hev1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  refine tendsto_ratio_of_dominated (l := 𝓝[>] (0 : ℝ)) Measure.count
    (F := fun lam w => if lam ≤ 1 then dsiaW p (fun w => lamStar lam (q w)) w else dsiaW p q w)
    (fun _ => measurable_of_countable _) (fun lam w => ?_) (fun w => ?_) hfin hpos E
    |>.congr' ?_
  · split_ifs with h
    · exact dsiaW_lamStar_le hq hq1 h w
    · exact le_rfl
  · refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ q w (mode (q w)) :=
      nhdsWithin_le_nhds (ge_mem_nhds (mode_pos (hq1 w)))
    filter_upwards [this, hev1] with lam h h1
    simp only [h1, ↓reduceIte, dsiaW, lamStar_of_le h]
  · filter_upwards [hev1] with lam h1
    simp only [dsiaPostC, h1, ↓reduceIte]

/-- **When D-SIA itself diverges, the approximations do not converge to a distribution**:
every set of worlds with finite D-SIA weight loses all its probability as `λ → 0⁺`. -/
theorem tendsto_dsiaPostC_lamStar_zero {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hinf : ∫⁻ w, dsiaW p q w ∂Measure.count = ∞) {E : Set W}
    (hE : ∫⁻ w in E, dsiaW p q w ∂Measure.count ≠ ∞) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0) (𝓝 0) := by
  have hev1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  refine tendsto_ratio_zero (l := 𝓝[>] (0 : ℝ)) Measure.count
    (F := fun lam w => if lam ≤ 1 then dsiaW p (fun w => lamStar lam (q w)) w else dsiaW p q w)
    (fun _ => measurable_of_countable _) (fun w => ?_) hinf (E := E) hE (fun lam => ?_)
    |>.congr' ?_
  · refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ q w (mode (q w)) :=
      nhdsWithin_le_nhds (ge_mem_nhds (mode_pos (hq1 w)))
    filter_upwards [this, hev1] with lam h h1
    simp only [h1, ↓reduceIte, dsiaW, lamStar_of_le h]
  · refine lintegral_mono fun w => ?_
    split_ifs with h
    · exact dsiaW_lamStar_le hq hq1 h w
    · exact le_rfl
  · filter_upwards [hev1] with lam h1
    simp only [dsiaPostC, h1, ↓reduceIte]

/-- **Armstrong's divergent example defeats D-SIA too** (he says so: uniform `q_w` is C-SIA).
World `m` (prior `2⁻ᵐ`) has `4ᵐ` equiprobable types, so its D-SIA weight is `2ᵐ`; the total
is infinite, and the modally controlled approximations `λ ⋆ q` lose every world's probability
as `λ → 0⁺`. This is the non-vacuity instance for `tendsto_dsiaPostC_lamStar_zero`. -/
theorem dsia_fourPow :
    ∫⁻ m, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
        ∂Measure.count = ∞ ∧
      ∀ m₀ : ℕ, Tendsto (fun lam => dsiaPostC (fun m : ℕ => 2⁻¹ ^ m)
        (fun m => lamStar lam (unif (univ : Finset (Fin (4 ^ m))))) {m₀}) (𝓝[>] 0) (𝓝 0) := by
  have hw : ∀ m : ℕ, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
      = 2 ^ m := fun m => by
    rw [dsiaW, simpson_uniform univ_nonempty, card_univ, Fintype.card_fin, one_div, inv_inv,
      Nat.cast_pow, ENNReal.ofReal_pow (by norm_num), Nat.cast_ofNat, ENNReal.ofReal_ofNat,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow, one_mul]
  have hinf : ∫⁻ m, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
      ∂Measure.count = ∞ := by
    simp only [lintegral_count, hw]
    rw [ENNReal.tsum_geometric, tsub_eq_zero_of_le one_le_two, ENNReal.inv_zero]
  have hq : ∀ (m : ℕ) (a : Fin (4 ^ m)), 0 ≤ unif (univ : Finset (Fin (4 ^ m))) a :=
    fun m a => by simp [unif]
  have hq1 : ∀ m : ℕ, ∑ a, unif (univ : Finset (Fin (4 ^ m))) a = 1 := fun m => by
    simp [unif]
  refine ⟨hinf, fun m₀ => tendsto_dsiaPostC_lamStar_zero hq hq1 hinf ?_⟩
  rw [lintegral_singleton, hw]
  simp

end DSIA

/-! ## Complete per-world codes = census, by construction (cf. post §3.2)

With a complete code for the copy index in each world, copies cash out only through what they
observe (`tjoint_copied_same`). This is the census bridge, chosen through the code; it is not
derived from Kraft's inequality and does not confirm Stuart's §3.2: a single prefix code for
addresses shared by all worlds obeys Kraft and favours the infinite world (`sharedAddr_post`).
-/

section SOA

variable {O H : Type*}

/-- `P_L`-weight of "world in `E`, output stream begins with `h`" for a bridge over countably
many candidate observers (`SOA.Solomonoff.Bridge.joint` with a sum over all observers). -/
noncomputable def tjoint (μ : Measure W) (b : SOA.Solomonoff.Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑' o, b.sel w o * K o h ∂μ

theorem tjoint_eq_joint [Fintype O] (μ : Measure W) (b : SOA.Solomonoff.Bridge W O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) : tjoint μ b K h E = SOA.Solomonoff.Bridge.joint μ b K h E := by
  simp only [tjoint, SOA.Solomonoff.Bridge.joint, tsum_fintype]

/-- **No population, finite or infinite, gives a world more than its prior.** A bridge is a set
of programs reading the world, so its weights on the observers of one world obey Kraft's
inequality, `∑ₒ sel w o ≤ 1`; with life weights at most `1` the `P_L`-weight of any event is at
most its prior. This is an upper bound only; it does not make population irrelevant
(`sharedAddr_post`). -/
theorem tjoint_le (μ : Measure W) (b : SOA.Solomonoff.Bridge W O) (hb : ∀ w, ∑' o, b.sel w o ≤ 1)
    (K : O → H → ℝ≥0∞) (h : H) (hK : ∀ o, K o h ≤ 1) (E : Set W) : tjoint μ b K h E ≤ μ E := by
  calc tjoint μ b K h E ≤ ∫⁻ _ in E, 1 ∂μ := lintegral_mono fun w =>
        (tsum_le_tsum fun o => mul_le_of_le_one_right' (hK o)).trans (hb w)
    _ = μ E := setLIntegral_one E

/-- The world copied once for each index `i : I` (`I` finite or countably infinite), with a
code of weight `c i` for the copy index. -/
noncomputable def copied {I : Type*} (c : I → ℝ≥0∞) (b : SOA.Solomonoff.Bridge W O) :
    SOA.Solomonoff.Bridge W (I × O) :=
  ⟨fun w io => c io.1 * b.sel w io.2⟩

/-- **Copies cash out only through observations.** If copy `i`'s observers live `K i`, the
copied world's weight is the code-weighted average of the single world's weights: the
population enters only through what the copies observe. -/
theorem tjoint_copied {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    (c : I → ℝ≥0∞) (b : SOA.Solomonoff.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : I → O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.1 io.2) h E = ∑' i, c i * tjoint μ b (K i) h E := by
  have hm : ∀ i, Measurable fun w => ∑' o, b.sel w o * K i o h := fun i =>
    Measurable.tsum fun o => (hb o).mul_const _
  have hsplit : ∀ w, ∑' io : I × O, c io.1 * b.sel w io.2 * K io.1 io.2 h =
      ∑' i, c i * ∑' o, b.sel w o * K i o h := fun w => by
    rw [tsum_prod (f := fun i o => c i * b.sel w o * K i o h)]
    exact tsum_congr fun i => by rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun o => by ring
  simp only [tjoint, copied, hsplit]
  rw [lintegral_tsum fun i => ((hm i).const_mul _).aemeasurable]
  exact tsum_congr fun i => lintegral_const_mul _ (hm i)

/-- **Complete copy codes give the single world's weight (census by construction)**, when
the copies observe alike: with any complete code for the copy index (`∑ c = 1`; e.g. `1/n` for
`n` copies, `2^{-(i+1)}` for infinitely many) the weight equals the single world's, for every
event and history. This is `tjoint_copied` with `∑ c = 1`; it is assumed through the code, not
derived from Kraft (`sharedAddr_post`). -/
theorem tjoint_copied_same {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    {c : I → ℝ≥0∞} (hc : ∑' i, c i = 1) (b : SOA.Solomonoff.Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.2) h E = tjoint μ b K h E := by
  rw [tjoint_copied μ c b hb (fun _ => K), ENNReal.tsum_mul_right, hc, one_mul]

/-- A complete code for infinitely many copies: `2^{-(i+1)}`. -/
theorem tsum_halves : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **SIA's bridge is not a program**: weight `1` on every one of infinitely many copies breaks
Kraft's inequality and gives the copied world infinite weight whenever the single world has
positive weight. -/
theorem tjoint_copied_one_eq_top {I : Type*} [Countable I] [Infinite I] [Countable O]
    (μ : Measure W) (b : SOA.Solomonoff.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) (hpos : tjoint μ b K h E ≠ 0) :
    tjoint μ (copied (fun _ : I => 1) b) (fun io => K io.2) h E = ∞ := by
  rw [tjoint_copied μ _ b hb (fun _ => K), ENNReal.tsum_mul_right,
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
    ENNReal.top_mul hpos]

example {I : Type*} [Countable I] [Countable O] (μ : Measure W) (b : SOA.Solomonoff.Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied (fun i : ℕ => 2⁻¹ ^ (i + 1)) b) (fun io => K io.2) h E = tjoint μ b K h E :=
  tjoint_copied_same μ tsum_halves b hb K h E

/-! ### A Kraft bridge that is not a census -/

/-- One prefix code for observer addresses (address `o` costs `o + 1` bits), shared by both
worlds. World `false` has one observer (address `0`), world `true` infinitely many. -/
noncomputable def sharedAddr : SOA.Solomonoff.Bridge Bool ℕ :=
  ⟨fun w o => if w = true ∨ o = 0 then 2⁻¹ ^ (o + 1) else 0⟩

theorem tsum_sharedAddr_true : ∑' o, sharedAddr.sel true o = 1 := by
  simpa [sharedAddr] using tsum_halves

theorem tsum_sharedAddr_false : ∑' o, sharedAddr.sel false o = 2⁻¹ := by
  have : ∀ o : ℕ, sharedAddr.sel false o = if o = 0 then 2⁻¹ else 0 := fun o => by
    by_cases h : o = 0 <;> simp [sharedAddr, h]
  simp only [this, tsum_ite_eq]

/-- `sharedAddr` obeys Kraft's inequality in every world (`tjoint_le`'s hypothesis). -/
theorem tsum_sharedAddr_le_one (w : Bool) : ∑' o, sharedAddr.sel w o ≤ 1 := by
  cases w
  · rw [tsum_sharedAddr_false]; exact ENNReal.inv_le_one.mpr one_le_two
  · rw [tsum_sharedAddr_true]

/-- **Kraft does not make population irrelevant**: with all observers observing alike and equal
priors, the shared address code gives the infinite world weight `1` and the one-observer world
`1/2`, so the infinite world has posterior `2/3`. -/
theorem sharedAddr_post :
    tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} = 1 ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} /
        (tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} +
          tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false}) = 2 / 3 := by
  have ht : tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} = 1 := by
    simp only [tjoint, mul_one, lintegral_singleton, tsum_sharedAddr_true, Measure.count_singleton]
  have hf : tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ := by
    simp only [tjoint, mul_one, lintegral_singleton, tsum_sharedAddr_false,
      Measure.count_singleton]
  refine ⟨ht, hf, ?_⟩
  rw [ht, hf, ← ENNReal.toReal_eq_toReal_iff' (by simp)
    (by simp [ENNReal.div_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add]

end SOA

#print axioms tendsto_countPost_trunc_zero
#print axioms ssaPost_window
#print axioms dsiaPost_errors_mem
#print axioms simpson_le_lamStar
#print axioms tendsto_dsiaPostC_lamStar
#print axioms tendsto_dsiaPostC_lamStar_zero
#print axioms dsia_fourPow
#print axioms tjoint_copied_same
#print axioms sharedAddr_post

end SOA.Papers.Armstrong.InfiniteWorlds
