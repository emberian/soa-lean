import SOA.Stream.Experiment
import SOA.Stream.SizeBias

set_option autoImplicit false

/-!
# Populations of observers: SIA and SSA as the address and the census bridge

A *population model* has finitely many worlds with a prior, finitely many classes of observers
(an observer's class is everything it knows about itself: its birth rank, its stage of
development, whether it sees neighbours), and the number `pop w c` of observers of each class in
each world. It is an `Experiment` of `SOA.Stream.Experiment`: the candidate observers are the
pairs `(c, i)` with `i` below a common cap, `(c, i)` exists in `w` when `c` lies in the reference
class and `i < pop w c`, and an observer sees its class.

* The **address bridge** of that experiment (name a candidate observer uniformly; output nothing
  if nobody is there) gives the world posterior `prior w * pop w c`, normalised. This is the
  Self-Indication Assumption: Olum's (6), `P(a | I) ∝ N_total(a) * P_prior(a)`, applied to the
  observers who share the evidence `c`. It does not depend on the reference class.
* The **census bridge** (pick uniformly among the observers of the reference class `R` who exist)
  gives `prior w * pop w c / ∑ c' ∈ R, pop w c'`, normalised. This is the Self-Sampling
  Assumption with reference class `R`.

Both posteriors are `SOA.Stream.posterior`s of a mixture of stream hypotheses, one for each
world (`Experiment.Bridge.obs`): the prior weight of a world is its prior probability and the
bridge decides what the stream shows.

## Main definitions

* `tilt π g`, `tiltProb π g A`: the prior `π` reweighted by `g` and normalised, and the
  probability it gives an event.
* `Experiment.Bridge.emitIn`, `Experiment.Bridge.obs`: what a bridge shows in one world, as a
  stream hypothesis.
* `PopulationModel`, `PopulationModel.toExperiment`, `PopulationModel.sia`,
  `PopulationModel.ssa`.
* `PopulationModel.birthRank`: worlds differ in the total number `N w` of people; a person's
  class is its birth rank.

## Main results

* `PopulationModel.posterior_address`, `PopulationModel.posterior_census`: the two bridges give
  `sia` and `ssa`.
* `PopulationModel.tilt_ssa_total`: SIA is SSA reweighted by the size of the reference class
  (Grace §4.4: "the SIA conclusion is equal to the probability distribution found by SSA weighted
  by the total number of people in the SSA reference class").
* `PopulationModel.sia_of_pop_const`: if the number of observers with my evidence is the same in
  every world that has any, SIA returns the prior conditioned on there being such observers.
* `PopulationModel.sia_birthRank`, `PopulationModel.ssa_birthRank`: **the Doomsday argument and
  its cancellation.** Given birth rank `i`, the census bridge multiplies the prior of a world by
  `1 / N w` (Carter–Leslie; Olum's (1)–(3); Bartha–Hitchcock's (3)), and the address bridge
  returns the prior conditioned on `i < N w` (Olum's (7); Bartha–Hitchcock's (4): "leaving us
  with no more information than that at least as many people received notices as the number
  printed on ours").
* `sum_le_tiltProb`, `tiltProb_le_sum`: reweighting by `g` raises the probability of every event
  on which `g` is at least as large as off it, and lowers it in the opposite case.
* `kernel_chebyshev`, `tilt_kernel_ge`: for a prior `μ p * ν q * K p q` on pairs whose kernel `K`
  is reverse regular of order two, reweighting by an increasing function of `p` raises the
  probability of every lower set of `q`.
* `PopulationModel.normalizedRule_address`, `PopulationModel.normalizedRule_census`: what an
  observer expects to be. Under the address bridge the class `c` has probability (expected
  number of observers of class `c`) / (expected number of observers); under the census bridge,
  (expected fraction of class `c`) / (probability that anybody exists).
* `sum_mul_mul_le_of_antivary`: Chebyshev's sum inequality for a probability vector.
* `le_tiltProb_add`, `tiltProb_add_le`: a mixture of two bridges gives an event a probability
  between the two bridges' probabilities (`Experiment.posterior_obs_mix`,
  `PopulationModel.posterior_mix`).

## Fidelity

* **Source claims.** Olum (2002), §I: "the increased chance of finding oneself in a long-lived
  race, because it contains more observers, exactly cancels the decreased chance of finding
  oneself with a particular N in the long-lived race. The chance of the race dying out quickly
  is thus the prior chance of such an event". Bartha and Hitchcock (1999), §3.2: the two shifts
  "virtually cancel out", with ratio `P(D_j | B_i · E) / P(D_j) = 1 / (M * P(B_i · E))`
  "independent of `j`" for `i ≤ j`.
* **Proved.** `sia_birthRank`: for `i < N w` the address posterior is
  `prior w / ∑ w' with i < N w', prior w'`, and it is `0` for `N w ≤ i`. So the cancellation is
  exact among the worlds with at least `i + 1` people, and the worlds with fewer are excluded:
  the result is the prior conditioned on `i < N`, not the prior. Olum's "∝ P_prior(a)" is this
  statement for the worlds he compares (both have more than `N` people). Bartha and Hitchcock's
  pool of `M` possible people is the cap of `toExperiment`.
* **Assumed.** Finitely many worlds; the observer learns its class and nothing else; every
  observer of the reference class is a candidate for the census.
* **Negative test.** `ssa_birthRank` and `godsCoinToss_ssa`: without the factor `N w` the shift
  is there (God's coin toss with 10 and 1000 rooms: `100/101` for the small world, Olum §II.A
  "0.99"). `godsCoinToss_sia` gives `1/2`.
* **Non-vacuity.** `godsCoinToss` instantiates `birthRank`; its hypotheses are checked there.

## References

* K. D. Olum, *The doomsday argument and the number of possible observers*, Philosophical
  Quarterly 52 (2002) 164–184, arXiv:gr-qc/0009081. Read: §§I–III.
* P. Bartha, C. Hitchcock, *No one knows the date or the hour: an unorthodox application of
  Rev. Bayes's theorem*, Philosophy of Science 66 (Proceedings) (1999) S339–S353. Read: §§2–3.
* K. Grace, *Anthropic reasoning in the Great Filter*, BSc (Hons) thesis, Australian National
  University, 2010. Read: chapters 3 and 4.
* D. Dieks, *Doomsday—or: the dangers of statistics*, Philosophical Quarterly 42 (1992) 78–84,
  is the origin of the cancellation according to Olum. It was not obtained and is not used.
-/

open scoped ENNReal
open Finset

namespace SOA.Stream

/-! ### Reweighting a prior -/

section Tilt

variable {W : Type*} [Fintype W]

/-- The prior `π` reweighted by `g` and normalised: `π w * g w / ∑ w', π w' * g w'`. -/
noncomputable def tilt (π g : W → ℝ≥0∞) (w : W) : ℝ≥0∞ := π w * g w / ∑ w', π w' * g w'

/-- The probability of the event `A` under `tilt π g`. -/
noncomputable def tiltProb (π g : W → ℝ≥0∞) (A : Finset W) : ℝ≥0∞ := ∑ w ∈ A, tilt π g w

theorem tiltProb_eq (π g : W → ℝ≥0∞) (A : Finset W) :
    tiltProb π g A = (∑ w ∈ A, π w * g w) / ∑ w, π w * g w := by
  simp only [tiltProb, tilt, div_eq_mul_inv, Finset.sum_mul]

/-- A constant factor in the weight cancels. -/
theorem tilt_const_mul (π g : W → ℝ≥0∞) {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤) :
    tilt π (fun w => g w * k) = tilt π g := by
  funext w
  simp only [tilt, ← mul_assoc]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hk0 hk]

/-- Reweighting a uniform prior: the weights, normalised. -/
theorem tilt_const_left (g : W → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (w : W) :
    tilt (fun _ => c) g w = g w / ∑ w', g w' := by
  simp only [tilt]
  rw [← Finset.mul_sum, ENNReal.mul_div_mul_left _ _ hc0 hc]

/-- Reweighting twice is reweighting by the product. -/
theorem tilt_tilt (π g T : W → ℝ≥0∞) (h0 : ∑ w, π w * g w ≠ 0) (htop : ∑ w, π w * g w ≠ ⊤) :
    tilt (tilt π g) T = tilt π fun w => g w * T w := by
  funext w
  have hi0 : (∑ w, π w * g w)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 htop
  have hit : (∑ w, π w * g w)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have e : ∀ w, tilt π g w * T w = π w * (g w * T w) * (∑ w, π w * g w)⁻¹ := fun w => by
    simp only [tilt, div_eq_mul_inv]
    ring
  simp only [tilt] at e ⊢
  simp only [e]
  rw [← Finset.sum_mul, ENNReal.mul_div_mul_right _ _ hi0 hit]

private theorem cross_le [DecidableEq W] (π g : W → ℝ≥0∞) (A : Finset W)
    (h : ∀ w ∈ A, ∀ w' ∉ A, g w' ≤ g w) :
    (∑ w ∈ A, π w) * (∑ w ∈ Aᶜ, π w * g w) ≤ (∑ w ∈ A, π w * g w) * ∑ w ∈ Aᶜ, π w := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' => ?_
  have := h w hw w' (Finset.mem_compl.1 hw')
  calc π w * (π w' * g w') = π w * π w' * g w' := by ring
    _ ≤ π w * π w' * g w := mul_le_mul_right this _
    _ = π w * g w * π w' := by ring

/-- **Reweighting raises the probability of a superlevel event.** If the weight `g` is at least
as large on `A` as off it, then
`(∑ w ∈ A, π w) * ∑ w, π w * g w ≤ (∑ w ∈ A, π w * g w) * ∑ w, π w`. -/
theorem sum_mul_sum_le_of_forall_le (π g : W → ℝ≥0∞) (A : Finset W)
    (h : ∀ w ∈ A, ∀ w' ∉ A, g w' ≤ g w) :
    (∑ w ∈ A, π w) * (∑ w, π w * g w) ≤ (∑ w ∈ A, π w * g w) * ∑ w, π w := by
  classical
  rw [← Finset.sum_add_sum_compl A fun w => π w * g w, ← Finset.sum_add_sum_compl A π, mul_add,
    mul_add, mul_comm (∑ w ∈ A, π w) (∑ w ∈ A, π w * g w)]
  exact add_le_add_right (cross_le π g A h) _

/-- If the weight `g` is at most as large on `A` as off it, reweighting lowers the probability of
`A`. -/
theorem sum_mul_sum_le_of_forall_ge (π g : W → ℝ≥0∞) (A : Finset W)
    (h : ∀ w ∈ A, ∀ w' ∉ A, g w ≤ g w') :
    (∑ w ∈ A, π w * g w) * (∑ w, π w) ≤ (∑ w ∈ A, π w) * ∑ w, π w * g w := by
  classical
  have hc := cross_le π g Aᶜ fun w hw w' hw' =>
    h w' (by simpa using hw') w (Finset.mem_compl.1 hw)
  rw [compl_compl] at hc
  rw [← Finset.sum_add_sum_compl A fun w => π w * g w, ← Finset.sum_add_sum_compl A π, mul_add,
    mul_add, mul_comm (∑ w ∈ A, π w) (∑ w ∈ A, π w * g w)]
  refine add_le_add_right ?_ _
  rw [mul_comm, mul_comm (∑ w ∈ A, π w)]
  exact hc

/-- **Reweighting raises the probability of a superlevel event**, for a normalised prior. -/
theorem sum_le_tiltProb {π g : W → ℝ≥0∞} (hπ : ∑ w, π w = 1) (A : Finset W)
    (h0 : ∑ w, π w * g w ≠ 0) (htop : ∑ w, π w * g w ≠ ⊤)
    (h : ∀ w ∈ A, ∀ w' ∉ A, g w' ≤ g w) : ∑ w ∈ A, π w ≤ tiltProb π g A := by
  rw [tiltProb_eq, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  simpa [hπ] using sum_mul_sum_le_of_forall_le π g A h

/-- Reweighting lowers the probability of a sublevel event, for a normalised prior. -/
theorem tiltProb_le_sum {π g : W → ℝ≥0∞} (hπ : ∑ w, π w = 1) (A : Finset W)
    (h : ∀ w ∈ A, ∀ w' ∉ A, g w ≤ g w') : tiltProb π g A ≤ ∑ w ∈ A, π w := by
  rw [tiltProb_eq]
  refine ENNReal.div_le_of_le_mul ?_
  simpa [hπ] using sum_mul_sum_le_of_forall_ge π g A h

/-- If both weights are at least as large on `A` as off it, every mixture of the two raises the
probability of `A`. -/
theorem sum_le_tiltProb_add {π g₀ g₁ : W → ℝ≥0∞} (hπ : ∑ w, π w = 1) (A : Finset W)
    (a₀ a₁ : ℝ≥0∞) (h0 : ∑ w, π w * (a₀ * g₀ w + a₁ * g₁ w) ≠ 0)
    (htop : ∑ w, π w * (a₀ * g₀ w + a₁ * g₁ w) ≠ ⊤)
    (h₀ : ∀ w ∈ A, ∀ w' ∉ A, g₀ w' ≤ g₀ w) (h₁ : ∀ w ∈ A, ∀ w' ∉ A, g₁ w' ≤ g₁ w) :
    ∑ w ∈ A, π w ≤ tiltProb π (fun w => a₀ * g₀ w + a₁ * g₁ w) A :=
  sum_le_tiltProb hπ A h0 htop fun w hw w' hw' =>
    add_le_add (mul_le_mul_right (h₀ w hw w' hw') _) (mul_le_mul_right (h₁ w hw w' hw') _)

/-- Odds under a reweighted prior are prior odds times the ratio of the weights. -/
theorem tilt_div_tilt (π g : W → ℝ≥0∞) (w w' : W) (h0 : ∑ w, π w * g w ≠ 0)
    (htop : ∑ w, π w * g w ≠ ⊤) : tilt π g w / tilt π g w' = π w * g w / (π w' * g w') := by
  simp only [tilt, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 h0)) (Or.inr (ENNReal.inv_ne_zero.2 htop)),
    inv_inv]
  calc π w * g w * (∑ w, π w * g w)⁻¹ * ((π w' * g w')⁻¹ * ∑ w, π w * g w)
      = π w * g w * (π w' * g w')⁻¹ * ((∑ w, π w * g w) * (∑ w, π w * g w)⁻¹) := by ring
    _ = π w * g w * (π w' * g w')⁻¹ := by rw [ENNReal.mul_inv_cancel h0 htop, mul_one]

/-- A mixture of two weights gives every event at least the smaller of the two reweighted
probabilities. -/
theorem le_tiltProb_add {π g₀ g₁ : W → ℝ≥0∞} {a₀ a₁ p : ℝ≥0∞} (A : Finset W)
    (h0 : ∑ w, π w * (a₀ * g₀ w + a₁ * g₁ w) ≠ 0) (htop : ∑ w, π w * (a₀ * g₀ w + a₁ * g₁ w) ≠ ⊤)
    (hp₀ : p * ∑ w, π w * g₀ w ≤ ∑ w ∈ A, π w * g₀ w)
    (hp₁ : p * ∑ w, π w * g₁ w ≤ ∑ w ∈ A, π w * g₁ w) :
    p ≤ tiltProb π (fun w => a₀ * g₀ w + a₁ * g₁ w) A := by
  rw [tiltProb_eq, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  have e : ∀ s : Finset W, ∑ w ∈ s, π w * (a₀ * g₀ w + a₁ * g₁ w) =
      a₀ * ∑ w ∈ s, π w * g₀ w + a₁ * ∑ w ∈ s, π w * g₁ w := fun s => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e, e, mul_add, mul_left_comm, mul_left_comm p]
  exact add_le_add (mul_le_mul_right hp₀ _) (mul_le_mul_right hp₁ _)

/-- A mixture of two weights gives every event at most the larger of the two reweighted
probabilities. -/
theorem tiltProb_add_le {π g₀ g₁ : W → ℝ≥0∞} {a₀ a₁ p : ℝ≥0∞} (A : Finset W)
    (hp₀ : ∑ w ∈ A, π w * g₀ w ≤ p * ∑ w, π w * g₀ w)
    (hp₁ : ∑ w ∈ A, π w * g₁ w ≤ p * ∑ w, π w * g₁ w) :
    tiltProb π (fun w => a₀ * g₀ w + a₁ * g₁ w) A ≤ p := by
  rw [tiltProb_eq]
  refine ENNReal.div_le_of_le_mul ?_
  have e : ∀ s : Finset W, ∑ w ∈ s, π w * (a₀ * g₀ w + a₁ * g₁ w) =
      a₀ * ∑ w ∈ s, π w * g₀ w + a₁ * ∑ w ∈ s, π w * g₁ w := fun s => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e, e, mul_add, mul_left_comm, mul_left_comm p]
  exact add_le_add (mul_le_mul_right hp₀ _) (mul_le_mul_right hp₁ _)

private theorem rearrange {a a' b b' : ℝ≥0∞} (ha : a ≤ a') (hb : b' ≤ b) :
    a * b + a' * b' ≤ a * b' + a' * b := by
  obtain ⟨d, rfl⟩ := exists_add_of_le ha
  obtain ⟨e, rfl⟩ := exists_add_of_le hb
  calc a * (b' + e) + (a + d) * b' ≤ a * (b' + e) + (a + d) * b' + d * e := le_self_add
    _ = a * b' + (a + d) * (b' + e) := by ring

/-- **Chebyshev's sum inequality** for a probability vector: two functions that vary in opposite
directions are negatively correlated. -/
theorem sum_mul_mul_le_of_antivary {π f g : W → ℝ≥0∞} (hπ : ∑ w, π w = 1)
    (h : ∀ w w', f w ≤ f w' → g w' ≤ g w) :
    ∑ w, π w * (f w * g w) ≤ (∑ w, π w * f w) * ∑ w, π w * g w := by
  have h2 : 2 * ∑ w, π w * (f w * g w) ≤ 2 * ((∑ w, π w * f w) * ∑ w, π w * g w) := by
    calc 2 * ∑ w, π w * (f w * g w)
        = (∑ w, π w * (f w * g w)) * (∑ w', π w') + (∑ w, π w) * ∑ w', π w' * (f w' * g w') := by
          rw [hπ, mul_one, one_mul, two_mul]
      _ = ∑ w, ∑ w', π w * π w' * (f w * g w + f w' * g w') := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w' _ => by ring
      _ ≤ ∑ w, ∑ w', π w * π w' * (f w * g w' + f w' * g w) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => mul_le_mul_right (by
            rcases le_total (f w) (f w') with hle | hle
            · exact rearrange hle (h w w' hle)
            · have := rearrange hle (h w' w hle)
              rwa [add_comm, add_comm (f w' * g w)] at this) _
      _ = (∑ w, π w * f w) * (∑ w', π w' * g w') + (∑ w, π w * g w) * ∑ w', π w' * f w' := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w' _ => by ring
      _ = 2 * ((∑ w, π w * f w) * ∑ w, π w * g w) := by ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

end Tilt

/-! ### A Chebyshev inequality for reverse regular kernels -/

section Kernel

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Chebyshev's inequality for a reverse regular kernel.** Let `μ`, `ν` be nonnegative weights
on `P` and `Q`, and let the kernel `K` be reverse regular of order two for the scores `u` on `P`
and `v` on `Q`: `K p q * K p' q' ≤ K p q' * K p' q` whenever `u p < u p'` and `v q < v q'`. Then
under the weights `μ p * ν q * K p q`, the score `u` and any function `h` of `q` that is antitone
in `v` are positively correlated. -/
theorem kernel_chebyshev (μ : P → ℝ) (ν : Q → ℝ) (K : P → Q → ℝ) (u : P → ℝ) (v h : Q → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hν : ∀ q, 0 ≤ ν q) (hh : ∀ q q', v q ≤ v q' → h q' ≤ h q)
    (hK : ∀ p p' q q', u p < u p' → v q < v q' → K p q * K p' q' ≤ K p q' * K p' q) :
    (∑ p, ∑ q, μ p * ν q * K p q * u p) * (∑ p, ∑ q, μ p * ν q * K p q * h q) ≤
      (∑ p, ∑ q, μ p * ν q * K p q * (u p * h q)) * ∑ p, ∑ q, μ p * ν q * K p q := by
  -- the symmetrised double sum
  have hterm : ∀ p p' q q', 0 ≤ μ p * μ p' * (ν q * ν q') *
      ((u p - u p') * (h q - h q') * (K p q * K p' q' - K p q' * K p' q)) := by
    intro p p' q q'
    refine mul_nonneg (mul_nonneg (mul_nonneg (hμ p) (hμ p')) (mul_nonneg (hν q) (hν q'))) ?_
    rcases lt_trichotomy (u p) (u p') with hu | hu | hu
    · rcases lt_trichotomy (v q) (v q') with hv | hv | hv
      · have h1 := hh q q' hv.le
        have h2 := hK p p' q q' hu hv
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
      · have h1 := hh q q' hv.le
        have h2 := hh q' q hv.ge
        have : h q - h q' = 0 := by linarith
        simp [this]
      · have h1 := hh q' q hv.le
        have h2 := hK p p' q' q hu hv
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (by linarith)
    · simp [hu]
    · rcases lt_trichotomy (v q) (v q') with hv | hv | hv
      · have h1 := hh q q' hv.le
        have h2 := hK p' p q q' hu hv
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · have h1 := hh q q' hv.le
        have h2 := hh q' q hv.ge
        have : h q - h q' = 0 := by linarith
        simp [this]
      · have h1 := hh q' q hv.le
        have h2 := hK p' p q' q hu hv
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
  set T : P → P → Q → Q → ℝ := fun p p' q q' =>
    μ p * ν q * K p q * (μ p' * ν q' * K p' q') * ((u p - u p') * (h q - h q')) with hT
  have hI : ∀ p p', 0 ≤ ∑ q, ∑ q', T p p' q q' := by
    intro p p'
    have h2 : 2 * ∑ q, ∑ q', T p p' q q' = ∑ q, ∑ q', (T p p' q q' + T p p' q' q) := by
      simp only [Finset.sum_add_distrib]
      rw [two_mul]
      congr 1
      exact Finset.sum_comm
    have h3 : 0 ≤ ∑ q, ∑ q', (T p p' q q' + T p p' q' q) :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun q' _ => by
        have := hterm p p' q q'
        have e : T p p' q q' + T p p' q' q = μ p * μ p' * (ν q * ν q') *
            ((u p - u p') * (h q - h q') * (K p q * K p' q' - K p q' * K p' q)) := by
          simp only [hT]
          ring
        rw [e]
        exact this
    linarith
  have hD : 0 ≤ ∑ p, ∑ q, ∑ p', ∑ q', T p p' q q' := by
    have : ∑ p, ∑ q, ∑ p', ∑ q', T p p' q q' = ∑ p, ∑ p', ∑ q, ∑ q', T p p' q q' :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [this]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ => hI p p'
  have hexp : ∑ p, ∑ q, ∑ p', ∑ q', T p p' q q' =
      2 * ((∑ p, ∑ q, μ p * ν q * K p q * (u p * h q)) * (∑ p, ∑ q, μ p * ν q * K p q) -
        (∑ p, ∑ q, μ p * ν q * K p q * u p) * ∑ p, ∑ q, μ p * ν q * K p q * h q) := by
    have e : ∀ p p' q q', T p p' q q' =
        μ p * ν q * K p q * (u p * h q) * (μ p' * ν q' * K p' q') -
          μ p * ν q * K p q * u p * (μ p' * ν q' * K p' q' * h q') -
          μ p * ν q * K p q * h q * (μ p' * ν q' * K p' q' * u p') +
          μ p * ν q * K p q * (μ p' * ν q' * K p' q' * (u p' * h q')) := by
      intro p p' q q'
      simp only [hT]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  nlinarith [hD, hexp]

/-- **Reweighting a constrained product prior.** Let the prior on pairs be `μ p * ν q * K p q`
with a kernel `K` that is reverse regular of order two for the scores `u`, `v` (for instance the
indicator of a constraint `u p * v q ≤ t`). Then reweighting by `u p` raises the probability of
every event `B` about `q` that is a strict sublevel set of `v`. -/
theorem tilt_kernel_ge (μ : P → ℝ≥0∞) (ν : Q → ℝ≥0∞) (K : P → Q → ℝ≥0∞) (u : P → ℕ) (v : Q → ℕ)
    (B : Finset Q) (hμ : ∀ p, μ p ≠ ⊤) (hν : ∀ q, ν q ≠ ⊤) (hKtop : ∀ p q, K p q ≠ ⊤)
    (hB : ∀ q ∈ B, ∀ q' ∉ B, v q < v q')
    (hK : ∀ p p' q q', u p < u p' → v q < v q' → K p q * K p' q' ≤ K p q' * K p' q) :
    (∑ p, ∑ q, μ p * ν q * K p q * u p) * (∑ p, ∑ q ∈ B, μ p * ν q * K p q) ≤
      (∑ p, ∑ q ∈ B, μ p * ν q * K p q * u p) * ∑ p, ∑ q, μ p * ν q * K p q := by
  classical
  lift μ to P → NNReal using hμ
  lift ν to Q → NNReal using hν
  lift K to P → Q → NNReal using hKtop
  beta_reduce at hK ⊢
  -- a score for which `B` is exactly a sublevel set
  have key := kernel_chebyshev (fun p => (μ p : ℝ)) (fun q => (ν q : ℝ)) (fun p q => (K p q : ℝ))
    (fun p => (u p : ℝ)) (fun q => if q ∈ B then (0 : ℝ) else 1) (fun q => if q ∈ B then 1 else 0)
    (fun p => NNReal.coe_nonneg _) (fun q => NNReal.coe_nonneg _)
    (by
      intro q q' hqq'
      by_cases hq : q ∈ B <;> by_cases hq' : q' ∈ B <;>
        simp only [hq, hq', ↓reduceIte] at hqq' ⊢ <;> linarith)
    (by
      intro p p' q q' hu hv
      have hq : q ∈ B := by
        by_contra hq
        by_cases hq' : q' ∈ B <;> norm_num [hq, hq'] at hv
      have hq' : q' ∉ B := by
        intro hq'
        norm_num [hq, hq'] at hv
      exact_mod_cast hK p p' q q' (by exact_mod_cast hu) (hB q hq q' hq'))
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at key
  exact_mod_cast key

end Kernel

/-! ### What a bridge shows in one world -/

namespace Experiment

variable {W O α : Type*} [Fintype W] [Fintype O] [DecidableEq α] {E : Experiment W O α}

/-- The sub-probability that the stream output by the bridge `b` shows `a`, in the world `w`. -/
noncomputable def Bridge.emitIn (b : E.Bridge) (w : W) (a : α) : ℝ≥0∞ :=
  ∑ o, if E.reveal w o = a then b.sel w o else 0

theorem Bridge.emit_eq_sum_emitIn (b : E.Bridge) (a : α) :
    b.emit a = ∑ w, E.prior w * b.emitIn w a := rfl

/-- The stream hypothesis "the world is `w` and the bridge is `b`": one observation, then the
stream ends. -/
noncomputable def Bridge.obs (b : E.Bridge) (w : W) : List α → ℝ≥0∞
  | [] => 1
  | [a] => b.emitIn w a
  | _ :: _ :: _ => 0

theorem Bridge.sum_emitIn_le_one (b : E.Bridge) (w : W) (s : Finset α) :
    ∑ a ∈ s, b.emitIn w a ≤ 1 := by
  simp only [Bridge.emitIn]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun o _ => ?_).trans (b.sum_le_one w)
  rw [Finset.sum_ite_eq]
  split_ifs
  exacts [le_rfl, zero_le]

theorem Bridge.isSemimeasure_obs (b : E.Bridge) (w : W) : IsSemimeasure (b.obs w) where
  nil_le := le_rfl
  superadditive h s := by
    match h with
    | [] => exact b.sum_emitIn_le_one w s
    | [_] => simp [Bridge.obs]
    | _ :: _ :: _ => simp [Bridge.obs]

/-- The mixture over worlds of the one-world hypotheses is the bridge's emission. -/
theorem Bridge.mixture_obs_singleton (b : E.Bridge) (a : α) :
    mixture E.prior b.obs [a] = b.emit a := by
  rw [mixture, tsum_fintype]
  rfl

/-- **The world posterior of a bridge.** In the mixture over worlds, with the world prior as the
prior weights, the posterior weight of the world `w` after the observation `a` is the prior
reweighted by the probability that the bridge shows `a` in `w`. -/
theorem Bridge.posterior_obs_singleton (b : E.Bridge) (w : W) (a : α) :
    posterior E.prior b.obs w [a] = tilt E.prior (fun w => b.emitIn w a) w := by
  rw [posterior, b.mixture_obs_singleton]
  rfl

/-- **The world posterior of a mixture of two bridges.** Mix the hypotheses "world `w`, bridge
`b₀`" and "world `w`, bridge `b₁`" with weights `a₀ * prior w` and `a₁ * prior w`. After the
observation `a`, the posterior weight of the world `w` (summed over the two bridges) is the prior
reweighted by `a₀ * b₀.emitIn w a + a₁ * b₁.emitIn w a`. -/
theorem posterior_obs_mix (b₀ b₁ : E.Bridge) (a₀ a₁ : ℝ≥0∞) (w : W) (a : α) :
    ∑ i : Bool, posterior (fun iw : Bool × W => (bif iw.1 then a₁ else a₀) * E.prior iw.2)
        (fun iw => (bif iw.1 then b₁ else b₀).obs iw.2) (i, w) [a] =
      tilt E.prior (fun w => a₀ * b₀.emitIn w a + a₁ * b₁.emitIn w a) w := by
  have hmix : mixture (fun iw : Bool × W => (bif iw.1 then a₁ else a₀) * E.prior iw.2)
      (fun iw => (bif iw.1 then b₁ else b₀).obs iw.2) [a] =
      ∑ w, E.prior w * (a₀ * b₀.emitIn w a + a₁ * b₁.emitIn w a) := by
    rw [mixture, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, add_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Bool.cond_false, Bool.cond_true, Bridge.obs]
    ring
  simp only [posterior, hmix, Fintype.sum_bool, Bool.cond_false, Bool.cond_true, Bridge.obs, tilt]
  rw [ENNReal.div_add_div_same]
  congr 1
  ring

end Experiment

/-! ### The world posterior of a bridge as a size-biased law

The world posterior of every bridge is `tilt` of the world prior, and `tilt` is the size-biased
law `SOA.Stream.sizeBiased` of the prior measure (`Experiment.tilt_eq_sizeBiased`), so every
anthropic update on a population is an instance of the size-bias identity
`E_n[f] - E[f] = cov[f, n] / E[n]`: the address bridge (SIA) size-biases by the number of
observers who share my evidence, the census bridge (SSA) by their share of the population. -/

namespace Experiment

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {W O α : Type*} [Fintype W] [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W]

/-! ### The world prior as a measure -/

section Prior

variable (E : Experiment W O α)

omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem prior_ne_top (w : W) : E.prior w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (E.sum_prior ▸ Finset.single_le_sum (fun _ _ => zero_le) (mem_univ w))

/-- The world prior, as a measure. -/
noncomputable def priorMeasure : Measure W := ∑ w, E.prior w • Measure.dirac w

omit [Fintype O] in
@[simp]
theorem priorMeasure_singleton (w : W) : E.priorMeasure {w} = E.prior w := by
  simp only [priorMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton w), smul_eq_mul]
  rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw'])
    (fun h => absurd (mem_univ w) h)]
  simp

instance : IsProbabilityMeasure E.priorMeasure :=
  ⟨by simp [priorMeasure, E.sum_prior]⟩

omit [Fintype O] in
theorem lintegral_priorMeasure (f : W → ℝ≥0∞) :
    ∫⁻ w, f w ∂E.priorMeasure = ∑ w, E.prior w * f w := by
  rw [lintegral_fintype]
  simp [mul_comm]

omit [Fintype O] in
theorem integral_priorMeasure (f : W → ℝ) :
    ∫ w, f w ∂E.priorMeasure = ∑ w, (E.prior w).toReal * f w := by
  rw [integral_fintype .of_finite]
  simp [Measure.real]

omit [Fintype O] in
/-- **Olum's `tilt` is the size-biased law.** -/
theorem tilt_eq_sizeBiased (n : W → ℝ≥0) (w : W) :
    tilt E.prior (fun w => n w) w = sizeBiased E.priorMeasure n {w} := by
  have h : ∑ w', E.prior w' * ({w} : Set W).indicator (fun ω => (n ω : ℝ≥0∞)) w' =
      E.prior w * n w := by
    rw [Finset.sum_eq_single w (fun w' _ hw' => by simp [hw'])
      (fun h => absurd (mem_univ w) h)]
    simp
  rw [sizeBiased_apply (measurableSet_singleton w), lintegral_priorMeasure,
    ← lintegral_indicator (measurableSet_singleton w), lintegral_priorMeasure, tilt, h,
    div_eq_mul_inv, mul_comm]

end Prior

/-! ### Every bridge size-biases the world prior -/

section Bridge

variable [DecidableEq α] {E : Experiment W O α}

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Bridge.emitIn_ne_top (b : E.Bridge) (w : W) (a : α) : b.emitIn w a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa using b.sum_emitIn_le_one w {a})

/-- The size by which the bridge `b` reweights the world `w` on the evidence `a`: the
probability that the stream it outputs in `w` shows `a`. -/
noncomputable def Bridge.size (b : E.Bridge) (a : α) (w : W) : ℝ≥0 := (b.emitIn w a).toNNReal

/-- The posterior over worlds of the bridge `b` after the evidence `a`. -/
noncomputable def Bridge.worldPosterior (b : E.Bridge) (a : α) : Measure W :=
  sizeBiased E.priorMeasure (b.size a)

/-- **Every bridge size-biases the world prior**: the posterior weight of a world in
`SOA.Stream.posterior` is its mass under the size-biased law. -/
theorem Bridge.posterior_obs_eq_worldPosterior (b : E.Bridge) (w : W) (a : α) :
    posterior E.prior b.obs w [a] = b.worldPosterior a {w} := by
  rw [b.posterior_obs_singleton, Bridge.worldPosterior, ← tilt_eq_sizeBiased]
  simp [Bridge.size, ENNReal.coe_toNNReal (b.emitIn_ne_top _ a)]

/-- **The shift of any bridge**: the posterior probability of `X` exceeds the prior by
`cov[1_X, size] / E[size]`. -/
theorem Bridge.worldPosterior_real_sub (b : E.Bridge) (a : α) (X : Set W)
    (hpos : 0 < ∫ w, (b.size a w : ℝ) ∂E.priorMeasure) :
    (b.worldPosterior a).real X - E.priorMeasure.real X =
      cov[X.indicator 1, fun w => (b.size a w : ℝ); E.priorMeasure] /
        ∫ w, (b.size a w : ℝ) ∂E.priorMeasure :=
  sizeBiased_real_sub_real .of_discrete .of_finite hpos .of_discrete

/-- **A mixture of two bridges** (prior weights `a₀`, `a₁`) gives the mixture of the two world
posteriors, with weights proportional to `aᵢ` times the probability that bridge `i` shows the
evidence. -/
theorem Bridge.worldPosterior_mix (b₀ b₁ : E.Bridge) (a : α) {a₀ a₁ : ℝ≥0} (ha₀ : a₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (h₀ : ∫⁻ w, b₀.size a w ∂E.priorMeasure ≠ 0)
    (h₁ : ∫⁻ w, b₁.size a w ∂E.priorMeasure ≠ 0) :
    sizeBiased E.priorMeasure (fun w => a₀ * b₀.size a w + a₁ * b₁.size a w) =
      ((a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure) /
          (a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure + a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure)) •
          b₀.worldPosterior a +
        ((a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure) /
          (a₀ * ∫⁻ w, b₀.size a w ∂E.priorMeasure + a₁ * ∫⁻ w, b₁.size a w ∂E.priorMeasure)) •
          b₁.worldPosterior a :=
  sizeBiased_mix ha₀ ha₁ .of_discrete h₀ (lintegral_size_ne_top .of_finite) h₁
    (lintegral_size_ne_top .of_finite)

/-- The mixture of the previous theorem is the world posterior of the mixture of the two
bridges in `SOA.Stream.posterior` (`Experiment.posterior_obs_mix`). -/
theorem posterior_obs_mix_eq_sizeBiased (b₀ b₁ : E.Bridge) (a₀ a₁ : ℝ≥0) (w : W) (a : α) :
    ∑ i : Bool, posterior (fun iw : Bool × W => (bif iw.1 then (a₁ : ℝ≥0∞) else a₀) * E.prior iw.2)
        (fun iw => (bif iw.1 then b₁ else b₀).obs iw.2) (i, w) [a] =
      sizeBiased E.priorMeasure (fun w => a₀ * b₀.size a w + a₁ * b₁.size a w) {w} := by
  rw [posterior_obs_mix, ← tilt_eq_sizeBiased]
  simp [Bridge.size, ENNReal.coe_toNNReal (Bridge.emitIn_ne_top _ _ a)]

end Bridge

/-! ### Address and census: number and share of the observers with my evidence -/

section Count

variable [DecidableEq α] [DecidableEq O] (E : Experiment W O α)

/-- The number of observers in the world `w` whose evidence is `a`: the copies of me. -/
def count (a : α) (w : W) : ℕ := #{o ∈ E.alive w | E.reveal w o = a}

/-- The number of observers in the world `w`. -/
def pop (w : W) : ℕ := #(E.alive w)

/-- The event "somebody with the evidence `a` exists". -/
def evidence (a : α) : Set W := {w | E.count a w ≠ 0}

omit [Fintype O] [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq O] in
theorem count_le_pop (a : α) (w : W) : E.count a w ≤ E.pop w :=
  Finset.card_le_card (Finset.filter_subset _ _)

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
private theorem emitIn_aux (a : α) (w : W) (c : ℝ≥0∞) :
    ∑ o, (if E.reveal w o = a then (if o ∈ E.alive w then c else 0) else 0) =
      E.count a w * c := by
  have h : ∀ o, (if E.reveal w o = a then (if o ∈ E.alive w then c else 0) else 0) =
      if o ∈ ({o ∈ E.alive w | E.reveal w o = a} : Finset O) then c else 0 := fun o => by
    by_cases h1 : E.reveal w o = a <;> by_cases h2 : o ∈ E.alive w <;> simp [h1, h2]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, count]

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem emitIn_addressBridge (a : α) (w : W) :
    E.addressBridge.emitIn w a = E.count a w / Fintype.card O := by
  simp only [Bridge.emitIn, addressBridge, emitIn_aux, div_eq_mul_inv]

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem emitIn_censusBridge (a : α) (w : W) :
    E.censusBridge.emitIn w a = E.count a w / E.pop w := by
  simp only [Bridge.emitIn, censusBridge, emitIn_aux, div_eq_mul_inv, pop]

omit [MeasurableSingletonClass W] in
/-- **The address bridge (SIA) size-biases by the number of observers with my evidence.** -/
theorem worldPosterior_address [Nonempty O] (a : α) :
    E.addressBridge.worldPosterior a =
      sizeBiased E.priorMeasure (fun w => (E.count a w : ℝ≥0)) := by
  have h : E.addressBridge.size a =
      fun w => (Fintype.card O : ℝ≥0)⁻¹ * (E.count a w : ℝ≥0) := by
    funext w
    simp [Bridge.size, emitIn_addressBridge, div_eq_inv_mul]
  rw [Bridge.worldPosterior, h, sizeBiased_smul _ _ (by simp)]

omit [MeasurableSingletonClass W] in
/-- **The census bridge (SSA) size-biases by the share of the observers with my evidence.** -/
theorem worldPosterior_census (a : α) :
    E.censusBridge.worldPosterior a =
      sizeBiased E.priorMeasure (fun w => (E.count a w : ℝ≥0) / E.pop w) := by
  have h : E.censusBridge.size a = fun w => (E.count a w : ℝ≥0) / E.pop w := by
    funext w
    simp [Bridge.size, emitIn_censusBridge]
  rw [Bridge.worldPosterior, h]

end Count

end Experiment

/-! ### Population models -/

/-- A population model: finitely many worlds with a prior, and the number of observers of each
class in each world. An observer's class is all that it knows about itself. -/
structure PopulationModel (W C : Type*) [Fintype W] where
  /-- The prior probability of each world. -/
  prior : W → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ w, prior w = 1
  /-- The number of observers of the class `c` in the world `w`. -/
  pop : W → C → ℕ

namespace PopulationModel

variable {W C : Type*} [Fintype W] [Fintype C] [DecidableEq C] (M : PopulationModel W C)

/-- A strict bound on all populations: the size of the pool of candidate observers of one
class. -/
def cap : ℕ := (univ.sup fun w => univ.sup (M.pop w)) + 1

omit [Fintype C] [DecidableEq C] in
theorem prior_ne_top (w : W) : M.prior w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (M.sum_prior ▸ Finset.single_le_sum (f := M.prior) (fun _ _ => zero_le) (mem_univ w))

omit [DecidableEq C] in
theorem pop_lt_cap (w : W) (c : C) : M.pop w c < M.cap :=
  Nat.lt_succ_of_le <|
    (Finset.le_sup (f := M.pop w) (mem_univ c)).trans
      (Finset.le_sup (f := fun w => univ.sup (M.pop w)) (mem_univ w))

/-- The number of observers of the reference class `R` in the world `w`. -/
def total (R : Finset C) (w : W) : ℕ := ∑ c ∈ R, M.pop w c

/-- The experiment of a population model with reference class `R`. The candidate observers are
the pairs `(c, i)` with `i < cap`; `(c, i)` exists in the world `w` when `c ∈ R` and
`i < pop w c`; an observer sees its class. -/
def toExperiment (R : Finset C) : Experiment W (C × Fin M.cap) C where
  prior := M.prior
  sum_prior := M.sum_prior
  alive w := univ.filter fun o => o.1 ∈ R ∧ (o.2 : ℕ) < M.pop w o.1
  reveal _ o := o.1

private theorem sum_fin_ite (R : Finset C) (w : W) (c : C) (x : ℝ≥0∞) :
    ∑ i : Fin M.cap, (if c ∈ R ∧ (i : ℕ) < M.pop w c then x else 0) =
      (if c ∈ R then (M.pop w c : ℝ≥0∞) else 0) * x := by
  by_cases hc : c ∈ R
  · simp only [hc, true_and, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt,
      min_eq_right (M.pop_lt_cap w c).le, nsmul_eq_mul]
  · simp [hc]

private theorem sum_alive (R : Finset C) (w : W) (c : C) (x : ℝ≥0∞) :
    ∑ o : C × Fin M.cap,
        (if o.1 = c then (if o ∈ (M.toExperiment R).alive w then x else 0) else 0) =
      (if c ∈ R then (M.pop w c : ℝ≥0∞) else 0) * x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp only [toExperiment, mem_filter, mem_univ, true_and, ↓reduceIte]
    exact M.sum_fin_ite R w c x
  · intro c' _ hc'
    simp [hc']
  · simp

theorem card_alive (R : Finset C) (w : W) :
    (((M.toExperiment R).alive w).card : ℝ≥0∞) = M.total R w := by
  simp only [toExperiment, Finset.natCast_card_filter, total]
  rw [Fintype.sum_prod_type, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ R)]
  have h2 : ∑ c ∈ univ.filter (fun c => ¬ c ∈ R),
      ∑ i : Fin M.cap, (if c ∈ R ∧ (i : ℕ) < M.pop w c then (1 : ℝ≥0∞) else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.1 hc).2]
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [M.sum_fin_ite R w c 1]
  simp only [hc, ↓reduceIte, mul_one]

/-- In the world `w`, the address bridge shows the class `c` with probability
`pop w c / (number of candidate observers)`. -/
theorem emitIn_address (R : Finset C) (w : W) {c : C} (hc : c ∈ R) :
    (M.toExperiment R).addressBridge.emitIn w c =
      M.pop w c * (Fintype.card (C × Fin M.cap) : ℝ≥0∞)⁻¹ := by
  have := M.sum_alive R w c (Fintype.card (C × Fin M.cap) : ℝ≥0∞)⁻¹
  simp only [hc, ↓reduceIte] at this
  rw [← this]
  rfl

/-- In the world `w`, the census bridge shows the class `c` with probability
`pop w c / total R w`. -/
theorem emitIn_census (R : Finset C) (w : W) {c : C} (hc : c ∈ R) :
    (M.toExperiment R).censusBridge.emitIn w c = M.pop w c / M.total R w := by
  have := M.sum_alive R w c (((M.toExperiment R).alive w).card : ℝ≥0∞)⁻¹
  simp only [hc, ↓reduceIte] at this
  rw [div_eq_mul_inv, ← M.card_alive, ← this]
  rfl

/-- The **SIA posterior** over worlds for an observer of class `c`: the prior reweighted by the
number of observers of that class. -/
noncomputable def sia (c : C) : W → ℝ≥0∞ := tilt M.prior fun w => (M.pop w c : ℝ≥0∞)

/-- The **SSA posterior** over worlds for an observer of class `c` with reference class `R`: the
prior reweighted by the fraction of the reference class that has class `c`. -/
noncomputable def ssa (R : Finset C) (c : C) : W → ℝ≥0∞ :=
  tilt M.prior fun w => (M.pop w c : ℝ≥0∞) / M.total R w

/-- **The address bridge is SIA.** For every reference class containing `c`, the posterior weight
of the world `w` under the address bridge, after an observer of class `c` is output, is
`sia c w`. -/
theorem posterior_address (R : Finset C) {c : C} (hc : c ∈ R) (w : W) :
    posterior (M.toExperiment R).prior (M.toExperiment R).addressBridge.obs w [c] =
      M.sia c w := by
  rw [Experiment.Bridge.posterior_obs_singleton]
  have hcard : (Fintype.card (C × Fin M.cap) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (C × Fin M.cap) :=
      Fintype.card_pos_iff.2 ⟨(c, ⟨0, Nat.succ_pos _⟩)⟩
    exact_mod_cast this.ne'
  have := tilt_const_mul M.prior (fun w => (M.pop w c : ℝ≥0∞))
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.2 hcard)
  rw [sia, ← this]
  simp only [M.emitIn_address R _ hc]
  rfl

/-- **The census bridge is SSA.** The posterior weight of the world `w` under the census bridge
of the reference class `R`, after an observer of class `c ∈ R` is output, is `ssa R c w`. -/
theorem posterior_census (R : Finset C) {c : C} (hc : c ∈ R) (w : W) :
    posterior (M.toExperiment R).prior (M.toExperiment R).censusBridge.obs w [c] =
      M.ssa R c w := by
  rw [Experiment.Bridge.posterior_obs_singleton]
  simp only [M.emitIn_census R _ hc]
  rfl

/-- **The world posterior of a mixture of the address and the census bridge**: the prior
reweighted by `a₀ * pop w c / (number of candidates) + a₁ * pop w c / total R w`. -/
theorem posterior_mix (R : Finset C) {c : C} (hc : c ∈ R) (a₀ a₁ : ℝ≥0∞) (w : W) :
    ∑ i : Bool, posterior
        (fun iw : Bool × W => (bif iw.1 then a₁ else a₀) * (M.toExperiment R).prior iw.2)
        (fun iw => (bif iw.1 then (M.toExperiment R).censusBridge
          else (M.toExperiment R).addressBridge).obs iw.2) (i, w) [c] =
      tilt M.prior (fun w => a₀ * (M.pop w c * (Fintype.card (C × Fin M.cap) : ℝ≥0∞)⁻¹) +
        a₁ * ((M.pop w c : ℝ≥0∞) / M.total R w)) w := by
  rw [Experiment.posterior_obs_mix]
  simp only [M.emitIn_address R _ hc, M.emitIn_census R _ hc]
  rfl

/-- The probability that the address bridge shows the class `c`: the expected number of
observers of that class, over the number of candidates. -/
theorem emit_address (R : Finset C) {c : C} (hc : c ∈ R) :
    (M.toExperiment R).addressBridge.emit c =
      (∑ w, M.prior w * M.pop w c) * (Fintype.card (C × Fin M.cap) : ℝ≥0∞)⁻¹ := by
  rw [Experiment.Bridge.emit_eq_sum_emitIn, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [M.emitIn_address R w hc, mul_assoc]; rfl

/-- The probability that the census bridge shows the class `c`: the expected fraction of the
reference class that has that class. -/
theorem emit_census (R : Finset C) {c : C} (hc : c ∈ R) :
    (M.toExperiment R).censusBridge.emit c =
      ∑ w, M.prior w * ((M.pop w c : ℝ≥0∞) / M.total R w) := by
  rw [Experiment.Bridge.emit_eq_sum_emitIn]
  exact Finset.sum_congr rfl fun w _ => by rw [M.emitIn_census R w hc]; rfl

/-- **What an SIA observer expects to be.** Conditioned on somebody being selected, the address
bridge shows the class `c` with probability (expected number of observers of class `c`) /
(expected number of observers). -/
theorem normalizedRule_address (c : C) (h : List C) :
    (M.toExperiment univ).addressBridge.normalizedRule h c =
      (∑ w, M.prior w * M.pop w c) / ∑ w, M.prior w * M.total univ w := by
  have hcard : (Fintype.card (C × Fin M.cap) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (C × Fin M.cap) :=
      Fintype.card_pos_iff.2 ⟨(c, ⟨0, Nat.succ_pos _⟩)⟩
    exact_mod_cast this.ne'
  have hsum : ∑ c', (M.toExperiment univ).addressBridge.emit c' =
      (∑ w, M.prior w * M.total univ w) * (Fintype.card (C × Fin M.cap) : ℝ≥0∞)⁻¹ := by
    simp only [M.emit_address univ (mem_univ _)]
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum, total, Nat.cast_sum]
  change (M.toExperiment univ).addressBridge.emit c /
    ∑ c', (M.toExperiment univ).addressBridge.emit c' = _
  rw [hsum, M.emit_address univ (mem_univ c), ENNReal.mul_div_mul_right _ _
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.2 hcard)]

/-- **What an SSA observer expects to be.** Conditioned on somebody existing, the census bridge
shows the class `c` with probability (expected fraction of observers of class `c`) / (probability
that there are observers). -/
theorem normalizedRule_census (c : C) (h : List C) :
    (M.toExperiment univ).censusBridge.normalizedRule h c =
      (∑ w, M.prior w * ((M.pop w c : ℝ≥0∞) / M.total univ w)) /
        ∑ w, M.prior w * (if M.total univ w = 0 then 0 else 1) := by
  have hsum : ∑ c', (M.toExperiment univ).censusBridge.emit c' =
      ∑ w, M.prior w * (if M.total univ w = 0 then 0 else 1) := by
    simp only [M.emit_census univ (mem_univ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    change ((M.total univ w : ℕ) : ℝ≥0∞) * _ = _
    split_ifs with h0
    · simp [h0]
    · exact ENNReal.mul_inv_cancel (by exact_mod_cast h0) (ENNReal.natCast_ne_top _)
  change (M.toExperiment univ).censusBridge.emit c /
    ∑ c', (M.toExperiment univ).censusBridge.emit c' = _
  rw [hsum, M.emit_census univ (mem_univ c)]

omit [Fintype C] [DecidableEq C] in
theorem pop_le_total {R : Finset C} {c : C} (hc : c ∈ R) (w : W) : M.pop w c ≤ M.total R w :=
  Finset.single_le_sum (f := M.pop w) (fun _ _ => Nat.zero_le _) hc

omit [Fintype C] [DecidableEq C] in
/-- **SIA is SSA reweighted by the size of the reference class** (Grace §4.4). -/
theorem tilt_ssa_total (R : Finset C) {c : C} (hc : c ∈ R)
    (h0 : ∑ w, M.prior w * ((M.pop w c : ℝ≥0∞) / M.total R w) ≠ 0) :
    tilt (M.ssa R c) (fun w => (M.total R w : ℝ≥0∞)) = M.sia c := by
  have htop : ∑ w, M.prior w * ((M.pop w c : ℝ≥0∞) / M.total R w) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← M.sum_prior]
    refine Finset.sum_le_sum fun w _ => (mul_le_mul_right ?_ _).trans (mul_one _).le
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast M.pop_le_total hc w)
  rw [ssa, tilt_tilt _ _ _ h0 htop, sia]
  congr 1
  funext w
  by_cases ht : M.total R w = 0
  · have : M.pop w c = 0 := Nat.le_zero.1 (ht ▸ M.pop_le_total hc w)
    simp [this, ht]
  · exact ENNReal.div_mul_cancel (by exact_mod_cast ht) (ENNReal.natCast_ne_top _)

omit [Fintype C] [DecidableEq C] in
/-- **Cancellation (Dieks, Olum, Bartha–Hitchcock).** If the number of observers with my evidence
is the same number `m` in every world that has any, SIA returns the prior conditioned on there
being such observers. -/
theorem sia_of_pop_const {c : C} {m : ℕ} (hm : m ≠ 0) (h : ∀ w, M.pop w c = m ∨ M.pop w c = 0) :
    M.sia c = tilt M.prior fun w => if M.pop w c = 0 then 0 else 1 := by
  rw [← tilt_const_mul M.prior (fun w => if M.pop w c = 0 then (0 : ℝ≥0∞) else 1)
    (k := (m : ℝ≥0∞)) (by exact_mod_cast hm) (ENNReal.natCast_ne_top _), sia]
  congr 1
  funext w
  rcases h w with hw | hw
  · simp [hw, hm]
  · simp [hw]

end PopulationModel

/-! ### Birth ranks: the Doomsday argument -/

namespace PopulationModel

variable {W : Type*} [Fintype W]

/-- The Doomsday model: the world `w` contains `N w` people in all, with birth ranks
`0, …, N w - 1`, and a person's class is its birth rank. Ranks are taken below `n`. -/
def birthRank (prior : W → ℝ≥0∞) (hprior : ∑ w, prior w = 1) (N : W → ℕ) (n : ℕ) :
    PopulationModel W (Fin n) where
  prior := prior
  sum_prior := hprior
  pop w i := if (i : ℕ) < N w then 1 else 0

variable (prior : W → ℝ≥0∞) (hprior : ∑ w, prior w = 1) (N : W → ℕ) (n : ℕ)

theorem total_birthRank {w : W} (hN : N w ≤ n) :
    (birthRank prior hprior N n).total univ w = N w := by
  simp only [total, birthRank]
  rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hN]
  rfl

/-- **SIA cancels the Doomsday shift** (Olum's (7), Bartha–Hitchcock's (4)). Given the birth
rank `i`, the SIA posterior is the prior conditioned on `i < N w`: the worlds with more than `i`
people keep their prior odds. This is the definition of `sia` unfolded: a world has one observer
of birth rank `i` or none. The cancellation as a product, `N w * (1 / N w)`, is
`tilt_ssa_total` applied to `ssa_birthRank`. -/
theorem sia_birthRank (i : Fin n) (w : W) :
    (birthRank prior hprior N n).sia i w =
      (if (i : ℕ) < N w then prior w else 0) / ∑ w', if (i : ℕ) < N w' then prior w' else 0 := by
  simp only [sia, tilt, birthRank]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> simp

/-- **The Doomsday shift of SSA** (Carter–Leslie as formalised by Bostrom; Olum's (1)–(3)). Given
the birth rank `i`, the SSA posterior with all people as reference class is the prior multiplied
by `1 / N w` on the worlds with `i < N w`, and normalised. -/
theorem ssa_birthRank (hN : ∀ w, N w ≤ n) (i : Fin n) (w : W) :
    (birthRank prior hprior N n).ssa univ i w =
      (if (i : ℕ) < N w then prior w / N w else 0) /
        ∑ w', if (i : ℕ) < N w' then prior w' / N w' else 0 := by
  have e : ∀ w', (birthRank prior hprior N n).prior w' *
      ((((birthRank prior hprior N n).pop w' i : ℕ) : ℝ≥0∞) /
        (birthRank prior hprior N n).total univ w') =
      if (i : ℕ) < N w' then prior w' / N w' else 0 := by
    intro w'
    rw [total_birthRank prior hprior N n (hN w')]
    simp only [birthRank]
    split_ifs
    · simp [div_eq_mul_inv]
    · simp
  simp only [ssa, tilt, e]

end PopulationModel

/-! ### God's coin toss -/

section GodsCoinToss

/-- Olum's *God's coin toss* (§II.A): a fair coin; heads (`false`), ten people in rooms `0–9`;
tails (`true`), a thousand people in rooms `0–999`. -/
noncomputable def godsCoinToss : PopulationModel Bool (Fin 1000) :=
  PopulationModel.birthRank (fun _ => 2⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]) (fun b => bif b then 1000 else 10) 1000

/-- Under SIA, a person in one of the first ten rooms gives heads probability `1/2`. Here the
evidence is the room number `i < 10`; Olum's is "one of the first ten rooms". The likelihood
ratio between the worlds is the same. -/
theorem godsCoinToss_sia (i : Fin 1000) (hi : (i : ℕ) < 10) : godsCoinToss.sia i false = 2⁻¹ := by
  have hi' : (i : ℕ) < 1000 := i.2
  rw [godsCoinToss, PopulationModel.sia_birthRank, Fintype.sum_bool]
  simp only [Bool.cond_false, Bool.cond_true, hi, hi', ↓reduceIte]
  rw [ENNReal.inv_two_add_inv_two, div_one]

/-- Under SSA with all people as reference class, a person in one of the first ten rooms gives
heads probability `100/101` (Olum: "you should now believe that the coin was heads with
probability 0.99"). -/
theorem godsCoinToss_ssa (i : Fin 1000) (hi : (i : ℕ) < 10) :
    godsCoinToss.ssa univ i false = 100 / 101 := by
  have hi' : (i : ℕ) < 1000 := i.2
  rw [godsCoinToss, PopulationModel.ssa_birthRank _ _ _ _ (by rintro (_ | _) <;> simp),
    Fintype.sum_bool]
  simp only [Bool.cond_false, Bool.cond_true, hi, hi', ↓reduceIte]
  have h1 : (2⁻¹ : ℝ≥0∞) / (10 : ℕ) = ((1 / 20 : NNReal) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) from rfl,
      show ((10 : ℕ) : ℝ≥0∞) = ((10 : NNReal) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
    congr 1
    norm_num
  have h2 : (2⁻¹ : ℝ≥0∞) / (1000 : ℕ) = ((1 / 2000 : NNReal) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) from rfl,
      show ((1000 : ℕ) : ℝ≥0∞) = ((1000 : NNReal) : ℝ≥0∞) by norm_num,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]
    congr 1
    norm_num
  rw [h1, h2, ← ENNReal.coe_add, ← ENNReal.coe_div (by norm_num)]
  rw [show (100 / 101 : ℝ≥0∞) = ((100 / 101 : NNReal) : ℝ≥0∞) by
    rw [ENNReal.coe_div (by norm_num)]; norm_num]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

end GodsCoinToss

/-! ### Dilution: SSA with a reference class swamped by bystanders tends to SIA

A census whose reference class contains, besides the observers who share my evidence, a large
number of bystanders who never do, weights a world by `pop / (pop + bystanders)`. When the
bystander counts are `a k + d w` (a common count `a k → ∞` plus a world-dependent offset `d w`
that does not grow) the SSA posterior tends to SIA (`PopulationModel.tendsto_ssa_withBystanders`).
The offsets must stay bounded: bystanders in heads worlds only give limit `0`
(`tendsto_ssa_headsOnly`), and counts `k` against `2k + 1`, both tending to infinity, give `2/3`
at every stage while SIA gives `1/2` (`ssa_proportional`). -/

open Filter Topology

namespace PopulationModel

variable {W C : Type*} [Fintype W] [Fintype C] [DecidableEq C]

/-- The population model `M` with `n w` bystanders added to world `w`, as the class `none`: they
are in the reference class `univ` and see something no observer of `M` sees. -/
def withBystanders (M : PopulationModel W C) (n : W → ℕ) : PopulationModel W (Option C) where
  prior := M.prior
  sum_prior := M.sum_prior
  pop w o := o.elim (n w) (M.pop w)

omit [DecidableEq C] in
theorem total_withBystanders (M : PopulationModel W C) (n : W → ℕ) (w : W) :
    (M.withBystanders n).total univ w = n w + M.total univ w := by
  simp [total, withBystanders, Fintype.sum_option]

omit [Fintype C] [DecidableEq C] in
theorem sia_withBystanders (M : PopulationModel W C) (n : W → ℕ) (c : C) :
    (M.withBystanders n).sia (some c) = M.sia c := rfl

omit [Fintype C] [DecidableEq C] in
@[simp] theorem withBystanders_pop_some (M : PopulationModel W C) (n : W → ℕ) (w : W) (c : C) :
    (M.withBystanders n).pop w (some c) = M.pop w c := rfl

omit [Fintype C] [DecidableEq C] in
@[simp] theorem withBystanders_prior (M : PopulationModel W C) (n : W → ℕ) :
    (M.withBystanders n).prior = M.prior := rfl

theorem natCast_mul_inv_add (c n : ℕ) (hn : n ≠ 0) :
    (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹ = (1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [← inv_inv ((n : ℝ≥0∞) * _)]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hn') (Or.inl (ENNReal.natCast_ne_top n)), inv_inv, Nat.cast_add,
    mul_add, ENNReal.inv_mul_cancel hn' (ENNReal.natCast_ne_top n), add_comm, mul_comm]

theorem tendsto_natCast_mul_inv_add (c : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by simp))
  have h1 : Tendsto (fun n : ℕ => (1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)⁻¹) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add h0
    have h3 := tendsto_inv_iff.2 h2
    rwa [inv_one] at h3
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [natCast_mul_inv_add c n hn]

/-- `a k * (p / (m + a k)) → p` as `a k → ∞`. -/
theorem tendsto_mul_div_add {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) (p m : ℕ) :
    Tendsto (fun k => (a k : ℝ≥0∞) * ((p : ℝ≥0∞) / ((m + a k : ℕ) : ℝ≥0∞))) atTop (𝓝 p) := by
  have := ENNReal.Tendsto.const_mul ((tendsto_natCast_mul_inv_add m).comp ha)
    (Or.inr (ENNReal.natCast_ne_top p)) (a := (p : ℝ≥0∞))
  simp only [mul_one] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, div_eq_mul_inv]
  ring

omit [DecidableEq C] in
/-- **SSA → SIA under dilution.** Add `a k + d w` bystanders to world `w` (a common count
`a k → ∞` and a bounded world-dependent offset `d w`). The census posterior for an observer of
class `c` tends to the SIA posterior, provided some world with prior weight has such an
observer. -/
theorem tendsto_ssa_withBystanders (M : PopulationModel W C) (c : C) {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop) (d : W → ℕ) (h0 : ∑ w, M.prior w * M.pop w c ≠ 0) (w : W) :
    Tendsto (fun k => (M.withBystanders fun w => a k + d w).ssa univ (some c) w) atTop
      (𝓝 (M.sia c w)) := by
  set g : ℕ → W → ℝ≥0∞ := fun k w =>
    (a k : ℝ≥0∞) * ((M.pop w c : ℝ≥0∞) / ((d w + M.total univ w + a k : ℕ) : ℝ≥0∞)) with hg
  have hlim : ∀ w, Tendsto (fun k => g k w) atTop (𝓝 (M.pop w c : ℝ≥0∞)) := fun w =>
    tendsto_mul_div_add ha _ _
  have hden : Tendsto (fun k => ∑ w, M.prior w * g k w) atTop (𝓝 (∑ w, M.prior w * M.pop w c)) :=
    tendsto_finsetSum _ fun w _ => ENNReal.Tendsto.const_mul (hlim w) (Or.inr (M.prior_ne_top w))
  have hdiv := ENNReal.Tendsto.div (ENNReal.Tendsto.const_mul (hlim w)
    (Or.inr (M.prior_ne_top w))) (Or.inr h0) hden
    (Or.inl (ENNReal.sum_ne_top.2 fun w _ => ENNReal.mul_ne_top (M.prior_ne_top w) (by simp)))
  refine hdiv.congr' ?_
  filter_upwards [ha.eventually_ne_atTop 0] with k hk
  have hk0 : (a k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have key : ∀ w, ((M.withBystanders fun w => a k + d w).pop w (some c) : ℝ≥0∞) /
      ((M.withBystanders fun w => a k + d w).total univ w : ℝ≥0∞) * (a k : ℝ≥0∞) = g k w :=
    fun w => by
      rw [total_withBystanders, withBystanders_pop_some, hg,
        show a k + d w + M.total univ w = d w + M.total univ w + a k by omega, mul_comm]
  rw [ssa, ← tilt_const_mul _ _ hk0 (ENNReal.natCast_ne_top _), tilt]
  simp only [key, withBystanders_prior]

/-- One subject in each of two equiprobable worlds (`true` is heads). -/
noncomputable def oneSubject : PopulationModel Bool Unit where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  pop _ _ := 1

theorem oneSubject_sia : oneSubject.sia () true = 2⁻¹ := by
  simp [sia, tilt, oneSubject]
  rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, div_one]

theorem oneSubject_total (b : Bool) : oneSubject.total univ b = 1 := by
  simp [total, oneSubject]

theorem ssa_withBystanders_bool (n : Bool → ℕ) :
    (oneSubject.withBystanders n).ssa univ (some ()) true =
      ((1 + n true : ℕ) : ℝ≥0∞)⁻¹ / (((1 + n true : ℕ) : ℝ≥0∞)⁻¹ + ((1 + n false : ℕ) : ℝ≥0∞)⁻¹)
    := by
  have e : ∀ b, (oneSubject.withBystanders n).total univ b = 1 + n b := fun b => by
    rw [total_withBystanders, oneSubject_total, add_comm]
  simp only [ssa, tilt, Fintype.sum_bool, e, withBystanders_pop_some, withBystanders_prior]
  simp only [oneSubject, Nat.cast_one, one_div]
  rw [← mul_add, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- **Bystanders in heads worlds only**: the SSA answer tends to `0`, not to SIA's `1/2`. -/
theorem tendsto_ssa_headsOnly :
    Tendsto (fun k : ℕ => (oneSubject.withBystanders fun w => bif w then k else 0).ssa univ
      (some ()) true) atTop (𝓝 0) ∧ oneSubject.sia () true ≠ 0 := by
  refine ⟨?_, by rw [oneSubject_sia]; simp⟩
  have hx : Tendsto (fun k : ℕ => (((1 + k : ℕ)) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun k => Nat.le_add_left k 1) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le)
    fun k => ?_
  rw [ssa_withBystanders_bool]
  simp only [Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.cast_one, inv_one]
  exact (ENNReal.div_le_div_left (le_add_self : (1 : ℝ≥0∞) ≤ _ + 1) _).trans (div_one _).le

/-- **Bystander counts `k` (heads) and `2k + 1` (tails)**: both tend to infinity, yet the SSA
answer is `(1 + 2⁻¹)⁻¹ = 2/3` at every stage, not SIA's `1/2`. -/
theorem ssa_proportional (k : ℕ) :
    (oneSubject.withBystanders fun w => bif w then k else 2 * k + 1).ssa univ (some ()) true =
      (1 + 2⁻¹)⁻¹ ∧ (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ oneSubject.sia () true := by
  constructor
  · rw [ssa_withBystanders_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    set x : ℝ≥0∞ := ((1 + k : ℕ) : ℝ≥0∞)⁻¹
    have hx0 : x ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    have hxt : x ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))
    have h2 : (((1 + (2 * k + 1)) : ℕ) : ℝ≥0∞)⁻¹ = 2⁻¹ * x := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      congr 1
      push_cast
      ring
    rw [h2, show x + 2⁻¹ * x = (1 + 2⁻¹) * x by ring]
    calc x / ((1 + 2⁻¹) * x) = 1 * x / ((1 + 2⁻¹) * x) := by rw [one_mul]
      _ = 1 / (1 + 2⁻¹) := ENNReal.mul_div_mul_right _ _ hx0 hxt
      _ = (1 + 2⁻¹)⁻¹ := one_div _
  · rw [oneSubject_sia]
    intro h
    have h' := congrArg (·⁻¹) h
    simp only [inv_inv] at h'
    have hlt : (1 : ℝ≥0∞) + 2⁻¹ < 1 + 1 :=
      ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    rw [one_add_one_eq_two] at hlt
    exact hlt.ne h'

end PopulationModel

#print axioms PopulationModel.tendsto_ssa_withBystanders
#print axioms PopulationModel.tendsto_ssa_headsOnly
#print axioms PopulationModel.ssa_proportional

/-! ### Galaxy models: an anthropic update on an uncertain Drake equation

Sandberg, Drexler and Ord compute the prior probability that the galaxy contains no (other)
civilisation when the parameters of the Drake equation are uncertain, and update it on the Fermi
observation; they do not update on our own existence. Here that update is made with the address
(SIA) and census (SSA) bridges. A *galaxy model* has finitely many parameter values `θ` with a
prior and, for each `θ`, a distribution of the number `k` of civilisations; a civilisation is
*alone* when `k = 1`.

* `GalaxyModel.sia_alone_eq`, `GalaxyModel.ssa_alone_eq`: `P(alone | I exist)` is
  `E[P_θ(k = 1)] / E[E_θ k]` under SIA and `E[P_θ(k = 1)] / E[P_θ(k ≥ 1)]` under SSA (both are
  `PopulationModel.normalizedRule_address`/`_census`).
* `GalaxyModel.sia_alone_le_inv_mean`: under SIA, `P(alone) ≤ 1 / E[N]`; the heavy lower tail
  of `N`, which dissolves the paradox in the paper, does not enter.
* `GalaxyModel.sia_alone_le_ssa_alone`, `GalaxyModel.sia_eq_ssa_alone`,
  `GalaxyModel.sum_sia_alone`: SIA makes being alone at most as likely as SSA; after "I exist
  and I am alone" they agree, and the parameter posterior is the prior reweighted by
  `P_θ(k = 1)`.
* `GalaxyModel.sia_alone_ofSites`, `GalaxyModel.sia_alone_ofSites_le`: for `n + 1` independent
  sites SIA gives `E[p (1 - p)^n] / E[p] ≤ E[(1 - p)^n]`, the paper's value (Chebyshev's sum
  inequality, `sum_mul_mul_le_of_antivary`).
* Negative test: `exampleSites_noUpdate`, `exampleSites_sia` (paper's value `1/2`, SIA `0`).

Fidelity: the paper (Sandberg, Drexler, Ord, *Dissolving the Fermi paradox*, arXiv:1806.02404,
2018) makes no SIA or SSA update; these are additions and show no error in it. Assumed: one
galaxy and nothing outside it; "alone" means exactly one civilisation; an observer is a
civilisation. Not shown: that the census value approaches `E[(1 - p)^n]` in a universe of many
galaxies (in one galaxy it does not). -/

/-- A galaxy with an uncertain parameter: a prior on the parameter values and, for each value, a
distribution of the number of civilisations (at most `n + 1`). -/
structure GalaxyModel (Θ : Type*) [Fintype Θ] (n : ℕ) where
  /-- The prior probability of each parameter value. -/
  prior : Θ → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ θ, prior θ = 1
  /-- The probability of `k` civilisations when the parameter is `θ`. -/
  count : Θ → Fin (n + 2) → ℝ≥0∞
  /-- For each parameter value the counts have a probability distribution. -/
  sum_count : ∀ θ, ∑ k, count θ k = 1

namespace GalaxyModel

variable {Θ : Type*} [Fintype Θ] {n : ℕ} (G : GalaxyModel Θ n)

/-- The population model of a galaxy model. The worlds are the pairs (parameter, number of
civilisations); the class `true` is "alone" and the class `false` is "not alone". -/
noncomputable def toPopulation : PopulationModel (Θ × Fin (n + 2)) Bool where
  prior w := G.prior w.1 * G.count w.1 w.2
  sum_prior := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, G.sum_count, mul_one, G.sum_prior]
  pop w c := bif c then (if (w.2 : ℕ) = 1 then 1 else 0) else (if 2 ≤ (w.2 : ℕ) then w.2 else 0)

/-- The expected number of civilisations when the parameter is `θ`. -/
noncomputable def mean (θ : Θ) : ℝ≥0∞ := ∑ k : Fin (n + 2), G.count θ k * ((k : ℕ) : ℝ≥0∞)

/-- The probability of exactly one civilisation when the parameter is `θ`. -/
def one (θ : Θ) : ℝ≥0∞ := G.count θ 1

/-- The probability of at least one civilisation when the parameter is `θ`. -/
noncomputable def occupied (θ : Θ) : ℝ≥0∞ :=
  ∑ k : Fin (n + 2), if (k : ℕ) = 0 then 0 else G.count θ k

theorem one_le_one (θ : Θ) : G.one θ ≤ 1 :=
  G.sum_count θ ▸ Finset.single_le_sum (f := G.count θ) (fun _ _ => zero_le) (mem_univ 1)

theorem occupied_le_mean (θ : Θ) : G.occupied θ ≤ G.mean θ :=
  Finset.sum_le_sum fun k _ => by
    split_ifs with h
    · exact zero_le
    · calc G.count θ k = G.count θ k * 1 := (mul_one _).symm
        _ ≤ G.count θ k * ((k : ℕ) : ℝ≥0∞) :=
          mul_le_mul_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h) _

theorem total_toPopulation (w : Θ × Fin (n + 2)) : G.toPopulation.total univ w = w.2 := by
  simp only [PopulationModel.total, toPopulation, Fintype.sum_bool, Bool.cond_true,
    Bool.cond_false]
  split_ifs <;> omega

private theorem sum_alone :
    ∑ w, G.toPopulation.prior w * (G.toPopulation.pop w true : ℝ≥0∞) =
      ∑ θ, G.prior θ * G.one θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_eq_single (1 : Fin (n + 2))]
  · simp [toPopulation, one]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (by simpa using h))
    simp [toPopulation, this]
  · simp

private theorem sum_alone_div :
    ∑ w, G.toPopulation.prior w *
        ((G.toPopulation.pop w true : ℝ≥0∞) / G.toPopulation.total univ w) =
      ∑ θ, G.prior θ * G.one θ := by
  rw [← G.sum_alone]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [G.total_toPopulation]
  by_cases h : (w.2 : ℕ) = 1
  · simp [toPopulation, h]
  · simp [toPopulation, h]

private theorem sum_total :
    ∑ w, G.toPopulation.prior w * (G.toPopulation.total univ w : ℝ≥0∞) =
      ∑ θ, G.prior θ * G.mean θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [G.total_toPopulation]
    exact mul_assoc _ _ _

private theorem sum_occupied :
    ∑ w, G.toPopulation.prior w * (if G.toPopulation.total univ w = 0 then 0 else 1) =
      ∑ θ, G.prior θ * G.occupied θ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [occupied, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.total_toPopulation]
  split_ifs <;> simp [toPopulation]

/-- **SIA: the probability of being alone, given that I exist**, is the prior probability of
exactly one civilisation over the prior mean number of civilisations. -/
theorem sia_alone_eq (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true =
      (∑ θ, G.prior θ * G.one θ) / ∑ θ, G.prior θ * G.mean θ := by
  rw [PopulationModel.normalizedRule_address, G.sum_alone, G.sum_total]

/-- **SSA: the probability of being alone, given that I exist**, is the prior probability of
exactly one civilisation over the prior probability of at least one. -/
theorem ssa_alone_eq (h : List Bool) :
    (G.toPopulation.toExperiment univ).censusBridge.normalizedRule h true =
      (∑ θ, G.prior θ * G.one θ) / ∑ θ, G.prior θ * G.occupied θ := by
  rw [PopulationModel.normalizedRule_census, G.sum_alone_div, G.sum_occupied]

/-- **Under SIA the probability of being alone is at most the reciprocal of the prior mean
number of civilisations.** -/
theorem sia_alone_le_inv_mean (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true ≤
      (∑ θ, G.prior θ * G.mean θ)⁻¹ := by
  rw [G.sia_alone_eq, ← one_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [← G.sum_prior]
  exact Finset.sum_le_sum fun θ _ => (mul_le_mul_right (G.one_le_one θ) _).trans (mul_one _).le

/-- SIA makes being alone at most as likely as SSA does. -/
theorem sia_alone_le_ssa_alone (h : List Bool) :
    (G.toPopulation.toExperiment univ).addressBridge.normalizedRule h true ≤
      (G.toPopulation.toExperiment univ).censusBridge.normalizedRule h true := by
  rw [G.sia_alone_eq, G.ssa_alone_eq]
  exact ENNReal.div_le_div_left
    (Finset.sum_le_sum fun θ _ => mul_le_mul_right (G.occupied_le_mean θ) _) _

/-- **After the full observation the bridges agree.** Given "I exist and I am alone", SIA and
SSA give the same posterior over the worlds. -/
theorem sia_eq_ssa_alone : G.toPopulation.sia true = G.toPopulation.ssa univ true := by
  rw [PopulationModel.sia, PopulationModel.ssa]
  congr 1
  funext w
  rw [G.total_toPopulation]
  by_cases h : (w.2 : ℕ) = 1
  · simp [toPopulation, h]
  · simp [toPopulation, h]

/-- The posterior of the parameter after "I exist and I am alone": the prior reweighted by the
probability of exactly one civilisation. -/
theorem sum_sia_alone (θ : Θ) :
    ∑ k, G.toPopulation.sia true (θ, k) = tilt G.prior G.one θ := by
  simp only [PopulationModel.sia, tilt, div_eq_mul_inv]
  rw [G.sum_alone, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (1 : Fin (n + 2))]
  · simp [toPopulation, one]
  · intro k _ hk
    have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext (by simpa using h))
    simp [toPopulation, this]
  · simp

end GalaxyModel

/-! ### Independent sites -/

/-- The binomial probability of `k` inhabited sites out of `n + 1`, each inhabited with
probability `p`. -/
noncomputable def binomial (n : ℕ) (p : ℝ≥0∞) (k : Fin (n + 2)) : ℝ≥0∞ :=
  ((n + 1).choose k : ℝ≥0∞) * p ^ (k : ℕ) * (1 - p) ^ (n + 1 - k)

theorem sum_binomial (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) : ∑ k, binomial n p k = 1 := by
  have h := add_pow p (1 - p) (n + 1)
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((n + 1).choose k : ℝ≥0∞) * p ^ k *
    (1 - p) ^ (n + 1 - k)) (n + 2)).trans (Eq.trans ?_ h.symm)
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sum_binomial_mul (n : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∑ k, binomial n p k * ((k : ℕ) : ℝ≥0∞) = (n + 1) * p := by
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((n + 1).choose k : ℝ≥0∞) * p ^ k *
    (1 - p) ^ (n + 1 - k) * (k : ℝ≥0∞)) (n + 2)).trans ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have h := add_pow p (1 - p) n
  rw [add_tsub_cancel_of_le hp, one_pow] at h
  calc ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) *
        (1 - p) ^ (n + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ≥0∞)
      = ∑ k ∈ range (n + 1), (n + 1) * p * (p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ≥0∞)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hc : ((n + 1 : ℕ) : ℝ≥0∞) * (n.choose k : ℝ≥0∞) =
            ((n + 1).choose (k + 1) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n k
        rw [Nat.add_sub_add_right, pow_succ]
        calc ((n + 1).choose (k + 1) : ℝ≥0∞) * (p ^ k * p) * (1 - p) ^ (n - k) *
              ((k + 1 : ℕ) : ℝ≥0∞)
            = ((n + 1).choose (k + 1) : ℝ≥0∞) * ((k + 1 : ℕ) : ℝ≥0∞) *
                (p * (p ^ k * (1 - p) ^ (n - k))) := by ring
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * (n.choose k : ℝ≥0∞) * (p * (p ^ k * (1 - p) ^ (n - k))) := by
              rw [hc]
          _ = _ := by push_cast; ring
    _ = (n + 1) * p := by rw [← Finset.mul_sum, ← h, mul_one]

namespace GalaxyModel

variable {Θ : Type*} [Fintype Θ]

/-- The Drake-like galaxy: `n + 1` sites, each inhabited independently with the uncertain
probability `p θ`. -/
noncomputable def ofSites (n : ℕ) (prior : Θ → ℝ≥0∞) (hprior : ∑ θ, prior θ = 1) (p : Θ → ℝ≥0∞)
    (hp : ∀ θ, p θ ≤ 1) : GalaxyModel Θ n where
  prior := prior
  sum_prior := hprior
  count θ := binomial n (p θ)
  sum_count θ := sum_binomial n (hp θ)

variable (n : ℕ) (prior : Θ → ℝ≥0∞) (hprior : ∑ θ, prior θ = 1) (p : Θ → ℝ≥0∞)
  (hp : ∀ θ, p θ ≤ 1)

theorem mean_ofSites (θ : Θ) : (ofSites n prior hprior p hp).mean θ = (n + 1) * p θ :=
  sum_binomial_mul n (hp θ)

theorem one_ofSites (θ : Θ) :
    (ofSites n prior hprior p hp).one θ = (n + 1) * (p θ * (1 - p θ) ^ n) := by
  simp only [one, ofSites, binomial, Fin.val_one, Nat.choose_one_right, pow_one,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- **SIA for independent sites**: the probability of being alone, given that I exist, is
`E[p (1 - p)^n] / E[p]`. -/
theorem sia_alone_ofSites (h : List Bool) :
    ((ofSites n prior hprior p hp).toPopulation.toExperiment univ).addressBridge.normalizedRule h
        true = (∑ θ, prior θ * (p θ * (1 - p θ) ^ n)) / ∑ θ, prior θ * p θ := by
  rw [sia_alone_eq]
  simp only [mean_ofSites, one_ofSites]
  have e1 : ∑ θ, (ofSites n prior hprior p hp).prior θ * ((n + 1 : ℝ≥0∞) * (p θ * (1 - p θ) ^ n)) =
      (n + 1 : ℝ≥0∞) * ∑ θ, prior θ * (p θ * (1 - p θ) ^ n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ofSites]; ring
  have e2 : ∑ θ, (ofSites n prior hprior p hp).prior θ * ((n + 1 : ℝ≥0∞) * p θ) =
      (n + 1 : ℝ≥0∞) * ∑ θ, prior θ * p θ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ofSites]; ring
  rw [e1, e2, ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]

/-- **SIA makes being alone less likely than the prior probability that the other sites are
empty**: `E[p (1 - p)^n] / E[p] ≤ E[(1 - p)^n]`. -/
theorem sia_alone_ofSites_le (h : List Bool) :
    ((ofSites n prior hprior p hp).toPopulation.toExperiment univ).addressBridge.normalizedRule h
        true ≤ ∑ θ, prior θ * (1 - p θ) ^ n := by
  rw [sia_alone_ofSites]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact sum_mul_mul_le_of_antivary hprior fun θ θ' hle =>
    pow_le_pow_left' (tsub_le_tsub_left hle 1) n

end GalaxyModel

/-! ### An example -/

/-- A two-point prior on the site probability: `p = 0` or `p = 1`, with probability `1/2` each,
for `n + 2` sites. Hand-picked numbers. -/
noncomputable def exampleSites (n : ℕ) : GalaxyModel Bool (n + 1) :=
  GalaxyModel.ofSites (n + 1) (fun _ => 2⁻¹)
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]) (fun b => bif b then 1 else 0)
    (by rintro (_ | _) <;> simp)

/-- In the example, the prior probability that the other `n + 1` sites are empty (the quantity
of Sandberg, Drexler and Ord) is `1/2`. -/
theorem exampleSites_noUpdate (n : ℕ) :
    ∑ θ : Bool, (2⁻¹ : ℝ≥0∞) * (1 - (bif θ then (1 : ℝ≥0∞) else 0)) ^ (n + 1) = 2⁻¹ := by
  simp

/-- In the example, the SIA probability of being alone is `0`. -/
theorem exampleSites_sia (n : ℕ) (h : List Bool) :
    ((exampleSites n).toPopulation.toExperiment univ).addressBridge.normalizedRule h true = 0 := by
  rw [exampleSites, GalaxyModel.sia_alone_ofSites]
  simp

end SOA.Stream
