import SOA.Papers.Olum.Population

/-!
# Grace's SIA Doomsday: anthropic reasoning in the Great Filter

Katja Grace's model (thesis, chapter 3): the development of life at a star passes through stages
`0, 1, …, s` (star, life, intelligence, technology, …, visible expansion). A possible world fixes
how hard each step is. Here a world `w` fixes the number `reach w j` of stars that reach stage
`j` (her "number of stars × total filter strength before stage `j`"), and every star at stage `j`
carries `size j` observers. The observer knows its stage `k` and nothing else.

`FilterModel.toPopulation` is the population model of `SOA.Papers.Olum.Population`, so its SIA
and SSA posteriors are the world posteriors of the address and census bridges
(`PopulationModel.posterior_address`, `PopulationModel.posterior_census`).

## Main results

* `FilterModel.sia_eq`: Grace's equation (6). The SIA posterior of a world is its prior times the
  number of stars that reach our stage, normalised. The populations per star cancel, and only
  the total filter before our stage matters (her Figure 2).
* `FilterModel.ssa_eq`: her equation (7). The SSA posterior is the prior times
  `reach w k * size k / ∑ j ∈ R, reach w j * size j`, normalised.
* `FilterModel.sum_prior_le_siaProb_fixed`: **the SIA shift with a fixed total filter.** If the
  same number of stars passes the whole filter in every world, SIA raises the probability that
  at most a fraction `n / d` of the stars at our stage pass the rest of it, for every `n / d`.
* `FilterModel.sum_prior_le_siaProb_minFilter`: **the SIA shift with a minimum total filter.** If
  the steps before and after our stage are independent a priori and the prior is conditioned on
  at most `t` stars passing the whole filter, SIA raises the probability that the future pass
  fraction is at most `n / d`, for every `n / d`.
* `FilterModel.siaProb_eq_of_indep`: with independent steps and *no* condition on the total
  filter, SIA leaves the distribution of the future steps unchanged.
* `FilterModel.sum_prior_le_ssaProb_indep`: **the SSA shift needs no minimum filter.** With
  independent steps, SSA raises the probability of every event on which the future part of the
  reference class is smaller than off it.
* `FilterModel.sum_prior_le_mixProb_indep`: so does every mixture of the address and the census
  bridge (the world posterior of `Experiment.posterior_obs_mix`).
* `FilterModel.ssaWeight_eq_of_scale`: filters before the whole reference class do not change the
  SSA weight (her Figure 10).
* `FilterModel.sia_div_sia`: under SIA the odds of two worlds are the prior odds times the ratio
  of the numbers of stars at our stage (§4.5.2).
* `blog_sia`: the three-world example of her post, with ratio `1 : 1 : 3`.
* `counter_siaProb_lt`: **the hypothesis is needed.** With a minimum total filter and a prior in
  which past and future steps are dependent, SIA can lower the probability of a strong future
  filter.

## Fidelity

* **Source claims.** Thesis §3.3: "the effect of SIA is to multiply the prior probability of a
  combination of filters by the chance of getting to our stage with that set of filters", (6)
  `P'(f₁ = a, …) = P(f₁ = a, …) · a · b · … · k · z`. §3.6: "SIA always implies filters in our
  future are likely to be stronger than we otherwise estimate, as long as we have any uncertainty
  about their strength." §4.3: "Unlike SIA, SSA favors future filters even when there is no
  minimum total filter." §3.2: "We shall from here on treat the minimum total filter strength as
  a single value". Post: "we are much more likely to be in worlds where the filter is ahead than
  behind", with likelihood ratio `1 : 1 : 3`.
* **Proved.** (6) and (7) as stated. The shift of §3.6 in the two cases the thesis works with: a
  total filter of one fixed value (`sum_prior_le_siaProb_fixed`, the post's model, where one
  planet reaches the last stage in every world), and independent priors for the steps
  conditioned on a minimum total filter (`sum_prior_le_siaProb_minFilter`, the model of her
  Table 1 and Figure 3). The inequalities are weak (`≤`): with no uncertainty they are
  equalities. The statement of §4.3 in both directions (`siaProb_eq_of_indep`,
  `sum_prior_le_ssaProb_indep`).
* **Needs a hypothesis on the prior.** §3.6 ("always … as long as we have any uncertainty") and
  §4.5.3 ("given any prior over the strengths of filter steps … This update will reliably
  include larger future filters if there is any uncertainty about their strength in the prior")
  state the shift for every prior. `counter_siaProb_lt` has a minimum total filter, uncertainty
  about the future filter, and an SIA posterior that favours the *weaker* future filter (`1/6`
  against a prior of `1/2` for the strong one). The prior there makes the past and future steps
  dependent (strong past filter with strong future filter). Every prior the thesis itself uses
  (Tables 1 and 2: independent steps, then conditioned on the minimum total filter) satisfies
  the hypothesis of `sum_prior_le_siaProb_minFilter`, so its worked results are not affected;
  the finding concerns the two summary sentences only.
* **Assumed.** Populations are deterministic given the world (the thesis uses expected
  populations); the population per star at a stage does not depend on the world (thesis §4.5.6);
  the observer's evidence is its stage.
* **Excluded.** FNC (§3.5); narrower reference classes than a set of stages (§3.4.2.1); the
  numerical example of Figures 3 and 11.
* **Non-vacuity.** `blogModel` satisfies the hypothesis of `sum_prior_le_siaProb_fixed`
  (`blog_fixed`); `rr2_minFilter` shows that the kernel of a minimum total filter is reverse
  regular, and `pairModel_shift` applies `sum_prior_le_siaProb_minFilter` to a two-by-two model.
  `indepModel_ssa_shift` applies `sum_prior_le_ssaProb_indep` to a two-by-two model with a
  reference class of our stage and one later stage (`c = a = b` the number of stars at our
  stage, `f` the future pass count). No instance of `sum_prior_le_mixProb_indep` is constructed.

## References

* K. Grace, *Anthropic reasoning in the Great Filter*, BSc (Hons) thesis, Australian National
  University, 2010. Read: chapters 3 and 4, §5.1–5.2.
* K. Grace, *SIA doomsday: The filter is ahead*, Meteuphoric, 23 March 2010,
  `meteuphoric.com/2010/03/23/sia-doomsday-the-filter-is-ahead/`. Read in full (text; the two
  diagrams are described by the text and by the ratios `3 : 5 : 7` and `1 : 1 : 3`).
* K. D. Olum, *The doomsday argument and the number of possible observers*, Philosophical
  Quarterly 52 (2002) 164–184, arXiv:gr-qc/0009081.
-/

open scoped ENNReal
open Finset

namespace SOA.Stream

/-- Grace's Great Filter model: worlds with a prior; the number of stars that reach each of the
stages `0, …, s` in each world; and the number of observers per star at each stage. -/
structure FilterModel (W : Type*) [Fintype W] (s : ℕ) where
  /-- The prior probability of each world (each combination of filter strengths). -/
  prior : W → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ w, prior w = 1
  /-- The number of stars that reach stage `j` in the world `w`. -/
  reach : W → Fin (s + 1) → ℕ
  /-- The number of observers at stage `j` per star that reaches it. -/
  size : Fin (s + 1) → ℕ

namespace FilterModel

variable {W : Type*} [Fintype W] {s : ℕ} (F : FilterModel W s)

/-- The population model of a filter model: the classes are the stages. -/
def toPopulation : PopulationModel W (Fin (s + 1)) where
  prior := F.prior
  sum_prior := F.sum_prior
  pop w j := F.reach w j * F.size j

/-- The SIA probability of an event for an observer at stage `k`. -/
noncomputable def siaProb (k : Fin (s + 1)) (A : Finset W) : ℝ≥0∞ :=
  ∑ w ∈ A, F.toPopulation.sia k w

/-- The SSA probability of an event for an observer at stage `k` with reference class `R`. -/
noncomputable def ssaProb (R : Finset (Fin (s + 1))) (k : Fin (s + 1)) (A : Finset W) : ℝ≥0∞ :=
  ∑ w ∈ A, F.toPopulation.ssa R k w

/-- The SSA weight of a world: the fraction of the reference class that is at stage `k`. -/
noncomputable def ssaWeight (R : Finset (Fin (s + 1))) (k : Fin (s + 1)) (w : W) : ℝ≥0∞ :=
  (F.reach w k * F.size k : ℕ) / (∑ j ∈ R, F.reach w j * F.size j : ℕ)

theorem prior_ne_top (w : W) : F.prior w ≠ ⊤ := F.toPopulation.prior_ne_top w

theorem sum_prior_mul_natCast_ne_top (f : W → ℕ) : ∑ w, F.prior w * (f w : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun w _ => ENNReal.mul_ne_top (F.prior_ne_top w) (ENNReal.natCast_ne_top _)

/-- **Grace's equation (6).** The SIA posterior is the prior reweighted by the number of stars
that reach our stage. The number of observers per star cancels. -/
theorem sia_eq {k : Fin (s + 1)} (hk : F.size k ≠ 0) :
    F.toPopulation.sia k = tilt F.prior fun w => (F.reach w k : ℝ≥0∞) := by
  rw [← tilt_const_mul F.prior (fun w => (F.reach w k : ℝ≥0∞)) (k := (F.size k : ℝ≥0∞))
    (by exact_mod_cast hk) (ENNReal.natCast_ne_top _)]
  simp only [PopulationModel.sia, toPopulation, Nat.cast_mul]

theorem siaProb_eq {k : Fin (s + 1)} (hk : F.size k ≠ 0) (A : Finset W) :
    F.siaProb k A = tiltProb F.prior (fun w => (F.reach w k : ℝ≥0∞)) A := by
  rw [siaProb, F.sia_eq hk, tiltProb]

/-- **Grace's equation (7).** The SSA posterior is the prior reweighted by the fraction of the
reference class that is at our stage. This is the definition of `ssa` unfolded; that it is the
world posterior of the census bridge is `PopulationModel.posterior_census`. -/
theorem ssa_eq (R : Finset (Fin (s + 1))) (k : Fin (s + 1)) :
    F.toPopulation.ssa R k = tilt F.prior (F.ssaWeight R k) := rfl

theorem ssaProb_eq (R : Finset (Fin (s + 1))) (k : Fin (s + 1)) (A : Finset W) :
    F.ssaProb R k A = tiltProb F.prior (F.ssaWeight R k) A := rfl

/-- Under SIA the odds of two worlds are the prior odds times the ratio of the numbers of stars
at our stage (§4.5.2: a filter step of strength `x` moved from our future to our past divides
the odds by `x`). -/
theorem sia_div_sia {k : Fin (s + 1)} (hk : F.size k ≠ 0) (w w' : W)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    F.toPopulation.sia k w / F.toPopulation.sia k w' =
      F.prior w * F.reach w k / (F.prior w' * F.reach w' k) := by
  rw [F.sia_eq hk]
  exact tilt_div_tilt _ _ w w' h0 (F.sum_prior_mul_natCast_ne_top _)

/-! ### The SIA shift -/

/-- The event "at most the fraction `n / d` of the stars at stage `k` reach the last stage":
the filter ahead of stage `k` is at least as strong as `n / d`. -/
def lateFilter (k : Fin (s + 1)) (n d : ℕ) : Finset W :=
  univ.filter fun w => F.reach w (Fin.last s) * d ≤ n * F.reach w k

/-- **SIA favours worlds with many stars at our stage.** -/
theorem sum_prior_le_siaProb_reach {k : Fin (s + 1)} (hk : F.size k ≠ 0) (m : ℕ)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    ∑ w ∈ univ.filter (fun w => m ≤ F.reach w k), F.prior w ≤
      F.siaProb k (univ.filter fun w => m ≤ F.reach w k) := by
  rw [F.siaProb_eq hk]
  refine sum_le_tiltProb F.sum_prior _ h0 (F.sum_prior_mul_natCast_ne_top _) fun w hw w' hw' => ?_
  have h1 : m ≤ F.reach w k := (Finset.mem_filter.1 hw).2
  have h2 : F.reach w' k < m := by simpa using hw'
  exact_mod_cast (h2.trans_le h1).le

/-- **The SIA shift towards a late filter, for a fixed total filter.** If in every world exactly
`t` stars pass the whole filter, then for an observer at stage `k` SIA raises the probability
that the filter ahead is at least as strong as `n / d`, for every `n / d`. -/
theorem sum_prior_le_siaProb_fixed {k : Fin (s + 1)} (hk : F.size k ≠ 0) {t : ℕ}
    (hfix : ∀ w, F.reach w (Fin.last s) = t) (n d : ℕ)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    ∑ w ∈ F.lateFilter k n d, F.prior w ≤ F.siaProb k (F.lateFilter k n d) := by
  rw [F.siaProb_eq hk]
  refine sum_le_tiltProb F.sum_prior _ h0 (F.sum_prior_mul_natCast_ne_top _) fun w hw w' hw' => ?_
  have h1 : t * d ≤ n * F.reach w k := by simpa [lateFilter, hfix] using hw
  have h2 : n * F.reach w' k < t * d := by simpa [lateFilter, hfix] using hw'
  have h3 : n * F.reach w' k < n * F.reach w k := h2.trans_le h1
  exact_mod_cast (Nat.lt_of_mul_lt_mul_left h3).le

end FilterModel

namespace FilterModel

variable {W : Type*} [Fintype W] {s : ℕ} (F : FilterModel W s)

/-- **Filters before the whole reference class make no difference to SSA** (Grace, Figure 10).
If the numbers of stars at all stages of the reference class and at our stage differ between two
worlds by one common factor `d / c`, the two worlds have the same SSA weight. -/
theorem ssaWeight_eq_of_scale (R : Finset (Fin (s + 1))) (k : Fin (s + 1)) {w w' : W} {c d : ℕ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hk : F.reach w' k * c = F.reach w k * d)
    (hR : ∀ j ∈ R, F.reach w' j * c = F.reach w j * d) :
    F.ssaWeight R k w' = F.ssaWeight R k w := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  rw [ssaWeight, ssaWeight, ← ENNReal.mul_div_mul_right _ _ hc' (ENNReal.natCast_ne_top c),
    ← ENNReal.mul_div_mul_right ((F.reach w k * F.size k : ℕ) : ℝ≥0∞) _ hd'
      (ENNReal.natCast_ne_top d)]
  have e1 : F.reach w' k * F.size k * c = F.reach w k * F.size k * d := by
    calc F.reach w' k * F.size k * c = F.reach w' k * c * F.size k := by ring
      _ = F.reach w k * d * F.size k := by rw [hk]
      _ = F.reach w k * F.size k * d := by ring
  have e2 : (∑ j ∈ R, F.reach w' j * F.size j) * c = (∑ j ∈ R, F.reach w j * F.size j) * d := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    calc F.reach w' j * F.size j * c = F.reach w' j * c * F.size j := by ring
      _ = F.reach w j * d * F.size j := by rw [hR j hj]
      _ = F.reach w j * F.size j * d := by ring
  congr 1 <;> exact_mod_cast ‹_›

end FilterModel

/-! ### Independent steps -/

section Product

variable {P Q : Type*} [Fintype P] [Fintype Q] {s : ℕ}

omit [Fintype P] [Fintype Q] in
/-- The kernel of a minimum total filter, `u p * v q ≤ t`, is reverse regular of order two. -/
theorem rr2_minFilter (u : P → ℕ) (v : Q → ℕ) (t : ℕ) (p p' : P) (q q' : Q) (hu : u p < u p')
    (hv : v q < v q') :
    (if u p * v q ≤ t then (1 : ℝ≥0∞) else 0) * (if u p' * v q' ≤ t then 1 else 0) ≤
      (if u p * v q' ≤ t then 1 else 0) * (if u p' * v q ≤ t then 1 else 0) := by
  by_cases h : u p' * v q' ≤ t
  · have h1 : u p * v q' ≤ t := (Nat.mul_le_mul_right _ hu.le).trans h
    have h2 : u p' * v q ≤ t := (Nat.mul_le_mul_left _ hv.le).trans h
    have h3 : u p * v q ≤ t := (Nat.mul_le_mul_right _ hu.le).trans h2
    simp [h, h1, h2, h3]
  · simp [h]

namespace FilterModel

variable (F : FilterModel (P × Q) s)

/-- **The SIA shift for independent steps and a reverse regular constraint.** Let a world be a
pair `(p, q)` of a past and a future, with `u p` stars at our stage. Let the prior be
`z * (μ p * ν q * K p q)` with `K` reverse regular of order two for `u` and a score `v` of the
future. Then SIA raises the probability of every strict sublevel set `B` of `v`. -/
theorem sum_prior_le_siaProb_kernel {k : Fin (s + 1)} (hk : F.size k ≠ 0) (u : P → ℕ) (v : Q → ℕ)
    (μ : P → ℝ≥0∞) (ν : Q → ℝ≥0∞) (K : P → Q → ℝ≥0∞) (z : ℝ≥0∞) (B : Finset Q)
    (hu : ∀ p q, F.reach (p, q) k = u p) (hprior : ∀ p q, F.prior (p, q) = z * (μ p * ν q * K p q))
    (hμ : ∀ p, μ p ≠ ⊤) (hν : ∀ q, ν q ≠ ⊤) (hKtop : ∀ p q, K p q ≠ ⊤)
    (hB : ∀ q ∈ B, ∀ q' ∉ B, v q < v q')
    (hK : ∀ p p' q q', u p < u p' → v q < v q' → K p q * K p' q' ≤ K p q' * K p' q)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    ∑ w ∈ univ ×ˢ B, F.prior w ≤ F.siaProb k (univ ×ˢ B) := by
  rw [F.siaProb_eq hk, tiltProb_eq,
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (F.sum_prior_mul_natCast_ne_top _))]
  have key := tilt_kernel_ge μ ν K u v B hμ hν hKtop hB hK
  have hS : z * ∑ p, ∑ q, μ p * ν q * K p q = 1 := by
    rw [← F.sum_prior, Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.mul_sum, hprior]
  have e1 : ∑ w ∈ univ ×ˢ B, F.prior w = z * ∑ p, ∑ q ∈ B, μ p * ν q * K p q := by
    rw [Finset.sum_product, Finset.mul_sum]
    simp only [Finset.mul_sum, hprior]
  have e2 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) = z * ∑ p, ∑ q, μ p * ν q * K p q * u p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.mul_sum, hprior, hu, mul_assoc]
  have e3 : ∑ w ∈ univ ×ˢ B, F.prior w * (F.reach w k : ℝ≥0∞) =
      z * ∑ p, ∑ q ∈ B, μ p * ν q * K p q * u p := by
    rw [Finset.sum_product, Finset.mul_sum]
    simp only [Finset.mul_sum, hprior, hu, mul_assoc]
  rw [e1, e2, e3]
  calc z * (∑ p, ∑ q ∈ B, μ p * ν q * K p q) * (z * ∑ p, ∑ q, μ p * ν q * K p q * u p)
      = z * z * ((∑ p, ∑ q, μ p * ν q * K p q * u p) * ∑ p, ∑ q ∈ B, μ p * ν q * K p q) := by ring
    _ ≤ z * z * ((∑ p, ∑ q ∈ B, μ p * ν q * K p q * u p) * ∑ p, ∑ q, μ p * ν q * K p q) :=
        mul_le_mul_right key _
    _ = z * (∑ p, ∑ q ∈ B, μ p * ν q * K p q * u p) * (z * ∑ p, ∑ q, μ p * ν q * K p q) := by
        ring
    _ = z * ∑ p, ∑ q ∈ B, μ p * ν q * K p q * u p := by rw [hS, mul_one]

/-- **The SIA shift towards a late filter, for a minimum total filter.** A world is a pair
`(p, q)`: `u p` stars reach our stage `k`, and `v q` out of every `D` of them pass the rest of the
filter. The prior makes `p` and `q` independent (weights `μ p`, `ν q`) and is conditioned on the
minimum total filter `u p * v q ≤ t`. Then SIA raises the probability that the future pass
fraction `v q / D` is at most `n / d`, for every `n / d`. The constraint enters through the
prior only: no hypothesis ties `F.reach` at the last stage to `u p * v q`, and the event is
stated in terms of `v`. -/
theorem sum_prior_le_siaProb_minFilter {k : Fin (s + 1)} (hk : F.size k ≠ 0) (u : P → ℕ)
    (v : Q → ℕ) (μ : P → ℝ≥0∞) (ν : Q → ℝ≥0∞) (z : ℝ≥0∞) (t D n d : ℕ)
    (hu : ∀ p q, F.reach (p, q) k = u p)
    (hprior : ∀ p q, F.prior (p, q) = z * (μ p * ν q * if u p * v q ≤ t then 1 else 0))
    (hμ : ∀ p, μ p ≠ ⊤) (hν : ∀ q, ν q ≠ ⊤)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    ∑ w ∈ univ ×ˢ univ.filter (fun q => v q * d ≤ n * D), F.prior w ≤
      F.siaProb k (univ ×ˢ univ.filter fun q => v q * d ≤ n * D) := by
  refine F.sum_prior_le_siaProb_kernel hk u v μ ν _ z _ hu hprior hμ hν
    (fun p q => by split_ifs <;> simp) (fun q hq q' hq' => ?_) (rr2_minFilter u v t) h0
  have h1 : v q * d ≤ n * D := (Finset.mem_filter.1 hq).2
  have h2 : n * D < v q' * d := by simpa using hq'
  exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)

/-- **Without a constraint on the total filter, SIA does not move the future.** If the past and
the future steps are independent a priori, the SIA probability of every event about the future
is its prior probability. -/
theorem siaProb_eq_of_indep {k : Fin (s + 1)} (hk : F.size k ≠ 0) (u : P → ℕ) (μ : P → ℝ≥0∞)
    (ν : Q → ℝ≥0∞) (B : Finset Q) (hu : ∀ p q, F.reach (p, q) k = u p)
    (hprior : ∀ p q, F.prior (p, q) = μ p * ν q)
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0) :
    F.siaProb k (univ ×ˢ B) = ∑ w ∈ univ ×ˢ B, F.prior w := by
  have htop := F.sum_prior_mul_natCast_ne_top fun w => F.reach w k
  have hS : (∑ p, μ p) * ∑ q, ν q = 1 := by
    rw [← F.sum_prior, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [hprior]
  have e1 : ∑ w ∈ univ ×ˢ B, F.prior w = (∑ p, μ p) * ∑ q ∈ B, ν q := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    simp only [hprior]
  have e2 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) = (∑ p, μ p * u p) * ∑ q, ν q := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hprior, hu]; ring
  have e3 : ∑ w ∈ univ ×ˢ B, F.prior w * (F.reach w k : ℝ≥0∞) =
      (∑ p, μ p * u p) * ∑ q ∈ B, ν q := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hprior, hu]; ring
  rw [F.siaProb_eq hk, tiltProb_eq]
  rw [e2] at h0 htop
  rw [e1, e2, e3]
  refine ((ENNReal.eq_div_iff h0 htop).2 ?_).symm
  calc (∑ p, μ p * u p) * (∑ q, ν q) * ((∑ p, μ p) * ∑ q ∈ B, ν q)
      = (∑ p, μ p * u p) * (∑ q ∈ B, ν q) * ((∑ p, μ p) * ∑ q, ν q) := by ring
    _ = (∑ p, μ p * u p) * ∑ q ∈ B, ν q := by rw [hS, mul_one]

/-- **The SSA shift needs no minimum filter.** A world is a pair `(p, q)` of independent past and
future. Suppose the SSA weight is `c p / (a p + b p * f q)`: the reference class has `a p`
members up to our stage and `b p * f q` members after it. Then SSA raises the probability of
every event `B` about the future on which `f` is at most as large as off it. -/
theorem sum_prior_le_ssaProb_indep (R : Finset (Fin (s + 1))) (k : Fin (s + 1))
    (μ : P → ℝ≥0∞) (ν : Q → ℝ≥0∞) (a b c : P → ℝ≥0∞) (f : Q → ℝ≥0∞) (B : Finset Q)
    (hprior : ∀ p q, F.prior (p, q) = μ p * ν q)
    (hw : ∀ p q, F.ssaWeight R k (p, q) = c p / (a p + b p * f q))
    (hB : ∀ q ∈ B, ∀ q' ∉ B, f q ≤ f q')
    (h0 : ∑ w, F.prior w * F.ssaWeight R k w ≠ 0) (htop : ∑ w, F.prior w * F.ssaWeight R k w ≠ ⊤) :
    ∑ w ∈ univ ×ˢ B, F.prior w ≤ F.ssaProb R k (univ ×ˢ B) := by
  rw [F.ssaProb_eq, tiltProb_eq, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  have hS : (∑ p, μ p) * ∑ q, ν q = 1 := by
    rw [← F.sum_prior, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [hprior]
  have e1 : ∑ w ∈ univ ×ˢ B, F.prior w = (∑ p, μ p) * ∑ q ∈ B, ν q := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    simp only [hprior]
  have step : ∀ p, (∑ q ∈ B, ν q) * (∑ q, ν q * (c p / (a p + b p * f q))) ≤
      (∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ∑ q, ν q := fun p =>
    sum_mul_sum_le_of_forall_le ν _ B fun q hq q' hq' =>
      ENNReal.div_le_div_left (add_le_add_right (mul_le_mul_right (hB q hq q' hq') _) _) _
  have e2 : ∑ w, F.prior w * F.ssaWeight R k w =
      ∑ p, μ p * ∑ q, ν q * (c p / (a p + b p * f q)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [hprior, hw, mul_assoc]
  have e3 : ∑ w ∈ univ ×ˢ B, F.prior w * F.ssaWeight R k w =
      ∑ p, μ p * ∑ q ∈ B, ν q * (c p / (a p + b p * f q)) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [hprior, hw, mul_assoc]
  rw [e1, e2, e3]
  have h1 : (∑ q ∈ B, ν q) * ∑ p, μ p * ∑ q, ν q * (c p / (a p + b p * f q)) ≤
      (∑ p, μ p * ∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ∑ q, ν q := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    calc (∑ q ∈ B, ν q) * (μ p * ∑ q, ν q * (c p / (a p + b p * f q)))
        = μ p * ((∑ q ∈ B, ν q) * ∑ q, ν q * (c p / (a p + b p * f q))) := by ring
      _ ≤ μ p * ((∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ∑ q, ν q) :=
          mul_le_mul_right (step p) _
      _ = μ p * (∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ∑ q, ν q := by ring
  calc (∑ p, μ p) * (∑ q ∈ B, ν q) * ∑ p, μ p * ∑ q, ν q * (c p / (a p + b p * f q))
      = (∑ p, μ p) * ((∑ q ∈ B, ν q) * ∑ p, μ p * ∑ q, ν q * (c p / (a p + b p * f q))) :=
        mul_assoc _ _ _
    _ ≤ (∑ p, μ p) * ((∑ p, μ p * ∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ∑ q, ν q) :=
        mul_le_mul_right h1 _
    _ = (∑ p, μ p * ∑ q ∈ B, ν q * (c p / (a p + b p * f q))) * ((∑ p, μ p) * ∑ q, ν q) := by
        ring
    _ = ∑ p, μ p * ∑ q ∈ B, ν q * (c p / (a p + b p * f q)) := by rw [hS, mul_one]

/-- **Every mixture of the address and the census bridge shifts towards a late filter**, for
independent steps and no condition on the total filter: the SIA part does not move the future
(`siaProb_eq_of_indep`) and the SSA part moves it towards smaller future populations
(`sum_prior_le_ssaProb_indep`). The weights `a₀`, `a₁` are those of
`PopulationModel.posterior_mix`, up to the constant factor `size k / (number of candidates)` in
`a₀`. -/
theorem sum_prior_le_mixProb_indep (R : Finset (Fin (s + 1))) {k : Fin (s + 1)}
    (hk : F.size k ≠ 0) (u : P → ℕ) (μ : P → ℝ≥0∞) (ν : Q → ℝ≥0∞) (a b c : P → ℝ≥0∞)
    (f : Q → ℝ≥0∞) (B : Finset Q) (a₀ a₁ : ℝ≥0∞) (hu : ∀ p q, F.reach (p, q) k = u p)
    (hprior : ∀ p q, F.prior (p, q) = μ p * ν q)
    (hw : ∀ p q, F.ssaWeight R k (p, q) = c p / (a p + b p * f q))
    (hB : ∀ q ∈ B, ∀ q' ∉ B, f q ≤ f q')
    (h0 : ∑ w, F.prior w * (F.reach w k : ℝ≥0∞) ≠ 0)
    (h0' : ∑ w, F.prior w * F.ssaWeight R k w ≠ 0) (htop' : ∑ w, F.prior w * F.ssaWeight R k w ≠ ⊤)
    (hmix0 : ∑ w, F.prior w * (a₀ * (F.reach w k : ℝ≥0∞) + a₁ * F.ssaWeight R k w) ≠ 0)
    (hmixtop : ∑ w, F.prior w * (a₀ * (F.reach w k : ℝ≥0∞) + a₁ * F.ssaWeight R k w) ≠ ⊤) :
    ∑ w ∈ univ ×ˢ B, F.prior w ≤
      tiltProb F.prior (fun w => a₀ * (F.reach w k : ℝ≥0∞) + a₁ * F.ssaWeight R k w)
        (univ ×ˢ B) := by
  refine le_tiltProb_add _ hmix0 hmixtop ?_ ?_
  · have h := F.siaProb_eq_of_indep hk u μ ν B hu hprior h0
    rw [F.siaProb_eq hk, tiltProb_eq] at h
    rw [← h, ENNReal.div_mul_cancel h0 (F.sum_prior_mul_natCast_ne_top _)]
  · have h := F.sum_prior_le_ssaProb_indep R k μ ν a b c f B hprior hw hB h0' htop'
    rwa [F.ssaProb_eq, tiltProb_eq, ENNReal.le_div_iff_mul_le (Or.inl h0') (Or.inl htop')] at h

end FilterModel

end Product

/-! ### Grace's three-world example -/

section Examples

/-- The example of Grace's post: three planets, three stages, three equally likely worlds. In the
world `w` the filter lies before stage `w`: all three planets reach the stages below `w`, and one
planet reaches the stages from `w` on. Hand-picked numbers, as in the post. -/
noncomputable def blogModel : FilterModel (Fin 3) 2 where
  prior _ := 3⁻¹
  sum_prior := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  reach w j := if (j : ℕ) < (w : ℕ) then 3 else 1
  size _ := 1

/-- In every world of the example exactly one planet reaches the last stage. -/
theorem blog_fixed (w : Fin 3) : blogModel.reach w (Fin.last 2) = 1 := by
  fin_cases w <;> simp [blogModel, Fin.last]

/-- The SIA posterior of the example for an observer at the middle stage: `1/5`, `1/5`, `3/5`
(the post's "new likelihood ratio: 1 : 1 : 3"). -/
theorem blog_sia (w : Fin 3) :
    blogModel.toPopulation.sia 1 w = (if w = 2 then 3 else 1) / 5 := by
  rw [blogModel.sia_eq (k := 1) one_ne_zero]
  have h : blogModel.prior = fun _ => 3⁻¹ := rfl
  rw [h, tilt_const_left _ (by norm_num) (by norm_num), Fin.sum_univ_three]
  fin_cases w <;> norm_num [blogModel]

/-- In the example, SIA raises the probability that the filter is ahead (at most one third of the
planets at our stage pass) from `1/3` to `3/5`. -/
theorem blog_siaProb_lateFilter :
    blogModel.siaProb 1 (blogModel.lateFilter 1 1 3) = 3 / 5 ∧
      ∑ w ∈ blogModel.lateFilter 1 1 3, blogModel.prior w = 3⁻¹ := by
  have hA : blogModel.lateFilter 1 1 3 = {2} := by
    ext w
    fin_cases w <;> simp [FilterModel.lateFilter, blogModel, Fin.last]
  rw [hA, FilterModel.siaProb, Finset.sum_singleton, Finset.sum_singleton, blog_sia]
  simp [blogModel]

/-- A model with a minimum total filter in which the past and the future steps are dependent: in
the world `false` ten stars reach our stage `0` and one of them passes; in the world `true` two
stars reach our stage and none passes. Hand-picked numbers. -/
noncomputable def counterModel : FilterModel Bool 1 where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  reach w j := bif w then (if j = 0 then 2 else 0) else (if j = 0 then 10 else 1)
  size _ := 1

/-- Both worlds of `counterModel` satisfy the minimum total filter "at most one star passes". -/
theorem counter_minFilter (w : Bool) : counterModel.reach w (Fin.last 1) ≤ 1 := by
  cases w <;> simp [counterModel, Fin.last]

/-- **The SIA shift needs a hypothesis on the prior.** In `counterModel` the future filter is
uncertain and the minimum total filter holds, but SIA lowers the probability of the strong future
filter (pass fraction at most `1/20`) from `1/2` to `1/6`. -/
theorem counter_siaProb_lt :
    counterModel.siaProb 0 (counterModel.lateFilter 0 1 20) = 6⁻¹ ∧
      ∑ w ∈ counterModel.lateFilter 0 1 20, counterModel.prior w = 2⁻¹ := by
  have hA : counterModel.lateFilter 0 1 20 = {true} := by
    ext w
    cases w <;> simp [FilterModel.lateFilter, counterModel, Fin.last]
  have h : counterModel.prior = fun _ => 2⁻¹ := rfl
  rw [hA, FilterModel.siaProb, Finset.sum_singleton, Finset.sum_singleton,
    counterModel.sia_eq (k := 0) one_ne_zero, h,
    tilt_const_left _ (by norm_num) (by norm_num), Fintype.sum_bool]
  refine ⟨?_, rfl⟩
  simp only [counterModel, Bool.cond_true, Bool.cond_false, ↓reduceIte]
  rw [show ((2 : ℕ) : ℝ≥0∞) + ((10 : ℕ) : ℝ≥0∞) = 2 * 6 by norm_num, Nat.cast_ofNat,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by norm_num) (by norm_num), mul_comm 2⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- The score of the two-by-two example: `1` or `2`. -/
def pairScore (b : Bool) : ℕ := bif b then 2 else 1

/-- A two-by-two instance of independent steps with a minimum total filter. A world is a pair
`(p, q)`; `pairScore p` stars reach our stage `0` and `pairScore p * pairScore q` units pass the
filter; the prior is uniform on the three worlds with `pairScore p * pairScore q ≤ 2`.
Hand-picked numbers. -/
noncomputable def pairModel : FilterModel (Bool × Bool) 1 where
  prior w := 3⁻¹ * (if pairScore w.1 * pairScore w.2 ≤ 2 then 1 else 0)
  sum_prior := by
    rw [← Finset.mul_sum]
    have : ∑ w : Bool × Bool,
        (if pairScore w.1 * pairScore w.2 ≤ 2 then (1 : ℝ≥0∞) else 0) = 3 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, pairScore, Bool.cond_true, Bool.cond_false]
      norm_num
    rw [this]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  reach w j := if j = 0 then pairScore w.1 else pairScore w.1 * pairScore w.2
  size _ := 1

/-- `pairModel` satisfies the hypotheses of `sum_prior_le_siaProb_minFilter`, which therefore
applies to it: SIA raises the probability that the future score is `1`. -/
theorem pairModel_shift :
    ∑ w ∈ univ ×ˢ univ.filter (fun q => pairScore q * 1 ≤ 1 * 1), pairModel.prior w ≤
      pairModel.siaProb 0 (univ ×ˢ univ.filter fun q => pairScore q * 1 ≤ 1 * 1) := by
  refine pairModel.sum_prior_le_siaProb_minFilter (k := 0) one_ne_zero pairScore pairScore
    (fun _ => 1) (fun _ => 1) 3⁻¹ 2 1 1 1 (fun p q => by simp [pairModel])
    (fun p q => by simp [pairModel]) (by simp) (by simp) fun h => ?_
  have := Finset.sum_eq_zero_iff.1 h (false, false) (mem_univ _)
  simp [pairModel, pairScore] at this

/-- A two-by-two instance of independent steps with *no* condition on the total filter: the
prior is uniform on the four worlds `(p, q)`; `pairScore p` stars reach our stage `0` and
`pairScore p * pairScore q` units reach the later stage. Hand-picked numbers. -/
noncomputable def indepModel : FilterModel (Bool × Bool) 1 where
  prior _ := 4⁻¹
  sum_prior := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  reach w j := if j = 0 then pairScore w.1 else pairScore w.1 * pairScore w.2
  size _ := 1

theorem indepModel_ssaWeight (p q : Bool) :
    indepModel.ssaWeight univ 0 (p, q) =
      (pairScore p : ℝ≥0∞) /
        ((pairScore p : ℝ≥0∞) + (pairScore p : ℝ≥0∞) * (pairScore q : ℝ≥0∞)) := by
  simp [FilterModel.ssaWeight, indepModel, Fin.sum_univ_two]

/-- `indepModel` satisfies the hypotheses of `sum_prior_le_ssaProb_indep` with the reference
class of both stages, which therefore applies to it: SSA raises the probability that the future
score is `1`. (Added by the end audit as the non-vacuity instance.) -/
theorem indepModel_ssa_shift :
    ∑ w ∈ univ ×ˢ ({false} : Finset Bool), indepModel.prior w ≤
      indepModel.ssaProb univ 0 (univ ×ˢ ({false} : Finset Bool)) := by
  have hw1 : ∀ w, indepModel.ssaWeight univ 0 w ≤ 1 := by
    rintro ⟨p, q⟩
    rw [indepModel_ssaWeight]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  refine indepModel.sum_prior_le_ssaProb_indep univ 0 (fun _ => 2⁻¹) (fun _ => 2⁻¹)
    (fun p => (pairScore p : ℝ≥0∞)) (fun p => (pairScore p : ℝ≥0∞))
    (fun p => (pairScore p : ℝ≥0∞)) (fun q => (pairScore q : ℝ≥0∞)) {false} (fun p q => ?_)
    indepModel_ssaWeight (fun q hq q' hq' => ?_) (fun h => ?_) ?_
  · change (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
  · have hq0 : q = false := by simpa using hq
    have hq1 : q' = true := by simpa using hq'
    subst hq0 hq1; simp [pairScore]
  · have := Finset.sum_eq_zero_iff.1 h (false, false) (mem_univ _)
    rw [indepModel_ssaWeight] at this
    simp [indepModel, pairScore] at this
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← indepModel.sum_prior]
    exact Finset.sum_le_sum fun w _ => (mul_le_mul_right (hw1 w) _).trans (mul_one _).le

end Examples

end SOA.Stream
