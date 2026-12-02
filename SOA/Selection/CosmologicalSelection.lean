import SOA.Papers.Olum.Population
import SOA.Papers.Mariven.MultiplicityPumping

set_option autoImplicit false

/-!
# Cosmological natural selection without a meta-clock

Smolin's cosmological natural selection (CNS): every black hole bounces into a new universe whose
parameters are a small random mutation of its parent's; so universes form a branching process,
and "after many steps the ensemble converges to one in which almost every member is near a local
extrema of `f(p)`", the expected number of black holes (Smolin 2006, §2). There is no global
time: the ensemble is organised by **generation** (the number of bounces since a root), which is
what the dynamics below iterate.

The model. Finitely many universe types `T` (parameter values). A type-`s` universe has on
average `N s` black holes (its *reproductive number*, Smolin's fitness `f`), and each child has
type `t` with probability `Q s t` (the mutation kernel). The expected number of universes of each
type in generation `n` is `gen N Q m₀ n`, with `gen (n+1) t = ∑ s, gen n s * N s * Q s t`.

Throughout, "the law of the type of a random universe of generation `n`" means the normalised
mean vector `gen n / ∑ gen n` (`law`): a ratio of expectations, not the expected proportion of
the random branching process. The two agree asymptotically on survival by Kesten–Stigum, which
is not proved here. Sampling *within a generation* is itself a choice of measure on Smolin's
ensemble, which has no global time.

## Main results

The type laws.
* `gen_succ_eq_mutate_tilt`: **one generation = size-bias by `N`, then mutate.** The law of the
  type of a random universe of generation `n + 1` is `mutate Q (tilt (law n) N)`; the factor
  `tilt (law n) N` is the law of the type of its *parent*.
* `tilt_eq_self_iff`: a law equals its own size-biased law by `N` iff `N` is constant on its
  support. So a stationary law of the process is **not** in general the size-biased law by the
  reproductive number; it is the *mutation image* of it (`stationary_iff`), and only the parent
  law is size-biased.
* `gen_add_eq_sum_desc`, `ancestorLaw`: the law of the type of the generation-`n` ancestor of a
  random generation-`(n+k)` universe is `tilt (law n) (desc k)`, size-biased by the expected
  number `desc k s` of `k`-th generation descendants (Georgii–Baake's ancestral distribution is
  the `k → ∞` limit, `πᵢ hᵢ`; that limit is proved in `SOA.Selection.CosmologicalSelectionLimit`,
  `tendsto_ancestorLawR`).
* `gen_noMutation`, `tilt_le_of_not_top`, `tendsto_tilt_of_lt`: **without mutation** the
  generation-`n` law is `tilt m₀ (N^n)`, exactly; the mass off the set `Top` of types of maximal
  fitness (in the support of `m₀`) decays like `(N t / N*)^n`, so the law concentrates on the
  global maxima of `N`.

The observer's universe.
* `observerModel`, `sia_observerModel`, `ssa_observerModel`: in generation `n`, with `o t`
  observers in a type-`t` universe, the **address bridge (SIA)** puts the observer in a type-`t`
  universe with probability `∝ law n t * o t`, and the **census bridge** (one class of
  observers, all of whom share my evidence) with probability `∝ law n t * [o t ≠ 0]`: the law
  conditioned on observers existing. These are the bridge posteriors of
  `SOA.Papers.Olum.Population` (`PopulationModel.posterior_address`, `posterior_census`), which
  are size-biased laws (`sia_observerModel_eq_sizeBiased`, via
  `SOA.Stream.Experiment.tilt_eq_sizeBiased`). Without mutation both are
  `tilt m₀ (N^n * w)`, `w = o` or `w = [o ≠ 0]` (`sia_observerModel_noMutation`,
  `ssa_observerModel_noMutation`).

Pumping.
* `tendsto_tiltProb_observers_zero`: **pumping without a gate.** Without mutation, if a type
  without observers is strictly fitter than every type with observers, then the probability that
  a random universe of generation `n` has observers tends to `0`. Smolin's "randomly chosen member
  of the ensemble" is then an observer-free spammer (Vilenkin's de Sitter universe nucleating
  black holes).
* `spammerParent_share_ge`, `eventually_spammerParent_share_ge`: **observer weighting does not
  undo pumping once spammers mutate into observer-bearing types.** Let one spammer type `s₀`
  (no observers) reproduce itself at rate `λ = N s₀ * Q s₀ s₀`, larger than the fitness `N*` of
  every observer-bearing type, and produce observer-bearing children with probability `q > 0`.
  Then, for every `ε > 0`, eventually at least a fraction `1 - N*/λ - ε` of all observer-bearing
  universes are children of a spammer: their type was drawn from the spammer's mutation kernel,
  not selected by the fitness of observer-bearing types (the model has no parameter metric, so
  "near a maximum" is not expressed). The census bridge conditions on observers existing, which
  is exactly the population this share is taken over. The address bridge weights each universe
  by its observer count `o t`, which can move the share: by at most the factor
  `min o / max o` over observer-bearing types (not formalised), and arbitrarily if the
  spammer's children land on types with few observers and the rest on types with many.
* `gate_spammerParent_zero`, `gated_pumpHyp`, `gated_spammerParent_share_ge`: **the gate that is needed.** A
  filter `G` on which progeny count as universes (the gated process `genR` with kernel
  `Q s t * [t ∈ G]`): if `s₀ ∉ G`, no observer-bearing universe has a spammer parent after
  generation `0`; if `s₀ ∈ G` and `G` admits some observer-bearing child of the spammer
  (`∑_{t ∈ Obs ∩ G} Q s₀ t > 0`), the bound above holds for the gated process with the same `λ`.
  A filter applied only when weighting observers (address, census) is not such a gate.

## Fidelity

* **Source claims.** Smolin (2006, §2): "Black hole singularities bounce and evolve to initial
  states of expanding universes. Hence there is a fitness function `f` on `P` where `f(p)` is
  equal to the average number of black holes produced by a universe … At each such creation event
  there is a small change in `x` … Under very mild assumptions for the fitness function one can
  show that after many steps the ensemble converges to one in which almost every member is near
  a local extrema of `f(p)`. Hence the theory predicts that a randomly chosen member of the
  ensemble will have the following property … M: Almost every small change in `p` … leads to a
  decrease in `f(p)`." Smolin (1992, abstract): "If our Universe is a typical member of the
  ensemble that results from many generations of such reproducing universes then it follows that
  the parameters of our present Universe are near a local maximum of the number of black holes
  produced per universe." Vilenkin (2006): "The rate of black hole formation can be increased by
  increasing the value of the cosmological constant"; the nucleated black holes in de Sitter
  space "dominate over any black holes that have been or will be produced by stellar collapse".
* **Proved.** The exact type laws of the mean process (all statements are about expected
  numbers, the first-moment matrix `N s * Q s t`); concentration on global maxima without
  mutation; the observer laws; the two pumping theorems and the gate.
* **Not proved here.** The small-mutation limit and the convergence of the type law to the
  Perron–Frobenius left eigenvector of `N s * Q s t` are proved in
  `SOA.Selection.CosmologicalSelectionLimit` (with Perron–Frobenius in
  `SOA.LinearAlgebra.PerronFrobenius`); there, as the mutation probability vanishes, the limit
  law concentrates on the *global* maxima of `N`, and non-global local maxima carry vanishing
  mass (transients, Smolin's small-step mutation and finite populations are outside that
  result). The stochastic Kesten–Stigum theorem (almost-sure convergence of the random
  proportions to the left eigenvector) is proved in `SOA.Selection.GaltonWatson`. Smolin's
  "very mild assumptions" are not specified in the sources read.
* **The brief's expectation corrected.** "The stationary distribution is the size-biased law by
  reproductive number" is false as stated (`tilt_eq_self_iff`): what is size-biased by `N` is the
  law of the *parent* of a random universe (`gen_succ_eq_mutate_tilt`, `stationary_iff`); deep
  ancestors are size-biased by the long-run descendant numbers (`ancestorLaw`).
* **Assumed.** Finitely many types; deterministic expected counts; one spammer type in the
  mutation theorem (a class of spammers that all self-reproduce at rate at least `λ` reduces to
  the single-spammer setting under state-space lumping; full multitype stationary equilibria and
  stochastic branching dynamics are developed in `SOA.Selection.CosmologicalSelectionLimit` and
  `SOA.Selection.GaltonWatson`).
* **Negative tests.** `tilt_eq_self_iff` (the size-bias fixed-point claim fails whenever `N`
  varies on the support); `gate_spammerParent_zero` vs `gated_spammerParent_share_ge` (a gate
  that admits the spammer does nothing).
* **Non-vacuity.** `Example.pumping`: a two-type ensemble (structured type with `N = 2`, `o = 1`;
  spammer with `N = 3`, `o = 0`) satisfying the hypotheses of
  `tendsto_tiltProb_observers_zero`; `Example.spammer_hyp` instantiates the hypotheses of
  `spammerParent_share_ge` (spammer `N = 10`, `Q s₀ s₀ = 9/10`, `q = 1/10`; structured `N = 2`).

## References

* L. Smolin, *Did the universe evolve?*, Classical and Quantum Gravity 9 (1992) 173–191,
  doi:10.1088/0264-9381/9/1/016. Read: abstract, §1 and the closing section.
* L. Smolin, *Scientific alternatives to the anthropic principle*, arXiv:hep-th/0407213 (2004).
  Read: the CNS sections.
* L. Smolin, *The status of cosmological natural selection*, arXiv:hep-th/0612185 (2006). Read:
  §§2–4.
* A. Vilenkin, *On cosmic natural selection*, arXiv:hep-th/0610051 (2006). Read in full.
* H.-O. Georgii, E. Baake, *Supercritical multitype branching processes: the ancestral types of
  typical individuals*, Advances in Applied Probability 35 (2003) 1090–1110,
  arXiv:math/0302049. Read: §§1–3.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace SOA.Selection

open SOA.Stream

variable {T : Type*} [Fintype T]

/-! ### The mean process -/

/-- Expected numbers of universes of each type, generation by generation: a type-`s` universe has
`N s` children on average, each of type `t` with probability `Q s t`. -/
noncomputable def gen (N : T → ℝ≥0∞) (Q : T → T → ℝ≥0∞) (m₀ : T → ℝ≥0∞) : ℕ → T → ℝ≥0∞
  | 0 => m₀
  | n + 1 => fun t => ∑ s, gen N Q m₀ n s * N s * Q s t

/-- Mutating a law with the kernel `Q`. -/
noncomputable def mutate (Q : T → T → ℝ≥0∞) (p : T → ℝ≥0∞) (t : T) : ℝ≥0∞ := ∑ s, p s * Q s t

/-- The law of the type of a random universe of a population with expected counts `m`. -/
noncomputable def law (m : T → ℝ≥0∞) : T → ℝ≥0∞ := tilt m fun _ => 1

theorem law_eq (m : T → ℝ≥0∞) (t : T) : law m t = m t / ∑ s, m s := by
  simp [law, tilt]

variable {N : T → ℝ≥0∞} {Q : T → T → ℝ≥0∞} {m₀ : T → ℝ≥0∞}

/-- **One generation is size-biasing by the reproductive number, then mutation.** The law of the
type of a random generation-`(n+1)` universe is `mutate Q (tilt (gen n) N)`, provided `Q` is a
stochastic kernel (with the conventions of `ℝ≥0∞` division when the population is `0` or
`⊤`). The law `tilt (gen n) N` is
the law of the type of the parent of a random generation-`(n+1)` universe. -/
theorem gen_succ_eq_mutate_tilt (hQ : ∀ s, ∑ t, Q s t = 1) (n : ℕ) :
    law (gen N Q m₀ (n + 1)) = mutate Q (tilt (gen N Q m₀ n) N) := by
  funext t
  have hsum : ∑ t, gen N Q m₀ (n + 1) t = ∑ s, gen N Q m₀ n s * N s := by
    simp only [gen]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, hQ s, mul_one]
  rw [law_eq, hsum]
  simp only [mutate, tilt, gen, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  ring

/-- **A law is its own size-biased law iff the size is constant on its support.** -/
theorem tilt_eq_self_iff {p g : T → ℝ≥0∞} (hp : ∑ s, p s = 1) (h0 : ∑ s, p s * g s ≠ 0)
    (htop : ∑ s, p s * g s ≠ ⊤) :
    tilt p g = p ↔ ∀ s, p s ≠ 0 → g s = ∑ s', p s' * g s' := by
  constructor
  · intro h s hs
    have := congrFun h s
    rw [tilt, eq_comm, ENNReal.eq_div_iff h0 htop] at this
    have hpt : p s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hp ▸ single_le_sum (fun _ _ => zero_le) (mem_univ s))
    rw [mul_comm (∑ s', p s' * g s')] at this
    exact ((ENNReal.mul_right_inj hs hpt).1 this).symm
  · intro h
    funext s
    by_cases hs : p s = 0
    · simp [tilt, hs]
    · rw [tilt, h s hs, ENNReal.mul_div_cancel_right h0 htop]

/-- **Stationarity.** A law `π` reproduces itself up to the growth factor `ρ` (`π A = ρ π` for the
mean matrix `A s t = N s * Q s t`) iff `π` is the mutation image of its own size-biased law by `N`
(and then `ρ = ∑ π s * N s`). -/
theorem stationary_iff (hQ : ∀ s, ∑ t, Q s t = 1) {π : T → ℝ≥0∞} (hπ : ∑ s, π s = 1)
    (h0 : ∑ s, π s * N s ≠ 0) (htop : ∑ s, π s * N s ≠ ⊤) :
    (∃ ρ : ℝ≥0∞, ∀ t, ∑ s, π s * N s * Q s t = ρ * π t) ↔ mutate Q (tilt π N) = π := by
  have hm : ∀ t, mutate Q (tilt π N) t = (∑ s, π s * N s * Q s t) / ∑ s, π s * N s := by
    intro t
    simp only [mutate, tilt, div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun s _ => ?_
    ring
  constructor
  · rintro ⟨ρ, hρ⟩
    have hρ' : ρ = ∑ s, π s * N s := by
      have := congrArg (fun f : T → ℝ≥0∞ => ∑ t, f t) (funext hρ)
      rw [Finset.sum_comm] at this
      simp only [← Finset.mul_sum, hQ, mul_one] at this
      rw [this, hπ, mul_one]
    funext t
    rw [hm, hρ t, hρ', mul_comm, ENNReal.mul_div_cancel_right h0 htop]
  · intro h
    refine ⟨∑ s, π s * N s, fun t => ?_⟩
    have := hm t
    rw [congrFun h t, ENNReal.eq_div_iff h0 htop] at this
    rw [← this, mul_comm]

/-! ### Ancestors -/

/-- The expected number of `k`-th generation descendants of a type-`s` universe. -/
noncomputable def desc (N : T → ℝ≥0∞) (Q : T → T → ℝ≥0∞) : ℕ → T → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun s => N s * ∑ t, Q s t * desc N Q k t

/-- **Counting descendants**: the expected size of generation `n + k` is the sum over the
types of generation `n` of their expected numbers of `k`-th generation descendants. -/
theorem gen_add_eq_sum_desc (n k : ℕ) :
    ∑ t, gen N Q m₀ (n + k) t = ∑ s, gen N Q m₀ n s * desc N Q k s := by
  induction k generalizing n with
  | zero => simp [desc]
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih (n + 1)]
    simp only [gen, desc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    ring

/-- The law of the type of the generation-`n` ancestor of a random generation-`(n+k)` universe:
each type-`s` universe of generation `n` stands behind `desc k s` of them on average. -/
noncomputable def ancestorLaw (N : T → ℝ≥0∞) (Q : T → T → ℝ≥0∞) (m₀ : T → ℝ≥0∞) (n k : ℕ) :
    T → ℝ≥0∞ :=
  fun s => gen N Q m₀ n s * desc N Q k s / ∑ t, gen N Q m₀ (n + k) t

/-- **The ancestor law is the size-biased law by the descendant numbers.** -/
theorem ancestorLaw_eq_tilt (n k : ℕ) :
    ancestorLaw N Q m₀ n k = tilt (gen N Q m₀ n) (desc N Q k) := by
  funext s
  rw [ancestorLaw, tilt, gen_add_eq_sum_desc]

/-! ### No mutation: concentration on the fittest types -/

/-- Without mutation (`Q = id`), generation `n` is the initial population times `N^n`. -/
theorem gen_noMutation [DecidableEq T] (n : ℕ) :
    gen N (fun s t => if s = t then 1 else 0) m₀ n = fun t => m₀ t * N t ^ n := by
  induction n with
  | zero => funext t; simp [gen]
  | succ n ih =>
    funext t
    simp only [gen, ih, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring

/-- Without mutation the law of generation `n` is the initial population size-biased by
`N^n`. -/
theorem law_gen_noMutation [DecidableEq T] (n : ℕ) :
    law (gen N (fun s t => if s = t then 1 else 0) m₀ n) = tilt m₀ fun t => N t ^ n := by
  rw [gen_noMutation]
  funext t
  simp [law, tilt]

/-- The set of types of maximal fitness `Nmax` among those present. -/
noncomputable def top (m₀ : T → ℝ≥0∞) (N : T → ℝ≥0∞) (Nmax : ℝ≥0∞) : Finset T :=
  {t | m₀ t ≠ 0 ∧ N t = Nmax}

/-- **The mass off the fittest types decays geometrically.** Under `tilt m₀ (N^n)` the
probability of any type `t` is at most `m₀ t / m₀(top) * (N t / Nmax)^n`, where `top` is the set
of present types of fitness exactly `Nmax`. No bound `N ≤ Nmax` is needed; the estimate is useful
for `N t < Nmax`, and says the law concentrates on the global maxima when `Nmax = max N`. -/
theorem tilt_le_of_not_top {Nmax : ℝ≥0∞} (hN0 : Nmax ≠ 0) (hNt : Nmax ≠ ⊤)
    (htop0 : ∑ s ∈ top m₀ N Nmax, m₀ s ≠ 0) (n : ℕ) (t : T) :
    tilt m₀ (fun t => N t ^ n) t ≤
      m₀ t / (∑ s ∈ top m₀ N Nmax, m₀ s) * (N t / Nmax) ^ n := by
  have hZ : (∑ s ∈ top m₀ N Nmax, m₀ s) * Nmax ^ n ≤ ∑ s, m₀ s * N s ^ n := by
    rw [Finset.sum_mul]
    refine (sum_le_sum fun s hs => ?_).trans (sum_le_sum_of_subset (subset_univ _))
    have := (Finset.mem_filter.1 hs).2.2
    rw [this]
  have hpow0 : Nmax ^ n ≠ 0 := pow_ne_zero _ hN0
  have hpowt : Nmax ^ n ≠ ⊤ := ENNReal.pow_ne_top hNt
  calc tilt m₀ (fun t => N t ^ n) t = m₀ t * N t ^ n / ∑ s, m₀ s * N s ^ n := rfl
    _ ≤ m₀ t * N t ^ n / ((∑ s ∈ top m₀ N Nmax, m₀ s) * Nmax ^ n) :=
        ENNReal.div_le_div_left hZ _
    _ = m₀ t / (∑ s ∈ top m₀ N Nmax, m₀ s) * (N t / Nmax) ^ n := by
        rw [div_eq_mul_inv (N t), mul_pow, ENNReal.inv_pow.symm, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl htop0) (Or.inr hpow0)]
        ring

/-- **Concentration on the global maxima of fitness.** Without mutation, if some present type
has fitness `Nmax < ⊤`, then the law of generation `n` puts mass tending to `0` on every type of
smaller fitness (with `Nmax = max N`, on every type off the global maxima). -/
theorem tendsto_tilt_of_lt {Nmax : ℝ≥0∞} (hN0 : Nmax ≠ 0) (hNt : Nmax ≠ ⊤)
    (htop0 : ∑ s ∈ top m₀ N Nmax, m₀ s ≠ 0) {t : T} (hm : m₀ t ≠ ⊤) (ht : N t < Nmax) :
    Tendsto (fun n => tilt m₀ (fun t => N t ^ n) t) atTop (𝓝 0) := by
  have hr : N t / Nmax < 1 := (ENNReal.div_lt_iff (Or.inl hN0) (Or.inl hNt)).2 (by simpa using ht)
  have hc : m₀ t / (∑ s ∈ top m₀ N Nmax, m₀ s) ≠ ⊤ := ENNReal.div_ne_top hm htop0
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    (Or.inr hc)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun n => tilt_le_of_not_top hN0 hNt htop0 n t)

/-! ### The observer's universe: address and census -/

/-- The population model of generation `n`: the prior is the law of the type of a random
universe, and a type-`t` universe holds `o t` observers, all of one class (they share the
observer's evidence). -/
noncomputable def observerModel (p : T → ℝ≥0∞) (hp : ∑ t, p t = 1) (o : T → ℕ) :
    PopulationModel T Unit where
  prior := p
  sum_prior := hp
  pop t _ := o t

/-- **The address bridge (SIA) weights the universe by its number of observers.** -/
theorem sia_observerModel (p : T → ℝ≥0∞) (hp : ∑ t, p t = 1) (o : T → ℕ) :
    (observerModel p hp o).sia () = tilt p fun t => (o t : ℝ≥0∞) := rfl

/-- **The census bridge conditions on observers existing.** -/
theorem ssa_observerModel (p : T → ℝ≥0∞) (hp : ∑ t, p t = 1) (o : T → ℕ) :
    (observerModel p hp o).ssa {()} () = tilt p fun t => if o t = 0 then 0 else 1 := by
  simp only [PopulationModel.ssa, observerModel, PopulationModel.total, sum_singleton]
  congr 1
  funext t
  by_cases h : o t = 0
  · simp [h]
  · simp [h, ENNReal.div_self (by exact_mod_cast h) (ENNReal.natCast_ne_top _)]

/-- The address-bridge law of the observer's universe is the size-biased law of the universe
prior by the number of observers (`SOA.Stream.sizeBiased`). -/
theorem sia_observerModel_eq_sizeBiased [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : T → ℝ≥0∞) (hp : ∑ t, p t = 1) (o : T → ℕ) (t : T) :
    (observerModel p hp o).sia () t =
      sizeBiased ((observerModel p hp o).toExperiment {()}).priorMeasure
        (fun t => (o t : ℝ≥0)) {t} := by
  rw [← Experiment.tilt_eq_sizeBiased, sia_observerModel]
  simp only [ENNReal.coe_natCast]
  rfl

/-- **Without mutation, the observer's universe is size-biased by `N^n * o`** (address bridge).
-/
theorem sia_observerModel_noMutation [DecidableEq T] (hm : ∀ t, m₀ t ≠ ⊤) (hN : ∀ t, N t ≠ ⊤)
    (n : ℕ) (h0 : ∑ t, m₀ t * N t ^ n ≠ 0) (o : T → ℕ) (hp) :
    (observerModel (law (gen N (fun s t => if s = t then 1 else 0) m₀ n)) hp o).sia () =
      tilt m₀ fun t => N t ^ n * o t := by
  rw [sia_observerModel, law_gen_noMutation, tilt_tilt _ _ _ h0]
  exact ENNReal.sum_ne_top.2 fun t _ => ENNReal.mul_ne_top (hm t) (ENNReal.pow_ne_top (hN t))

/-- **Without mutation, the census bridge is size-biased by `N^n * [o ≠ 0]`.** -/
theorem ssa_observerModel_noMutation [DecidableEq T] (hm : ∀ t, m₀ t ≠ ⊤) (hN : ∀ t, N t ≠ ⊤)
    (n : ℕ) (h0 : ∑ t, m₀ t * N t ^ n ≠ 0) (o : T → ℕ) (hp) :
    (observerModel (law (gen N (fun s t => if s = t then 1 else 0) m₀ n)) hp o).ssa {()} () =
      tilt m₀ fun t => N t ^ n * (if o t = 0 then 0 else 1) := by
  rw [ssa_observerModel, law_gen_noMutation, tilt_tilt _ _ _ h0]
  exact ENNReal.sum_ne_top.2 fun t _ => ENNReal.mul_ne_top (hm t) (ENNReal.pow_ne_top (hN t))

/-! ### Pumping without mutation -/

/-- **Pumping.** Without mutation: if an observer-free type `s₀` present at the start is strictly
fitter than every type with observers, the probability that a random universe of generation `n`
has observers tends to `0`. -/
theorem tendsto_tiltProb_observers_zero (o : T → ℕ) {s₀ : T} (hs₀ : m₀ s₀ ≠ 0)
    (hm : ∀ t, m₀ t ≠ ⊤) (hN0 : N s₀ ≠ 0) (hNt : N s₀ ≠ ⊤)
    (hlt : ∀ t, o t ≠ 0 → N t < N s₀) :
    Tendsto (fun n => tiltProb m₀ (fun t => N t ^ n) {t | o t ≠ 0}) atTop (𝓝 0) := by
  have htop0 : ∑ s ∈ top m₀ N (N s₀), m₀ s ≠ 0 := by
    intro h
    have := (Finset.sum_eq_zero_iff.1 h) s₀ (Finset.mem_filter.2 ⟨mem_univ _, hs₀, rfl⟩)
    exact hs₀ this
  have : Tendsto (fun n => ∑ t ∈ ({t | o t ≠ 0} : Finset T), tilt m₀ (fun t => N t ^ n) t)
      atTop (𝓝 (∑ t ∈ ({t | o t ≠ 0} : Finset T), (0 : ℝ≥0∞))) :=
    tendsto_finsetSum _ fun t ht =>
      tendsto_tilt_of_lt hN0 hNt htop0 (hm t) (hlt t (Finset.mem_filter.1 ht).2)
  simpa [tiltProb] using this

/-! ### Pumping with mutation, in real numbers -/

section Mutation

variable {N : T → ℝ} {Q : T → T → ℝ} {m₀ : T → ℝ}

/-- The mean process with real weights (and a possibly substochastic kernel, for gated
processes). -/
def genR (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) : ℕ → T → ℝ
  | 0 => m₀
  | n + 1 => fun t => ∑ s, genR N Q m₀ n s * N s * Q s t

variable [DecidableEq T]

/-- The expected number of observer-bearing universes of generation `n + 1` whose parent is the
spammer `s₀`. -/
def spammerParent (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (s₀ : T) (Obs : Finset T) (n : ℕ) :
    ℝ :=
  genR N Q m₀ n s₀ * N s₀ * ∑ t ∈ Obs, Q s₀ t

/-- The expected number of observer-bearing universes of generation `n`. -/
def obsCount (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (Obs : Finset T) (n : ℕ) : ℝ :=
  ∑ t ∈ Obs, genR N Q m₀ n t

/-- Hypotheses of the pumping theorem: nonnegative data, a substochastic kernel, every type is
the spammer `s₀` or observer-bearing (`Obs`), the observer-bearing types have fitness at most
`Nstar`, and the spammer reproduces itself at rate `λ = N s₀ * Q s₀ s₀ > Nstar`. -/
structure PumpHyp (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (s₀ : T) (Obs : Finset T)
    (Nstar : ℝ) : Prop where
  N_nonneg : ∀ s, 0 ≤ N s
  Q_nonneg : ∀ s t, 0 ≤ Q s t
  Q_sum : ∀ s, ∑ t, Q s t ≤ 1
  m₀_nonneg : ∀ s, 0 ≤ m₀ s
  m₀_pos : 0 < m₀ s₀
  s₀_not_mem : s₀ ∉ Obs
  univ_eq : (univ : Finset T) = insert s₀ Obs
  N_le : ∀ t ∈ Obs, N t ≤ Nstar
  Nstar_nonneg : 0 ≤ Nstar
  rate : Nstar < N s₀ * Q s₀ s₀

namespace PumpHyp

variable {s₀ : T} {Obs : Finset T} {Nstar : ℝ} (H : PumpHyp N Q m₀ s₀ Obs Nstar)
include H

theorem genR_nonneg (n : ℕ) (t : T) : 0 ≤ genR N Q m₀ n t := by
  induction n generalizing t with
  | zero => exact H.m₀_nonneg t
  | succ n ih =>
    exact sum_nonneg fun s _ => mul_nonneg (mul_nonneg (ih s) (H.N_nonneg s)) (H.Q_nonneg s t)

theorem lam_pos : 0 < N s₀ * Q s₀ s₀ := H.Nstar_nonneg.trans_lt H.rate

/-- The spammer population grows at least like `λ^n`. -/
theorem spammer_ge (n : ℕ) : m₀ s₀ * (N s₀ * Q s₀ s₀) ^ n ≤ genR N Q m₀ n s₀ := by
  induction n with
  | zero => simp [genR]
  | succ n ih =>
    change _ ≤ ∑ s, genR N Q m₀ n s * N s * Q s s₀
    have h1 : genR N Q m₀ n s₀ * N s₀ * Q s₀ s₀ ≤ ∑ s, genR N Q m₀ n s * N s * Q s s₀ :=
      single_le_sum (f := fun s => genR N Q m₀ n s * N s * Q s s₀)
        (fun s _ => mul_nonneg (mul_nonneg (H.genR_nonneg n s) (H.N_nonneg s)) (H.Q_nonneg s s₀))
        (mem_univ s₀)
    have h2 : m₀ s₀ * (N s₀ * Q s₀ s₀) ^ n * (N s₀ * Q s₀ s₀) ≤
        genR N Q m₀ n s₀ * (N s₀ * Q s₀ s₀) :=
      mul_le_mul_of_nonneg_right ih H.lam_pos.le
    calc m₀ s₀ * (N s₀ * Q s₀ s₀) ^ (n + 1) = m₀ s₀ * (N s₀ * Q s₀ s₀) ^ n * (N s₀ * Q s₀ s₀) := by
          ring
      _ ≤ genR N Q m₀ n s₀ * (N s₀ * Q s₀ s₀) := h2
      _ = genR N Q m₀ n s₀ * N s₀ * Q s₀ s₀ := by ring
      _ ≤ _ := h1

theorem spammer_pos (n : ℕ) : 0 < genR N Q m₀ n s₀ :=
  (mul_pos H.m₀_pos (pow_pos H.lam_pos n)).trans_le (H.spammer_ge n)

/-- The spammer population grows by a factor at least `λ` per generation. -/
theorem spammer_succ (n : ℕ) :
    genR N Q m₀ n s₀ * (N s₀ * Q s₀ s₀) ≤ genR N Q m₀ (n + 1) s₀ := by
  change _ ≤ ∑ s, genR N Q m₀ n s * N s * Q s s₀
  calc genR N Q m₀ n s₀ * (N s₀ * Q s₀ s₀) = genR N Q m₀ n s₀ * N s₀ * Q s₀ s₀ := by ring
    _ ≤ _ := single_le_sum (f := fun s => genR N Q m₀ n s * N s * Q s s₀)
        (fun s _ => mul_nonneg (mul_nonneg (H.genR_nonneg n s) (H.N_nonneg s)) (H.Q_nonneg s s₀))
        (mem_univ s₀)

/-- The observer-bearing population of the next generation: children of the spammer plus
children of observer-bearing universes, the latter at most `Nstar` per parent. -/
theorem obsCount_succ_le (n : ℕ) :
    obsCount N Q m₀ Obs (n + 1) ≤ spammerParent N Q m₀ s₀ Obs n + Nstar * obsCount N Q m₀ Obs n := by
  have e : obsCount N Q m₀ Obs (n + 1) =
      spammerParent N Q m₀ s₀ Obs n + ∑ s ∈ Obs, genR N Q m₀ n s * N s * ∑ t ∈ Obs, Q s t := by
    simp only [obsCount, spammerParent, genR]
    rw [Finset.sum_comm, H.univ_eq, sum_insert H.s₀_not_mem]
    simp only [Finset.mul_sum]
  rw [e, obsCount, Finset.mul_sum]
  refine add_le_add_right (sum_le_sum fun s hs => ?_) _
  have hq : ∑ t ∈ Obs, Q s t ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => H.Q_nonneg s t).trans (H.Q_sum s)
  have hg := H.genR_nonneg n s
  calc genR N Q m₀ n s * N s * ∑ t ∈ Obs, Q s t ≤ genR N Q m₀ n s * N s * 1 :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg hg (H.N_nonneg s))
    _ ≤ Nstar * genR N Q m₀ n s := by
        rw [mul_one, mul_comm Nstar]
        exact mul_le_mul_of_nonneg_left (H.N_le s hs) hg

/-- **The ratio of observer-bearing universes to spammers stays bounded**: with
`ρ = Nstar / λ < 1` and `c = N s₀ * q / λ`, `y_n / x_n ≤ ρ^n y_0 / x_0 + c / (1 - ρ)`. -/
theorem ratio_le (n : ℕ) :
    obsCount N Q m₀ Obs n / genR N Q m₀ n s₀ ≤
      (Nstar / (N s₀ * Q s₀ s₀)) ^ n * (obsCount N Q m₀ Obs 0 / m₀ s₀) +
        N s₀ * (∑ t ∈ Obs, Q s₀ t) / (N s₀ * Q s₀ s₀ - Nstar) := by
  set lam := N s₀ * Q s₀ s₀
  set ρ := Nstar / lam
  set c := N s₀ * (∑ t ∈ Obs, Q s₀ t) / lam
  have hlam := H.lam_pos
  have hρ0 : 0 ≤ ρ := div_nonneg H.Nstar_nonneg hlam.le
  have hρ1 : ρ < 1 := (div_lt_one hlam).2 H.rate
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (H.N_nonneg s₀)
    (sum_nonneg fun t _ => H.Q_nonneg s₀ t)) hlam.le
  have hlim : N s₀ * (∑ t ∈ Obs, Q s₀ t) / (lam - Nstar) = c / (1 - ρ) := by
    have h1 : 1 - ρ = (lam - Nstar) / lam := by
      simp only [ρ]; rw [sub_div, div_self (show lam ≠ 0 from hlam.ne')]
    rw [h1, div_div_div_cancel_right₀ hlam.ne']
  rw [hlim]
  -- the recursion r_{n+1} ≤ ρ r_n + c
  have step : ∀ n, obsCount N Q m₀ Obs (n + 1) / genR N Q m₀ (n + 1) s₀ ≤
      ρ * (obsCount N Q m₀ Obs n / genR N Q m₀ n s₀) + c := by
    intro n
    have hx := H.spammer_pos n
    have hx1 := H.spammer_pos (n + 1)
    have hy : 0 ≤ obsCount N Q m₀ Obs (n + 1) := sum_nonneg fun t _ => H.genR_nonneg _ t
    calc obsCount N Q m₀ Obs (n + 1) / genR N Q m₀ (n + 1) s₀
        ≤ obsCount N Q m₀ Obs (n + 1) / (genR N Q m₀ n s₀ * lam) :=
          div_le_div_of_nonneg_left hy (mul_pos hx hlam) (H.spammer_succ n)
      _ ≤ (spammerParent N Q m₀ s₀ Obs n + Nstar * obsCount N Q m₀ Obs n) /
            (genR N Q m₀ n s₀ * lam) :=
          div_le_div_of_nonneg_right (H.obsCount_succ_le n) (mul_pos hx hlam).le
      _ = ρ * (obsCount N Q m₀ Obs n / genR N Q m₀ n s₀) + c := by
          simp only [spammerParent, ρ, c]
          field_simp
          ring
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, genR]
    exact le_add_of_nonneg_right (div_nonneg hc0 (sub_pos.2 hρ1).le)
  | succ n ih =>
    calc _ ≤ ρ * (obsCount N Q m₀ Obs n / genR N Q m₀ n s₀) + c := step n
      _ ≤ ρ * (ρ ^ n * (obsCount N Q m₀ Obs 0 / m₀ s₀) + c / (1 - ρ)) + c :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ = ρ ^ (n + 1) * (obsCount N Q m₀ Obs 0 / m₀ s₀) + c / (1 - ρ) := by
          have : 1 - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
          field_simp
          ring

/-- **The share of observer-bearing universes born to a spammer**, explicit for every generation:
with `B_n` the bound of `ratio_le`, the share in generation `n + 1` is at least
`N s₀ q / (N s₀ q + Nstar B_n)`, where `q = ∑_{t ∈ Obs} Q s₀ t`. -/
theorem spammerParent_share_ge (hq : 0 < ∑ t ∈ Obs, Q s₀ t) (n : ℕ) :
    N s₀ * (∑ t ∈ Obs, Q s₀ t) /
        (N s₀ * (∑ t ∈ Obs, Q s₀ t) + Nstar *
          ((Nstar / (N s₀ * Q s₀ s₀)) ^ n * (obsCount N Q m₀ Obs 0 / m₀ s₀) +
            N s₀ * (∑ t ∈ Obs, Q s₀ t) / (N s₀ * Q s₀ s₀ - Nstar))) ≤
      spammerParent N Q m₀ s₀ Obs n / obsCount N Q m₀ Obs (n + 1) := by
  set a := N s₀ * (∑ t ∈ Obs, Q s₀ t)
  set B := (Nstar / (N s₀ * Q s₀ s₀)) ^ n * (obsCount N Q m₀ Obs 0 / m₀ s₀) +
    N s₀ * (∑ t ∈ Obs, Q s₀ t) / (N s₀ * Q s₀ s₀ - Nstar)
  have hx := H.spammer_pos n
  have hN : 0 < N s₀ := by
    rcases (H.N_nonneg s₀).lt_or_eq with h | h
    · exact h
    · have := H.lam_pos; rw [← h, zero_mul] at this; exact absurd this (lt_irrefl _)
  have ha : 0 < a := mul_pos hN hq
  have hy0 : 0 ≤ obsCount N Q m₀ Obs n := sum_nonneg fun t _ => H.genR_nonneg _ t
  have hr := H.ratio_le n
  have hyB : obsCount N Q m₀ Obs n ≤ B * genR N Q m₀ n s₀ := (div_le_iff₀ hx).1 hr
  have hB0 : 0 ≤ B := (div_nonneg hy0 hx.le).trans hr
  have hsp : spammerParent N Q m₀ s₀ Obs n = genR N Q m₀ n s₀ * a := by
    simp only [spammerParent, a]; ring
  have hden : 0 < spammerParent N Q m₀ s₀ Obs n + Nstar * obsCount N Q m₀ Obs n := by
    rw [hsp]; exact add_pos_of_pos_of_nonneg (mul_pos hx ha) (mul_nonneg H.Nstar_nonneg hy0)
  have hobs1 : 0 < obsCount N Q m₀ Obs (n + 1) := by
    have e : obsCount N Q m₀ Obs (n + 1) =
        spammerParent N Q m₀ s₀ Obs n + ∑ s ∈ Obs, genR N Q m₀ n s * N s * ∑ t ∈ Obs, Q s t := by
      simp only [obsCount, spammerParent, genR]
      rw [Finset.sum_comm, H.univ_eq, sum_insert H.s₀_not_mem]
      simp only [Finset.mul_sum]
    rw [e, hsp]
    exact add_pos_of_pos_of_nonneg (mul_pos hx ha) (sum_nonneg fun s _ => mul_nonneg
      (mul_nonneg (H.genR_nonneg n s) (H.N_nonneg s)) (sum_nonneg fun t _ => H.Q_nonneg s t))
  calc a / (a + Nstar * B) = genR N Q m₀ n s₀ * a / (genR N Q m₀ n s₀ * a + Nstar * (B * genR N Q m₀ n s₀)) := by
        have : a + Nstar * B ≠ 0 := (add_pos_of_pos_of_nonneg ha (mul_nonneg H.Nstar_nonneg hB0)).ne'
        field_simp
    _ ≤ spammerParent N Q m₀ s₀ Obs n / (spammerParent N Q m₀ s₀ Obs n + Nstar * obsCount N Q m₀ Obs n) := by
        rw [hsp]
        exact div_le_div_of_nonneg_left (mul_pos hx ha).le (by rw [← hsp]; exact hden)
          (add_le_add_right (mul_le_mul_of_nonneg_left hyB H.Nstar_nonneg) _)
    _ ≤ spammerParent N Q m₀ s₀ Obs n / obsCount N Q m₀ Obs (n + 1) :=
        div_le_div_of_nonneg_left (by rw [hsp]; exact (mul_pos hx ha).le) hobs1
          (H.obsCount_succ_le n)

/-- **Eventually almost every observer-bearing universe is a spammer's child**: for every
`ε > 0`, from some generation on the share is at least `1 - Nstar / λ - ε`. -/
theorem eventually_spammerParent_share_ge (hq : 0 < ∑ t ∈ Obs, Q s₀ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 - Nstar / (N s₀ * Q s₀ s₀) - ε ≤
      spammerParent N Q m₀ s₀ Obs n / obsCount N Q m₀ Obs (n + 1) := by
  set lam := N s₀ * Q s₀ s₀
  set a := N s₀ * (∑ t ∈ Obs, Q s₀ t)
  set y₀ := obsCount N Q m₀ Obs 0 / m₀ s₀
  have hlam := H.lam_pos
  have hN : 0 < N s₀ := by
    rcases (H.N_nonneg s₀).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hlam; exact absurd hlam (lt_irrefl _)
  have ha : 0 < a := mul_pos hN hq
  have hd : 0 < lam - Nstar := sub_pos.2 H.rate
  -- the bound of `spammerParent_share_ge` is continuous in `ρ^n`, which tends to `0`
  have hρ : Tendsto (fun n => (Nstar / lam) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg H.Nstar_nonneg hlam.le)
      ((div_lt_one hlam).2 H.rate)
  have hf : Tendsto (fun n => a / (a + Nstar * ((Nstar / lam) ^ n * y₀ + a / (lam - Nstar))))
      atTop (𝓝 (a / (a + Nstar * (0 * y₀ + a / (lam - Nstar))))) := by
    refine Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((hρ.mul tendsto_const_nhds).add tendsto_const_nhds))) ?_
    exact (add_pos_of_pos_of_nonneg ha (mul_nonneg H.Nstar_nonneg
      (by rw [zero_mul, zero_add]; exact div_nonneg ha.le hd.le))).ne'
  have hval : a / (a + Nstar * (0 * y₀ + a / (lam - Nstar))) = 1 - Nstar / lam := by
    rw [zero_mul, zero_add]
    have e : a + Nstar * (a / (lam - Nstar)) = a * lam / (lam - Nstar) := by
      field_simp; ring
    rw [e, div_div_eq_mul_div, mul_div_mul_left _ _ ha.ne', sub_div, div_self hlam.ne']
  rw [hval] at hf
  filter_upwards [(hf.eventually (lt_mem_nhds (show 1 - Nstar / lam - ε < 1 - Nstar / lam by
    linarith)))] with n hn
  exact hn.le.trans (H.spammerParent_share_ge hq n)

end PumpHyp

/-! ### The gate -/

/-- The gated kernel: only children whose type passes the filter `G` count as universes. -/
def gateKernel (Q : T → T → ℝ) (G : Finset T) (s t : T) : ℝ := if t ∈ G then Q s t else 0

/-- **A gate that excludes the spammer removes it**: in the gated process the spammer population
is `0` from the first generation on, and no observer-bearing universe has a spammer parent. -/
theorem gate_spammerParent_zero {G : Finset T} {s₀ : T} (hs₀ : s₀ ∉ G) (Obs : Finset T) (n : ℕ) :
    spammerParent N (gateKernel Q G) m₀ s₀ Obs (n + 1) = 0 := by
  simp [spammerParent, genR, gateKernel, hs₀]

/-- **A gate that admits the spammer does nothing against pumping**: the gated process satisfies
the pumping hypotheses with the same self-reproduction rate `λ` (the gated kernel agrees with
`Q` on `G`), so the conclusion of `PumpHyp.eventually_spammerParent_share_ge` holds for it. -/
theorem gated_pumpHyp {G : Finset T} {s₀ : T} {Obs : Finset T} {Nstar : ℝ}
    (H : PumpHyp N Q m₀ s₀ Obs Nstar) (hs₀ : s₀ ∈ G) : PumpHyp N (gateKernel Q G) m₀ s₀ Obs Nstar where
  N_nonneg := H.N_nonneg
  Q_nonneg s t := by unfold gateKernel; split_ifs <;> simp [H.Q_nonneg s t]
  Q_sum s := (sum_le_sum fun t _ => by unfold gateKernel; split_ifs <;> simp [H.Q_nonneg s t]).trans
    (H.Q_sum s)
  m₀_nonneg := H.m₀_nonneg
  m₀_pos := H.m₀_pos
  s₀_not_mem := H.s₀_not_mem
  univ_eq := H.univ_eq
  N_le := H.N_le
  Nstar_nonneg := H.Nstar_nonneg
  rate := by simpa [gateKernel, hs₀] using H.rate

theorem gated_spammerParent_share_ge {G : Finset T} {s₀ : T} {Obs : Finset T} {Nstar : ℝ}
    (H : PumpHyp N Q m₀ s₀ Obs Nstar) (hs₀ : s₀ ∈ G) (hq : 0 < ∑ t ∈ Obs ∩ G, Q s₀ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 - Nstar / (N s₀ * Q s₀ s₀) - ε ≤
      spammerParent N (gateKernel Q G) m₀ s₀ Obs n /
        obsCount N (gateKernel Q G) m₀ Obs (n + 1) := by
  have hq' : 0 < ∑ t ∈ Obs, gateKernel Q G s₀ t := by
    rw [← sum_filter_add_sum_filter_not Obs (· ∈ G)]
    have e1 : ∑ t ∈ Obs with t ∈ G, gateKernel Q G s₀ t = ∑ t ∈ Obs ∩ G, Q s₀ t := by
      rw [filter_mem_eq_inter]
      exact sum_congr rfl fun t ht => by simp [gateKernel, (mem_inter.1 ht).2]
    have e2 : ∑ t ∈ Obs with t ∉ G, gateKernel Q G s₀ t = 0 :=
      sum_eq_zero fun t ht => by simp [gateKernel, (mem_filter.1 ht).2]
    rw [e1, e2, add_zero]
    exact hq
  have := (gated_pumpHyp H hs₀).eventually_spammerParent_share_ge hq' hε
  simpa [gateKernel, hs₀] using this

end Mutation

/-! ### Examples -/

namespace Example

/-- Two types: `false` structured (`N = 2`, one observer), `true` the spammer (`N = 3`, no
observers). -/
noncomputable def N₂ : Bool → ℝ≥0∞ := fun b => bif b then 3 else 2

def o₂ : Bool → ℕ := fun b => bif b then 0 else 1

/-- **Non-vacuity of pumping without mutation.** -/
theorem pumping :
    Tendsto (fun n => tiltProb (fun _ => (2⁻¹ : ℝ≥0∞)) (fun t => N₂ t ^ n) {t | o₂ t ≠ 0}) atTop
      (𝓝 0) := by
  refine tendsto_tiltProb_observers_zero (s₀ := true) o₂ (by simp) (fun _ => by simp)
    (by simp [N₂]) (by simp [N₂]) (fun t ht => ?_)
  cases t
  · simp only [N₂, Bool.cond_false, Bool.cond_true]; norm_num
  · simp [o₂] at ht

/-- **Non-vacuity of the pumping theorem with mutation.** Spammer `true`: `N = 10`, stays a
spammer with probability `9/10`, mutates into the structured type with probability `1/10`.
Structured type `false`: `N = 2`, breeds true. -/
theorem spammer_hyp :
    PumpHyp (fun b => bif b then (10 : ℝ) else 2)
      (fun s t => bif s then (bif t then 9 / 10 else 1 / 10) else (bif t then 0 else 1))
      (fun _ => 1) true {false} 2 where
  N_nonneg s := by cases s <;> norm_num
  Q_nonneg s t := by cases s <;> cases t <;> norm_num
  Q_sum s := by cases s <;> norm_num
  m₀_nonneg _ := zero_le_one
  m₀_pos := one_pos
  s₀_not_mem := by simp
  univ_eq := by decide
  N_le t ht := by simp at ht; subst ht; norm_num
  Nstar_nonneg := by norm_num
  rate := by norm_num

end Example

end SOA.Selection
