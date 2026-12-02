import SOA.Papers.Mariven.MultiplicityPumping
import SOA.Solomonoff.BridgeMixture
import SOA.Solomonoff.Coding
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

/-!
# Infra-Bayesian physicalism, the bridge transform, and multiplicity invariance

Kosoy and Appel (*Infra-Bayesian physicalism: a formal theory of naturalized induction*, 2021)
reformulate embedded agency without Cartesian agent–environment boundaries or anthropic
observer-locator priors. Instead of pairing a world description with an explicit index selecting one
physical subsystem among `2^L` candidates, a physical hypothesis is an **infra-measure**
(`InfraDist` / `InfraMeasure`): a nonempty family of subprobability-measure and Nirvāṇa-offset pairs
`(m, b)` evaluated by a concave lower-envelope expectation functional
`H.eval f = ⨅ (m, b) ∈ H, (∫ f dm + b)`.

Conditioning on an agent policy `π : Inp → Out` implemented by physical computation `G` is performed
by the **bridge transform** (`Bridge.transform`): every world `w` in which `G`
physically executes an input–output pair `(inp, out)` violating `π inp = out` is logically refuted
and mapped to Nirvāṇa utility `1`, shifting its measure mass `m(Cᶜ)` into the offset `b + m(Cᶜ)` so
that unit-sum normalization `m(univ) + b = 1` is preserved identically.

## Main definitions

* `BoundedMeasurable`: bounded measurable real-valued payoffs `X → ℝ`.
* `InfraPair X`, `InfraDist X` (`InfraMeasure X`): subprobability-plus-offset pairs `(m, b)` with
  `m(univ) ≤ 1`, `0 ≤ b`, and concave lower-envelope expectation `InfraDist.eval`.
* `InfraDist.IsCrisp`, `InfraDist.IsGrounded`, `InfraDist.IsUnitSum`: crisp probability-mass
  infradistributions (`m(univ) = 1`), grounded penalties (`⨅ b = 0`), and Nirvāṇa-normalized
  `a`-infradistributions (`m.real univ + b = 1`).
* `InfraDist.dualPenalty`: Legendre–Fenchel conjugate penalty `c*(μ) = ⨆_f (H.eval f - ∫ f dμ)` over
  bounded measurable payoffs.
* `InfraDist.mix`, `universalInfraPrior`: binary convex mixtures and countable `PrefixMachine`
  universal infra-priors weighting law `i` by `2^{-KP(i)}` with Kraft slack routed to Nirvāṇa.
* `Bridge`, `Bridge.Consistent`, `Bridge.payoff`, `Bridge.transform`: physical
  computation execution relations and the updateless logical bridge transform `Bridge → InfraMeasure`.
* `NewcombProblem`, `newcombBridge`, `newcombInfraDist`: physicalist Newcomb decision problem with
  predictor simulation of `G`.

## Main results

* `InfraDist.eval_mono`, `InfraDist.eval_concave`, `InfraDist.eval_add_const_of_isCrisp`,
  `InfraDist.eval_const_one_of_unitSum`, `nirvana_not_shift_equivariant`: monotonicity, concavity,
  crisp constant-shift equivariance, Nirvāṇa invariance `H.eval (const 1) = 1`, and sharpness test
  showing non-crisp Nirvāṇa states violate full constant-shift equivariance.
* `InfraDist.eval_eq_iInf_dualPenalty`, `InfraDist.dualPenalty_singleton_eq`,
  `InfraDist.dualPenalty_closed_epigraph`: exact Legendre–Fenchel biconjugate representation
  `H.eval f = ⨅ μ : FiniteMeasure X, (∫ f dμ + H.dualPenalty μ)`, exact offset recovery on singletons, and
  lower-semicontinuous epigraph closedness under bounded-measurable convergence.
* `Bridge.transform_isUnitSum`, `Bridge.nirvana_invariant`, `Bridge.eval_transform_eq`: unit-sum
  preservation, Nirvāṇa invariance, and the fundamental identity
  `(B.transform H G π).eval u = H.eval (B.payoff G π u)`.
* `dominance_without_locator_cost`, `loss_bridgeTransform_universalInfraPrior`,
  `cartesian_locator_penalty_contrast`: universal infra-prior dominance with **zero bridge/locator
  complexity penalty** (`2^{-KP(i_true)}` independent of subsystem count `2^L`), contrasted with the
  inevitable `≤ 2^{-L}` Kraft pigeonhole penalty of Cartesian `(law, locator)` codes.
* `zero_copies_zero_leverage`, `existence_weighted_leverage`, `pumping_zero_leverage`,
  `stochastic_spam_leverage_decay`: decision leverage scales
  with the probability that `G` exists rather than copy multiplicity; exhaustive Bubble-Chamber copy
  pumping collapses to Nirvāṇa `1` with zero strategic distortion; independent noisy copy spam
  decays exponentially as `≤ 2^{-N}`.
* `newcomb_cdt_pointwise_twoBox`, `newcomb_udt_oneBox_optimal`: in `NewcombProblem`, two-boxing
  strictly dominates one-boxing holding the prediction fixed, whereas updateless `Bridge.transform`
  evaluation strictly selects one-boxing as globally optimal over all policies `π : Unit → Bool`.

## References

* Vanessa Kosoy and Alexander Appel, *Infra-Bayesian physicalism: a formal theory of naturalized
  induction*, Alignment Forum / MIRI Technical Report (2021).
* Vanessa Kosoy, *Infra-Bayesianism unwrapped* (2020).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Embedded

open SOA.Solomonoff (PrefixMachine twoPowNeg twoPowNeg_ne_top)

/-! ### Bounded measurable payoffs and infra-measures -/

/-- A payoff `f : X → ℝ` is bounded and measurable if it is measurable and uniformly bounded in
absolute value by some `M ≥ 0`. -/
def BoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M

namespace BoundedMeasurable

variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}

theorem const (c : ℝ) : BoundedMeasurable (fun _ : X => c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ => le_rfl⟩

theorem zero : BoundedMeasurable (fun _ : X => (0 : ℝ)) := const 0

theorem one : BoundedMeasurable (fun _ : X => (1 : ℝ)) := const 1

theorem add (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  obtain ⟨hmf, M₁, hM₁, hb₁⟩ := hf
  obtain ⟨hmg, M₂, hM₂, hb₂⟩ := hg
  exact ⟨hmf.add hmg, M₁ + M₂, add_nonneg hM₁ hM₂,
    fun x => (abs_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))⟩

theorem of_unitInterval (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    BoundedMeasurable f :=
  ⟨hf_meas, 1, zero_le_one, fun x => abs_le.2 ⟨by linarith [hf0 x], hf1 x⟩⟩

theorem integrable (hf : BoundedMeasurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hmf, M, _, hb⟩ := hf
  refine Integrable.of_bound hmf.aestronglyMeasurable M (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hb x

end BoundedMeasurable

/-- A single credal point `(m, b)` of an infra-measure: a finite subprobability measure `m`
(`m(univ) ≤ 1`) paired with a nonnegative Nirvāṇa offset `b ≥ 0`. -/
structure InfraPair (X : Type*) [MeasurableSpace X] where
  /-- Subprobability measure component. -/
  m : Measure X
  /-- Subprobability bound `m(univ) ≤ 1`. -/
  subprob : m Set.univ ≤ 1
  /-- Nonnegative Nirvāṇa utility offset. -/
  b : ℝ
  /-- Nonnegativity of `b`. -/
  b_nonneg : 0 ≤ b

instance InfraPair.finite {X : Type*} [MeasurableSpace X] (p : InfraPair X) : IsFiniteMeasure p.m :=
  ⟨p.subprob.trans_lt ENNReal.one_lt_top⟩

namespace InfraPair

variable {X : Type*} [MeasurableSpace X]

/-- Affine expectation of `f` at a single `(m, b)` pair: `∫ f dm + b`. -/
noncomputable def eval (p : InfraPair X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂p.m + p.b

@[simp] theorem eval_mk (m : Measure X) (hsub : m Set.univ ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) (f : X → ℝ) :
    (⟨m, hsub, b, hb⟩ : InfraPair X).eval f = ∫ x, f x ∂m + b := rfl

theorem real_univ_le_one (p : InfraPair X) : p.m.real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top p.subprob).trans_eq ENNReal.toReal_one

theorem real_univ_nonneg (p : InfraPair X) : 0 ≤ p.m.real Set.univ :=
  measureReal_nonneg

theorem abs_integral_le (p : InfraPair X) {f : X → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) : |∫ x, f x ∂p.m| ≤ M :=
  (norm_integral_le_of_norm_le_const (f := f) (ae_of_all p.m h)).trans
    (mul_le_of_le_one_right hM p.real_univ_le_one)

@[simp] theorem eval_const (p : InfraPair X) (c : ℝ) :
    p.eval (fun _ => c) = p.m.real Set.univ * c + p.b := by
  simp [eval, smul_eq_mul]

@[simp] theorem eval_const_one (p : InfraPair X) :
    p.eval (fun _ => 1) = p.m.real Set.univ + p.b := by
  simp [eval]

@[simp] theorem eval_zero (p : InfraPair X) :
    p.eval (fun _ => 0) = p.b := by
  simp [eval]

theorem eval_mono (p : InfraPair X) {f g : X → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hfg : ∀ x, f x ≤ g x) :
    p.eval f ≤ p.eval g :=
  add_le_add_left (integral_mono (hf.integrable p.m) (hg.integrable p.m) hfg) p.b

theorem eval_affine (p : InfraPair X) {f g : X → ℝ} {t : ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    p.eval (fun x => t * f x + (1 - t) * g x) = t * p.eval f + (1 - t) * p.eval g := by
  have h1 : Integrable (fun x => t * f x) p.m := (hf.integrable p.m).const_mul t
  have h2 : Integrable (fun x => (1 - t) * g x) p.m := (hg.integrable p.m).const_mul (1 - t)
  have hint : ∫ x, (t * f x + (1 - t) * g x) ∂p.m =
      t * ∫ x, f x ∂p.m + (1 - t) * ∫ x, g x ∂p.m := by
    calc ∫ x, (t * f x + (1 - t) * g x) ∂p.m
        = ∫ x, t * f x ∂p.m + ∫ x, (1 - t) * g x ∂p.m := integral_add h1 h2
      _ = t * ∫ x, f x ∂p.m + (1 - t) * ∫ x, g x ∂p.m := by
          rw [integral_const_mul, integral_const_mul]
  rw [eval, eval, eval, hint]
  ring

/-- Pure Nirvāṇa pair `(0, 1)`: zero measure mass, offset `1`. -/
noncomputable def nirvana (X : Type*) [MeasurableSpace X] : InfraPair X where
  m := 0
  subprob := by simp
  b := 1
  b_nonneg := zero_le_one

@[simp] theorem nirvana_eval {X : Type*} [MeasurableSpace X] (f : X → ℝ) :
    (nirvana X).eval f = 1 := by
  simp [nirvana]

/-- Crisp Dirac point-mass pair `(δ_x, 0)` at `x : X`. -/
noncomputable def dirac {X : Type*} [MeasurableSpace X] (x : X) : InfraPair X where
  m := Measure.dirac x
  subprob := by simp
  b := 0
  b_nonneg := le_rfl

@[simp] theorem dirac_m {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x).m = Measure.dirac x := rfl

@[simp] theorem dirac_b {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x).b = 0 := rfl

@[simp] theorem eval_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (f : X → ℝ) :
    (dirac x).eval f = f x := by
  simp [dirac]

end InfraPair

/-- An **infra-distribution** (or **infra-measure**, Kosoy & Appel 2021) on a measurable space `X`:
a nonempty carrier of `(m, b)` subprobability-offset pairs evaluated via their concave lower
envelope `⨅ p ∈ carrier, (∫ f dp.m + p.b)`. -/
structure InfraDist (X : Type*) [MeasurableSpace X] where
  /-- Nonempty credal carrier of `(m, b)` pairs. -/
  carrier : Set (InfraPair X)
  /-- Nonemptiness of the carrier. -/
  nonempty : carrier.Nonempty

/-- Alias matching Kosoy–Appel's `InfraMeasure` terminology. -/
abbrev InfraMeasure (X : Type*) [MeasurableSpace X] := InfraDist X

namespace InfraDist

variable {X : Type*} [MeasurableSpace X]

instance (H : InfraDist X) : Nonempty H.carrier := H.nonempty.to_subtype

/-- Concave lower-envelope expectation functional `H.eval f = ⨅ p ∈ H.carrier, (∫ f dp.m + p.b)`. -/
noncomputable def eval (H : InfraDist X) (f : X → ℝ) : ℝ :=
  ⨅ p : H.carrier, p.1.eval f

/-- Singleton infra-measure generated by one `InfraPair`. -/
def singleton (p : InfraPair X) : InfraDist X where
  carrier := {p}
  nonempty := ⟨p, rfl⟩

@[simp] theorem eval_singleton (p : InfraPair X) (f : X → ℝ) :
    (singleton p).eval f = p.eval f := by
  change (⨅ q : ({p} : Set (InfraPair X)), q.val.eval f) = _
  rw [ciInf_unique]
  rfl

/-- Pure Nirvāṇa infra-measure `{(0, 1)}`, evaluating every payoff identically to `1`. -/
noncomputable def pureNirvana (X : Type*) [MeasurableSpace X] : InfraDist X :=
  singleton (InfraPair.nirvana X)

@[simp] theorem eval_pureNirvana (f : X → ℝ) :
    (pureNirvana X).eval f = 1 := by
  simp [pureNirvana]

theorem bddBelow_eval_range (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    BddBelow (Set.range fun p : H.carrier => p.1.eval f) := by
  obtain ⟨_, M, hM, h⟩ := hf
  refine ⟨-M, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (neg_le_of_abs_le (p.1.abs_integral_le hM h)).trans (le_add_of_nonneg_right p.1.b_nonneg)

theorem eval_le_of_mem (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    H.eval f ≤ p.eval f :=
  ciInf_le (H.bddBelow_eval_range hf) ⟨p, hp⟩

theorem le_eval_iff (H : InfraDist X) {c : ℝ} {f : X → ℝ} (hf : BoundedMeasurable f) :
    c ≤ H.eval f ↔ ∀ p ∈ H.carrier, c ≤ p.eval f :=
  ⟨fun hc _ hp => hc.trans (H.eval_le_of_mem hp hf), fun h => le_ciInf fun p => h p.1 p.2⟩

/-- **Monotonicity**: pointwise dominance `f ≤ g` implies `H.eval f ≤ H.eval g`. -/
theorem eval_mono (H : InfraDist X) {f g : X → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hfg : ∀ x, f x ≤ g x) :
    H.eval f ≤ H.eval g :=
  le_ciInf fun p => (H.eval_le_of_mem p.2 hf).trans (p.1.eval_mono hf hg hfg)

/-- **Concavity**: `H.eval` is concave on bounded measurable payoffs. -/
theorem eval_concave (H : InfraDist X) {f g : X → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    t * H.eval f + (1 - t) * H.eval g ≤ H.eval (fun x => t * f x + (1 - t) * g x) := by
  refine le_ciInf fun p => ?_
  rw [p.1.eval_affine hf hg]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (H.eval_le_of_mem p.2 hf) ht0)
    (mul_le_mul_of_nonneg_left (H.eval_le_of_mem p.2 hg) (sub_nonneg.2 ht1))

/-! ### Crispness, unit-sum normalization, and Nirvāṇa invariance -/

/-- An infra-measure is **crisp** if every `(m, b)` in its carrier is a full probability measure
(`m(univ) = 1`). -/
def IsCrisp (H : InfraDist X) : Prop :=
  ∀ p ∈ H.carrier, p.m Set.univ = 1

/-- An infra-measure is **grounded** if `⨅ p ∈ H.carrier, p.b = 0`. -/
def IsGrounded (H : InfraDist X) : Prop :=
  ⨅ p : H.carrier, p.1.b = 0

/-- An infra-measure is **unit-sum normalized** (Kosoy–Appel `a`-infradistribution with `a = 1`)
if every `(m, b)` in its carrier satisfies `m.real univ + b = 1`, equivalently `p.eval 1 = 1`. -/
def IsUnitSum (H : InfraDist X) : Prop :=
  ∀ p ∈ H.carrier, p.m.real Set.univ + p.b = 1

theorem offset_le_one_of_unitSum {H : InfraDist X} (hU : H.IsUnitSum)
    {p : InfraPair X} (hp : p ∈ H.carrier) : p.b ≤ 1 := by
  linarith [hU p hp, p.real_univ_nonneg]

/-- **Crisp Shift Equivariance**: if `H.IsCrisp`, `H.eval (f + c) = H.eval f + c` for every real
constant `c : ℝ`. -/
theorem eval_add_const_of_isCrisp (H : InfraDist X) (hCrisp : H.IsCrisp)
    {f : X → ℝ} (hf : BoundedMeasurable f) (c : ℝ) :
    H.eval (fun x => f x + c) = H.eval f + c := by
  have hp_shift : ∀ p : H.carrier, p.1.eval (fun x => f x + c) = p.1.eval f + c := by
    intro p
    have huniv : p.1.m.real Set.univ = 1 := by
      rw [measureReal_def, hCrisp p.1 p.2, ENNReal.toReal_one]
    rw [InfraPair.eval, InfraPair.eval, integral_add (hf.integrable p.1.m) (integrable_const c)]
    simp [smul_eq_mul, huniv]
    ring
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun p => ?_
    rw [sub_le_iff_le_add, ← hp_shift p]
    exact H.eval_le_of_mem p.2 (hf.add (BoundedMeasurable.const c))
  · refine le_ciInf fun p => ?_
    rw [hp_shift p]
    exact add_le_add_left (H.eval_le_of_mem p.2 hf) c

theorem eval_const_of_isCrisp_isGrounded (H : InfraDist X)
    (hCrisp : H.IsCrisp) (hGround : H.IsGrounded) (c : ℝ) :
    H.eval (fun _ => c) = c := by
  have hzero : H.eval (fun _ => (0 : ℝ)) = 0 := by
    simpa [eval, IsGrounded] using hGround
  have := H.eval_add_const_of_isCrisp hCrisp BoundedMeasurable.zero c
  simpa [hzero] using this

/-- **Nirvāṇa Invariance (`eval_const_one_of_unitSum`)**: every unit-sum infra-measure assigns
exact expectation `1` to the constant Nirvāṇa payoff `1`. -/
theorem eval_const_one_of_unitSum (H : InfraDist X) (hU : H.IsUnitSum) :
    H.eval (fun _ => 1) = 1 := by
  have h1 : ∀ p : H.carrier, p.1.eval (fun _ => 1) = 1 := fun p => by
    rw [InfraPair.eval_const_one, hU p.1 p.2]
  simp_rw [eval, h1]
  exact ciInf_const

/-- Subadditivity under nonnegative constant shifts on arbitrary subprobability infra-measures. -/
theorem eval_add_const_le_of_nonneg (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f)
    {c : ℝ} (hc : 0 ≤ c) :
    H.eval (fun x => f x + c) ≤ H.eval f + c := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun p => ?_
  rw [sub_le_iff_le_add]
  refine (H.eval_le_of_mem p.2 (hf.add (BoundedMeasurable.const c))).trans ?_
  rw [InfraPair.eval, InfraPair.eval, integral_add (hf.integrable p.1.m) (integrable_const c)]
  simp only [integral_const, smul_eq_mul]
  nlinarith [p.1.real_univ_le_one]

/-- **Sharpness / Negative Test (`nirvana_not_shift_equivariant`)**: `pureNirvana` is unit-sum
normalized (`m(univ) + b = 0 + 1 = 1`) and Nirvāṇa-invariant (`eval 1 = 1`), yet violates crisp
constant-shift equivariance: `eval (0 + 2) = 1 ≠ eval 0 + 2 = 3`. -/
theorem nirvana_not_shift_equivariant (X : Type*) [MeasurableSpace X] :
    (pureNirvana X).IsUnitSum ∧
    (pureNirvana X).eval (fun _ => 1) = 1 ∧
    (pureNirvana X).eval (fun _ => (0 : ℝ) + 2) ≠
      (pureNirvana X).eval (fun _ => (0 : ℝ)) + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [pureNirvana, singleton] at hp
    subst hp
    simp [InfraPair.nirvana]
  · simp
  · simp

/-! ### Lower-semicontinuous Legendre–Fenchel representation over credal `(m, b)` pairs -/

/-- The least extended-real offset making integration against `μ` dominate the lower expectation. -/
noncomputable def dualPenalty (H : InfraDist X) (μ : Measure X) [IsFiniteMeasure μ] : EReal :=
  ⨆ f : {f : X → ℝ // BoundedMeasurable f}, ((H.eval f.1 - ∫ x, f.1 x ∂μ : ℝ) : EReal)

theorem eval_sub_integral_le_dualPenalty (H : InfraDist X) (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    ((H.eval f - ∫ x, f x ∂μ : ℝ) : EReal) ≤ H.dualPenalty μ :=
  le_iSup (fun g : {g : X → ℝ // BoundedMeasurable g} => ((H.eval g.1 - ∫ x, g.1 x ∂μ : ℝ) : EReal))
    ⟨f, hf⟩

theorem dualPenalty_le_iff (H : InfraDist X) (μ : Measure X) [IsFiniteMeasure μ] (C : ℝ) :
    H.dualPenalty μ ≤ C ↔ ∀ f : X → ℝ, BoundedMeasurable f → H.eval f - ∫ x, f x ∂μ ≤ C := by
  simp only [dualPenalty, iSup_le_iff, Subtype.forall, EReal.coe_le_coe_iff]

/-- Unbounded discrepancies force infinite penalty. -/
theorem dualPenalty_eq_top_iff (H : InfraDist X) (μ : Measure X) [IsFiniteMeasure μ] :
    H.dualPenalty μ = ⊤ ↔ ∀ C : ℝ, ∃ f : X → ℝ, BoundedMeasurable f ∧ C < H.eval f - ∫ x, f x ∂μ := by
  simp only [EReal.eq_top_iff_forall_lt, lt_iff_not_ge, H.dualPenalty_le_iff]
  push Not
  rfl

theorem dualPenalty_le_offset (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier) :
    H.dualPenalty p.m ≤ p.b :=
  (H.dualPenalty_le_iff _ _).2 fun _ hf => sub_le_iff_le_add'.2 (H.eval_le_of_mem hp hf)

/-- Fenchel biconjugation over all finite measures. A carrier point supplies an affine
majorant, while every test payoff supplies the reverse inequality for every measure. -/
theorem eval_eq_iInf_dualPenalty (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    (H.eval f : EReal) = ⨅ μ : FiniteMeasure X, ((∫ x, f x ∂(μ : Measure X) : ℝ) : EReal) +
      H.dualPenalty μ := by
  refine le_antisymm (le_iInf fun μ => ?_) ?_
  · calc (H.eval f : EReal) = ((∫ x, f x ∂(μ : Measure X) : ℝ) : EReal) +
          ((H.eval f - ∫ x, f x ∂(μ : Measure X) : ℝ) : EReal) := by rw [← EReal.coe_add]; simp
      _ ≤ _ := add_le_add_right (H.eval_sub_integral_le_dualPenalty μ hf) _
  · rw [eval, Monotone.map_ciInf_of_continuousAt continuous_coe_real_ereal.continuousAt
        (fun _ _ h => EReal.coe_le_coe_iff.2 h) (H.bddBelow_eval_range hf)]
    refine le_iInf fun p => (iInf_le _ (⟨p.1.m, p.1.finite⟩ : FiniteMeasure X)).trans ?_
    exact add_le_add_right (H.dualPenalty_le_offset p.2) _

theorem dualPenalty_singleton_eq (p : InfraPair X) :
    (singleton p).dualPenalty p.m = p.b := by
  refine le_antisymm ((singleton p).dualPenalty_le_offset rfl) ?_
  simpa using (singleton p).eval_sub_integral_le_dualPenalty p.m BoundedMeasurable.zero

/-- For a singleton, every other finite measure has infinite penalty. Scaling the indicator
of a distinguishing measurable set separates the two affine expectations. -/
theorem dualPenalty_singleton_of_ne (p : InfraPair X) {μ : Measure X} [IsFiniteMeasure μ]
    (hne : p.m ≠ μ) : (singleton p).dualPenalty μ = ⊤ := by
  classical
  obtain ⟨s, hs, hd⟩ : ∃ s, MeasurableSet s ∧ p.m.real s ≠ μ.real s := by
    by_contra! he
    exact hne (Measure.ext fun s hs => (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top p.m s) (measure_ne_top μ s)).1 (he s hs))
  apply ((singleton p).dualPenalty_eq_top_iff μ).2
  intro C
  let t := (C + 1 - p.b) / (p.m.real s - μ.real s)
  refine ⟨s.indicator (fun _ => t), ⟨measurable_const.indicator hs, |t|, abs_nonneg _, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, abs_nonneg]
  · rw [eval_singleton, InfraPair.eval, integral_indicator_const _ hs, integral_indicator_const _ hs]
    simp only [smul_eq_mul]
    have ht := div_mul_cancel₀ (C + 1 - p.b) (sub_ne_zero.2 hd)
    change t * (p.m.real s - μ.real s) = _ at ht
    linarith only [ht]

/-- Each real sublevel set is sequentially closed under convergence on bounded measurable tests. -/
theorem dualPenalty_closed_epigraph (H : InfraDist X) (μ_seq : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μ_seq n)] [IsFiniteMeasure μ]
    {C : ℝ} (hlevel : ∀ n, H.dualPenalty (μ_seq n) ≤ C)
    (hconv : ∀ f : X → ℝ, BoundedMeasurable f →
      Tendsto (fun n => ∫ x, f x ∂(μ_seq n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    H.dualPenalty μ ≤ C :=
  (H.dualPenalty_le_iff μ C).2 fun f hf =>
    le_of_tendsto (tendsto_const_nhds.sub (hconv f hf)) (Eventually.of_forall fun n =>
      (H.dualPenalty_le_iff _ C).1 (hlevel n) f hf)

/-! ### Binary convex mixtures and countable prefix-machine mixtures -/

/-- Binary convex combination of two `InfraPair`s with weight `t ∈ [0, 1]`. -/
noncomputable def mixPair (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p₁ p₂ : InfraPair X) : InfraPair X :=
  let m' : Measure X := ENNReal.ofReal t • p₁.m + ENNReal.ofReal (1 - t) • p₂.m
  have hsub : m' Set.univ ≤ 1 := by
    dsimp only [m']
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    calc ENNReal.ofReal t * p₁.m Set.univ + ENNReal.ofReal (1 - t) * p₂.m Set.univ
        ≤ ENNReal.ofReal t * 1 + ENNReal.ofReal (1 - t) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left p₁.subprob zero_le)
            (mul_le_mul_of_nonneg_left p₂.subprob zero_le)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.2 ht1),
            add_sub_cancel, ENNReal.ofReal_one]
  { m := m'
    subprob := hsub
    b := t * p₁.b + (1 - t) * p₂.b
    b_nonneg := add_nonneg (mul_nonneg ht0 p₁.b_nonneg)
      (mul_nonneg (sub_nonneg.2 ht1) p₂.b_nonneg) }

theorem eval_mixPair (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p₁ p₂ : InfraPair X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    (mixPair t ht0 ht1 p₁ p₂).eval f = t * p₁.eval f + (1 - t) * p₂.eval f := by
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal t • p₁.m) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal (1 - t) • p₂.m) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [mixPair, InfraPair.eval_mk, InfraPair.eval, InfraPair.eval,
    integral_add_measure (hf.integrable _) (hf.integrable _),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.2 ht1),
    smul_eq_mul, smul_eq_mul]
  ring

/-- Binary convex mixture `t H₁ + (1 - t) H₂` of two infra-measures. -/
noncomputable def mix (H₁ H₂ : InfraDist X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InfraDist X where
  carrier := Set.image2 (mixPair t ht0 ht1) H₁.carrier H₂.carrier
  nonempty := H₁.nonempty.image2 H₂.nonempty

theorem mix_isUnitSum {H₁ H₂ : InfraDist X} (h₁ : H₁.IsUnitSum) (h₂ : H₂.IsUnitSum)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (H₁.mix H₂ t ht0 ht1).IsUnitSum := by
  rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rw [← InfraPair.eval_const_one, eval_mixPair t ht0 ht1 p₁ p₂ BoundedMeasurable.one,
    InfraPair.eval_const_one, InfraPair.eval_const_one, h₁ p₁ hp₁, h₂ p₂ hp₂]
  ring

/-- **Exact Binary Mixture Expectation**: `(H₁.mix H₂ t).eval f = t * H₁.eval f + (1 - t) * H₂.eval f`. -/
theorem eval_mix (H₁ H₂ : InfraDist X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (H₁.mix H₂ t ht0 ht1).eval f = t * H₁.eval f + (1 - t) * H₂.eval f := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨⟨p₁, hp₁⟩, hp₁_lt⟩ :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (H₁.eval f) (half_pos hε))
    obtain ⟨⟨p₂, hp₂⟩, hp₂_lt⟩ :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (H₂.eval f) (half_pos hε))
    have hmem : mixPair t ht0 ht1 p₁ p₂ ∈ (H₁.mix H₂ t ht0 ht1).carrier :=
      ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    calc (H₁.mix H₂ t ht0 ht1).eval f
        ≤ (mixPair t ht0 ht1 p₁ p₂).eval f :=
          (H₁.mix H₂ t ht0 ht1).eval_le_of_mem hmem hf
      _ = t * p₁.eval f + (1 - t) * p₂.eval f := eval_mixPair t ht0 ht1 p₁ p₂ hf
      _ ≤ t * (H₁.eval f + ε / 2) + (1 - t) * (H₂.eval f + ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁_lt.le ht0)
            (mul_le_mul_of_nonneg_left hp₂_lt.le (sub_nonneg.2 ht1))
      _ < t * H₁.eval f + (1 - t) * H₂.eval f + ε := by linarith
  · refine le_ciInf fun q => ?_
    obtain ⟨p₁, hp₁, p₂, hp₂, hq⟩ := q.2
    rw [← hq, eval_mixPair t ht0 ht1 p₁ p₂ hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (H₁.eval_le_of_mem hp₁ hf) ht0)
      (mul_le_mul_of_nonneg_left (H₂.eval_le_of_mem hp₂ hf) (sub_nonneg.2 ht1))

end InfraDist

/-! ### Countable prefix-machine universal infra-prior -/

section UniversalInfraPrior

/-- Real prefix-complexity weight `2^{-KP_V(i)} ∈ [0, 1]`. -/
noncomputable def kpWeight {α : Type} [Primcodable α] (V : PrefixMachine α) (i : α) : ℝ :=
  (twoPowNeg (V.KP i)).toReal

/-- Nonnegative Kraft slack `1 - ∑' i, 2^{-KP_V(i)} ≥ 0` routed to Nirvāṇa in a universal
infra-prior so that unit-sum normalization `m(univ) + b = 1` holds identically. -/
noncomputable def kraftSlack {α : Type} [Primcodable α] (V : PrefixMachine α) : ℝ :=
  1 - (∑' i, twoPowNeg (V.KP i)).toReal

theorem kpWeight_nonneg {α : Type} [Primcodable α] (V : PrefixMachine α) (i : α) :
    0 ≤ kpWeight V i :=
  ENNReal.toReal_nonneg

theorem summable_kpWeight {α : Type} [Primcodable α] (V : PrefixMachine α) :
    Summable (kpWeight V) :=
  ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top V.tsum_twoPowNeg_KP_le_one)

theorem tsum_kpWeight_eq {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∑' i, kpWeight V i = (∑' i, twoPowNeg (V.KP i)).toReal :=
  (ENNReal.tsum_toReal_eq fun i => twoPowNeg_ne_top (V.KP i)).symm

theorem tsum_kpWeight_le_one {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∑' i, kpWeight V i ≤ 1 := by
  rw [tsum_kpWeight_eq]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top V.tsum_twoPowNeg_KP_le_one).trans_eq
    ENNReal.toReal_one

theorem kraftSlack_nonneg {α : Type} [Primcodable α] (V : PrefixMachine α) :
    0 ≤ kraftSlack V := by
  unfold kraftSlack
  linarith [tsum_kpWeight_le_one V, tsum_kpWeight_eq V]

theorem tsum_kpWeight_add_kraftSlack {α : Type} [Primcodable α] (V : PrefixMachine α) :
    (∑' i, kpWeight V i) + kraftSlack V = 1 := by
  rw [tsum_kpWeight_eq, kraftSlack]
  ring

private theorem summable_weighted_offsets {ι : Type} [Primcodable ι] {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine ι) (p : ι → InfraPair X) (hb : ∀ i, (p i).b ≤ 1) :
    Summable fun i => kpWeight V i * (p i).b :=
  (summable_kpWeight V).of_nonneg_of_le (fun i => mul_nonneg (kpWeight_nonneg V i) (p i).b_nonneg)
    (fun i => mul_le_of_le_one_right (kpWeight_nonneg V i) (hb i))

/-- Countable prefix-weighted mixture of a family of `InfraPair`s with Kraft slack routed to `b`. -/
noncomputable def countableMixPair {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (p : LawIdx → InfraPair X)
    (hb : Summable fun i => kpWeight V i * (p i).b) : InfraPair X :=
  let m' : Measure X := Measure.sum (fun i => twoPowNeg (V.KP i) • (p i).m)
  have hsub : m' Set.univ ≤ 1 := by
    dsimp only [m']
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' i, (twoPowNeg (V.KP i) • (p i).m) Set.univ
        = ∑' i, twoPowNeg (V.KP i) * (p i).m Set.univ := by simp [smul_apply]
      _ ≤ ∑' i, twoPowNeg (V.KP i) * 1 :=
          tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (p i).subprob zero_le
      _ ≤ 1 := by simpa using V.tsum_twoPowNeg_KP_le_one
  { m := m'
    subprob := hsub
    b := (∑' i, kpWeight V i * (p i).b) + kraftSlack V
    b_nonneg := add_nonneg
      (hb.hasSum.nonneg fun i => mul_nonneg (kpWeight_nonneg V i) (p i).b_nonneg)
      (kraftSlack_nonneg V) }

theorem eval_countableMixPair {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (p : LawIdx → InfraPair X)
    (hsum_b : Summable fun i => kpWeight V i * (p i).b)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (countableMixPair V p hsum_b).eval f =
      (∑' i, kpWeight V i * (p i).eval f) + kraftSlack V := by
  have hint_sum : Integrable f (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
    have : IsFiniteMeasure (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
      (countableMixPair V p hsum_b).finite
    hf.integrable _
  have hsum_int : Summable (fun i => ∫ x, f x ∂(twoPowNeg (V.KP i) • (p i).m)) :=
    (hasSum_integral_measure hint_sum).summable
  have hterm_eq : (fun i => ∫ x, f x ∂(twoPowNeg (V.KP i) • (p i).m)) =
      fun i => kpWeight V i * ∫ x, f x ∂(p i).m := by
    funext i
    rw [integral_smul_measure, smul_eq_mul, kpWeight]
  have hsum_int' : Summable (fun i => kpWeight V i * ∫ x, f x ∂(p i).m) :=
    hterm_eq ▸ hsum_int
  rw [countableMixPair, InfraPair.eval_mk, integral_sum_measure hint_sum, hterm_eq, ← add_assoc,
    ← hsum_int'.tsum_add hsum_b]
  congr 1
  refine tsum_congr fun i => ?_
  rw [InfraPair.eval]
  ring

/-- **Universal Infra-Prior (`universalInfraPrior V Φ hU`)**: countable prefix-complexity mixture over
an indexed family of physical infra-hypotheses `Φ : LawIdx → InfraDist X`. -/
noncomputable def universalInfraPrior {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (Φ : LawIdx → InfraDist X) (hU : ∀ i, (Φ i).IsUnitSum) : InfraDist X where
  carrier := {q | ∃ p : LawIdx → InfraPair X, ∃ hp : ∀ i, p i ∈ (Φ i).carrier,
    q = countableMixPair V p (summable_weighted_offsets V p fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i))}
  nonempty :=
    let p₀ : LawIdx → InfraPair X := fun i => Classical.choose (Φ i).nonempty
    ⟨_, p₀, fun i => Classical.choose_spec (Φ i).nonempty, rfl⟩

theorem universalInfraPrior_isUnitSum {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum) :
    (universalInfraPrior V Φ hU).IsUnitSum := by
  rintro _ ⟨p, hp, rfl⟩
  rw [← InfraPair.eval_const_one,
    eval_countableMixPair V p (summable_weighted_offsets V p fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i))
      BoundedMeasurable.one]
  have h1 : (fun i => kpWeight V i * (p i).eval (fun _ => 1)) = kpWeight V := by
    funext i
    rw [InfraPair.eval_const_one, hU i (p i) (hp i), mul_one]
  rw [h1, tsum_kpWeight_add_kraftSlack]

private theorem summable_kpWeight_mul_of_bound {ι : Type} [Primcodable ι] (V : PrefixMachine ι)
    {a : ι → ℝ} {B : ℝ} (ha : ∀ i, |a i| ≤ B) : Summable fun i => kpWeight V i * a i :=
  Summable.of_norm_bounded ((summable_kpWeight V).mul_right B) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kpWeight_nonneg V i)]
    exact mul_le_mul_of_nonneg_left (ha i) (kpWeight_nonneg V i)

theorem summable_kpWeight_mul_eval {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    Summable (fun i => kpWeight V i * (Φ i).eval f) := by
  obtain ⟨M, hM, h⟩ := hf.2
  apply summable_kpWeight_mul_of_bound V (B := M + 1)
  intro i
  have hpair (p : (Φ i).carrier) : |p.1.eval f| ≤ M + 1 :=
    (abs_add_le _ _).trans (add_le_add (p.1.abs_integral_le hM h)
      (by simpa [abs_of_nonneg p.1.b_nonneg] using (Φ i).offset_le_one_of_unitSum (hU i) p.2))
  obtain ⟨p⟩ := (Φ i).nonempty.to_subtype
  exact abs_le.2 ⟨le_ciInf fun q => (abs_le.1 (hpair q)).1,
    ((Φ i).eval_le_of_mem p.2 hf).trans (abs_le.1 (hpair p)).2⟩

theorem summable_kpWeight_mul_pair_eval {ι : Type} [Primcodable ι] {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine ι) (p : ι → InfraPair X) (hb : ∀ i, (p i).b ≤ 1)
    {f : X → ℝ} (hf : BoundedMeasurable f) : Summable fun i => kpWeight V i * (p i).eval f := by
  obtain ⟨_, M, hM, h⟩ := hf
  exact summable_kpWeight_mul_of_bound V fun i => (abs_add_le _ _).trans
    (add_le_add ((p i).abs_integral_le hM h) (by simpa [abs_of_nonneg (p i).b_nonneg] using hb i))

/-- **Exact Countable Mixture Evaluation**: because choice profiles vary independently across
`i : LawIdx`, the lower envelope of the countable sum equals the countable sum of lower envelopes:
`(universalInfraPrior V Φ hU).eval f = (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V`. -/
theorem eval_universalInfraPrior {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (universalInfraPrior V Φ hU).eval f =
      (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V := by
  have hsum_eval : Summable (fun i => kpWeight V i * (Φ i).eval f) :=
    summable_kpWeight_mul_eval V hU hf
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hex : ∀ i, ∃ p : InfraPair X, p ∈ (Φ i).carrier ∧ p.eval f < (Φ i).eval f + ε / 2 := by
      intro i
      obtain ⟨⟨p, hp⟩, hlt⟩ :=
        exists_lt_of_ciInf_lt (lt_add_of_pos_right ((Φ i).eval f) (half_pos hε))
      exact ⟨p, hp, hlt⟩
    choose p hp hp_lt using hex
    have hb_le : ∀ i, (p i).b ≤ 1 := fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i)
    have hsum_p := summable_kpWeight_mul_pair_eval V p hb_le hf
    have hmem : countableMixPair V p (summable_weighted_offsets V p hb_le) ∈
        (universalInfraPrior V Φ hU).carrier := ⟨p, hp, rfl⟩
    calc (universalInfraPrior V Φ hU).eval f
        ≤ (countableMixPair V p (summable_weighted_offsets V p hb_le)).eval f := (universalInfraPrior V Φ hU).eval_le_of_mem hmem hf
      _ = (∑' i, kpWeight V i * (p i).eval f) + kraftSlack V :=
          eval_countableMixPair V p (summable_weighted_offsets V p hb_le) hf
      _ ≤ (∑' i, (kpWeight V i * (Φ i).eval f + kpWeight V i * (ε / 2))) + kraftSlack V := by
          refine add_le_add_left (hsum_p.tsum_le_tsum (fun i => ?_)
            (hsum_eval.add ((summable_kpWeight V).mul_right (ε / 2)))) _
          nlinarith [hp_lt i, kpWeight_nonneg V i]
      _ = (∑' i, kpWeight V i * (Φ i).eval f) + (∑' i, kpWeight V i) * (ε / 2) + kraftSlack V := by
          rw [hsum_eval.tsum_add ((summable_kpWeight V).mul_right (ε / 2)), tsum_mul_right]
      _ < (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V + ε := by
          nlinarith [tsum_kpWeight_le_one V]
  · refine le_ciInf fun q => ?_
    obtain ⟨p, hp, hq⟩ := q.2
    have hb_le : ∀ i, (p i).b ≤ 1 := fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i)
    rw [hq, eval_countableMixPair V p (summable_weighted_offsets V p hb_le) hf]
    have hsum_p := summable_kpWeight_mul_pair_eval V p hb_le hf
    exact add_le_add_left
      (hsum_eval.tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left ((Φ i).eval_le_of_mem (hp i) hf) (kpWeight_nonneg V i))
        hsum_p) _

end UniversalInfraPrior

/-! ### Physical computation bridges (`Bridge → InfraMeasure`) -/

/-- A **physicalist computation bridge** (Kosoy & Appel 2021) specifying when a physical universe
state `w : PhysState` runs computation `G : Comp` on input `inp : Inp` with output `out : Out`,
together with measurability of logical consistency `{w | ∀ inp out, executes w G inp out → π inp = out}`. -/
structure Bridge (PhysState Comp Inp Out : Type*) [MeasurableSpace PhysState] where
  /-- Physical execution relation: `executes w G inp out` holds when world `w` physically realizes
  an instance of program `G` taking input `inp` to output `out`. -/
  executes : PhysState → Comp → Inp → Out → Prop
  /-- Measurability of the event that all physical executions of `G` in world `w` agree with `π`. -/
  measurable_consistent : ∀ (G : Comp) (π : Inp → Out),
    MeasurableSet {w : PhysState | ∀ inp out, executes w G inp out → π inp = out}

namespace Bridge

variable {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
  (B : Bridge PhysState Comp Inp Out)

/-- World `w` is logically consistent with `(G, π)` iff every physical execution of `G` in `w`
produces the output prescribed by `π`. -/
def Consistent (w : PhysState) (G : Comp) (π : Inp → Out) : Prop :=
  ∀ inp out, B.executes w G inp out → π inp = out

/-- Measurable event of worlds logically consistent with `(G, π)`. -/
def consistentSet (G : Comp) (π : Inp → Out) : Set PhysState :=
  {w | B.Consistent w G π}

theorem measurableSet_consistent (G : Comp) (π : Inp → Out) :
    MeasurableSet (B.consistentSet G π) :=
  B.measurable_consistent G π

open Classical in
/-- Updateless counterfactual bridge payoff: worlds consistent with `(G, π)` receive world utility
`u w`, whereas logically refuted worlds receive Nirvāṇa utility `1`. -/
noncomputable def payoff (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) (w : PhysState) : ℝ :=
  if w ∈ B.consistentSet G π then u w else 1

@[simp] theorem payoff_of_mem (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) {w : PhysState}
    (hw : w ∈ B.consistentSet G π) :
    B.payoff G π u w = u w := by
  simp [payoff, hw]

@[simp] theorem payoff_of_notMem (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) {w : PhysState}
    (hw : w ∉ B.consistentSet G π) :
    B.payoff G π u w = 1 := by
  simp [payoff, hw]

@[simp] theorem payoff_const_one (G : Comp) (π : Inp → Out) :
    B.payoff G π (fun _ => 1) = fun _ => 1 := by
  funext w
  by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]

theorem boundedMeasurable_payoff (G : Comp) (π : Inp → Out) {u : PhysState → ℝ}
    (hu : BoundedMeasurable u) :
    BoundedMeasurable (B.payoff G π u) := by
  obtain ⟨hmu, M, hM0, hb⟩ := hu
  have hC := B.measurableSet_consistent G π
  have heq : B.payoff G π u =
      (B.consistentSet G π).indicator u + (B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ) := by
    funext w
    by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]
  refine ⟨by rw [heq]; exact (hmu.indicator hC).add (measurable_const.indicator hC.compl),
    max M 1, le_max_of_le_right zero_le_one, fun w => ?_⟩
  by_cases hw : w ∈ B.consistentSet G π
  · simp [hw, (hb w).trans (le_max_left M 1)]
  · simp [hw, le_max_right M 1]

/-- Action of the bridge transform on a single `(m, b)` pair: restrict `m` to logically consistent
worlds `C` and shift the refuted world mass `m.real Cᶜ` into Nirvāṇa offset `b + m.real Cᶜ`. -/
noncomputable def transformPair (G : Comp) (π : Inp → Out) (p : InfraPair PhysState) :
    InfraPair PhysState :=
  let C := B.consistentSet G π
  have hsub : (p.m.restrict C) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.subset_univ C)).trans p.subprob
  { m := p.m.restrict C
    subprob := hsub
    b := p.b + p.m.real Cᶜ
    b_nonneg := add_nonneg p.b_nonneg measureReal_nonneg }

/-- **The Kosoy–Appel Bridge Transform (`Bridge → InfraMeasure`)**: maps a physical infra-measure
`H` and policy `(G, π)` to the counterfactual infra-measure `B.transform H G π`. -/
noncomputable def transform (H : InfraMeasure PhysState) (G : Comp) (π : Inp → Out) :
    InfraMeasure PhysState where
  carrier := B.transformPair G π '' H.carrier
  nonempty := H.nonempty.image _

theorem transformPair_unitSum (G : Comp) (π : Inp → Out) (p : InfraPair PhysState) :
    (B.transformPair G π p).m.real Set.univ + (B.transformPair G π p).b =
      p.m.real Set.univ + p.b := by
  unfold transformPair
  dsimp only
  have hC := B.measurableSet_consistent G π
  have hadd : p.m.real (B.consistentSet G π) + p.m.real (B.consistentSet G π)ᶜ =
      p.m.real Set.univ := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hC]
  have hrest : (p.m.restrict (B.consistentSet G π)).real Set.univ =
      p.m.real (B.consistentSet G π) := by
    simp [measureReal_def]
  rw [hrest]
  linarith

/-- **Unit-Sum Preservation**: the bridge transform preserves `m.real univ + b = 1` identically. -/
theorem transform_isUnitSum {H : InfraMeasure PhysState} (hU : H.IsUnitSum)
    (G : Comp) (π : Inp → Out) :
    (B.transform H G π).IsUnitSum := by
  rintro _ ⟨p, hp, rfl⟩
  rw [B.transformPair_unitSum, hU p hp]

theorem eval_transformPair_eq (G : Comp) (π : Inp → Out) (p : InfraPair PhysState)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transformPair G π p).eval u = p.eval (B.payoff G π u) := by
  have hC := B.measurableSet_consistent G π
  have heq : B.payoff G π u =
      fun w => (B.consistentSet G π).indicator u w +
        (B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ) w := by
    funext w
    by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]
  have hint1 : Integrable ((B.consistentSet G π).indicator u) p.m :=
    (hu.integrable p.m).indicator hC
  have hint2 : Integrable ((B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ)) p.m :=
    (integrable_const (1 : ℝ)).indicator hC.compl
  rw [transformPair, InfraPair.eval_mk, InfraPair.eval, heq, integral_add hint1 hint2,
    integral_indicator hC, integral_indicator_one hC.compl]
  ring

/-- **Fundamental Updateless Bridge Identity (`eval_transform_eq`)**: evaluating `u` under the
bridge-transformed infra-measure `B.transform H G π` equals evaluating the Nirvāṇa-clamped payoff
`B.payoff G π u` under `H`. -/
theorem eval_transform_eq (H : InfraMeasure PhysState) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform H G π).eval u = H.eval (B.payoff G π u) := by
  have hbu := B.boundedMeasurable_payoff G π hu
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p => ?_
    rw [← B.eval_transformPair_eq G π p.1 hu]
    exact (B.transform H G π).eval_le_of_mem ⟨p.1, p.2, rfl⟩ hu
  · refine le_ciInf fun q => ?_
    obtain ⟨p, hp, hq⟩ := q.2
    rw [← hq, B.eval_transformPair_eq G π p hu]
    exact H.eval_le_of_mem hp hbu

/-- **Nirvāṇa Invariance of the Bridge Transform**: constant utility `1` is fixed by both
`B.payoff` and `B.transform`. -/
theorem nirvana_invariant {H : InfraMeasure PhysState} (hU : H.IsUnitSum)
    (G : Comp) (π : Inp → Out) :
    B.payoff G π (fun _ => 1) = (fun _ => 1) ∧
    (B.transform H G π).eval (fun _ => 1) = 1 :=
  ⟨B.payoff_const_one G π,
   (B.transform H G π).eval_const_one_of_unitSum (B.transform_isUnitSum hU G π)⟩

end Bridge

/-! ### Headline Theorem 1: Zero Bridge-Complexity Penalty vs. Cartesian Locator Tax -/

section ZeroBridgeComplexityPenalty

variable {LawIdx : Type} [Primcodable LawIdx]
  {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]

/-- **Zero Bridge-Complexity Penalty (`dominance_without_locator_cost`)**:
For any `[0, 1]`-valued world utility `u`, prefix machine `V : PrefixMachine LawIdx`, and family of
unit-sum physical infra-hypotheses `Φ : LawIdx → InfraMeasure PhysState`, the universal infra-prior
`universalInfraPrior V Φ hU` dominates every candidate law `i_true` after `Bridge.transform` with weight
`(twoPowNeg (V.KP i_true)).toReal = 2^{-KP(i_true)}` — **paying zero bits to locate the agent inside
the world**, regardless of how many `2^L` physical subsystems `PhysState` contains! -/
theorem dominance_without_locator_cost
    (B : Bridge PhysState Comp Inp Out)
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraMeasure PhysState}
    (hU : ∀ i, (Φ i).IsUnitSum)
    (i_true : LawIdx) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ w, 0 ≤ u w) (hu1 : ∀ w, u w ≤ 1) :
    (twoPowNeg (V.KP i_true)).toReal * (B.transform (Φ i_true) G π).eval u ≤
      (B.transform (universalInfraPrior V Φ hU) G π).eval u := by
  have hu : BoundedMeasurable u := BoundedMeasurable.of_unitInterval hu_meas hu0 hu1
  have hpay_bm : BoundedMeasurable (B.payoff G π u) := B.boundedMeasurable_payoff G π hu
  have hpay_nonneg : ∀ i, 0 ≤ (Φ i).eval (B.payoff G π u) := by
    intro i
    have h0_le : (0 : ℝ) ≤ (Φ i).eval (fun _ => 0) :=
      le_ciInf fun p => by simp [p.1.b_nonneg]
    refine h0_le.trans ((Φ i).eval_mono BoundedMeasurable.zero hpay_bm fun w => ?_)
    by_cases hw : w ∈ B.consistentSet G π
    · simp [hw, hu0 w]
    · simp [hw]
  rw [B.eval_transform_eq (universalInfraPrior V Φ hU) G π hu,
    B.eval_transform_eq (Φ i_true) G π hu,
    eval_universalInfraPrior V hU hpay_bm]
  have hsum := summable_kpWeight_mul_eval V hU hpay_bm
  have hterm : kpWeight V i_true * (Φ i_true).eval (B.payoff G π u) ≤
      ∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u) :=
    hsum.le_tsum i_true fun i _ => mul_nonneg (kpWeight_nonneg V i) (hpay_nonneg i)
  have hslack := kraftSlack_nonneg V
  change kpWeight V i_true * (Φ i_true).eval (B.payoff G π u) ≤ _
  linarith

/-- **Exact Loss Decomposition Under `universalInfraPrior`**:
Because Nirvāṇa utility is `1`, Kraft slack cancels out of `1 - eval`, giving exact countable loss
decomposition `1 - eval_prior = ∑' i, 2^{-KP(i)} * (1 - eval_i)` and single-law regret bound. -/
theorem loss_bridgeTransform_universalInfraPrior
    (B : Bridge PhysState Comp Inp Out)
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraMeasure PhysState}
    (hU : ∀ i, (Φ i).IsUnitSum)
    (i_true : LawIdx) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ w, 0 ≤ u w) (hu1 : ∀ w, u w ≤ 1) :
    1 - (B.transform (universalInfraPrior V Φ hU) G π).eval u =
      ∑' i, (twoPowNeg (V.KP i)).toReal * (1 - (B.transform (Φ i) G π).eval u) ∧
    (twoPowNeg (V.KP i_true)).toReal * (1 - (B.transform (Φ i_true) G π).eval u) ≤
      1 - (B.transform (universalInfraPrior V Φ hU) G π).eval u := by
  have hu : BoundedMeasurable u := BoundedMeasurable.of_unitInterval hu_meas hu0 hu1
  have hpay_bm : BoundedMeasurable (B.payoff G π u) := B.boundedMeasurable_payoff G π hu
  have hsum_eval := summable_kpWeight_mul_eval V hU hpay_bm
  have hsum_loss : Summable (fun i => kpWeight V i * (1 - (B.transform (Φ i) G π).eval u)) := by
    refine ((summable_kpWeight V).sub hsum_eval).congr fun i => ?_
    rw [B.eval_transform_eq (Φ i) G π hu]
    ring
  have heq : 1 - (B.transform (universalInfraPrior V Φ hU) G π).eval u =
      ∑' i, kpWeight V i * (1 - (B.transform (Φ i) G π).eval u) := by
    calc 1 - (B.transform (universalInfraPrior V Φ hU) G π).eval u
        = ((∑' i, kpWeight V i) + kraftSlack V) -
            ((∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u)) + kraftSlack V) := by
          rw [B.eval_transform_eq (universalInfraPrior V Φ hU) G π hu,
            eval_universalInfraPrior V hU hpay_bm, tsum_kpWeight_add_kraftSlack V]
      _ = (∑' i, kpWeight V i) - ∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u) := by ring
      _ = ∑' i, (kpWeight V i - kpWeight V i * (Φ i).eval (B.payoff G π u)) :=
          ((summable_kpWeight V).tsum_sub hsum_eval).symm
      _ = ∑' i, kpWeight V i * (1 - (B.transform (Φ i) G π).eval u) := by
          refine tsum_congr fun i => ?_
          rw [B.eval_transform_eq (Φ i) G π hu]
          ring
  have hloss_nonneg : ∀ i, 0 ≤ 1 - (B.transform (Φ i) G π).eval u := by
    intro i
    rw [B.eval_transform_eq (Φ i) G π hu]
    have hle1 : (Φ i).eval (B.payoff G π u) ≤ 1 := by
      rw [← (Φ i).eval_const_one_of_unitSum (hU i)]
      refine (Φ i).eval_mono hpay_bm BoundedMeasurable.one fun w => ?_
      by_cases hw : w ∈ B.consistentSet G π
      · simp [hw, hu1 w]
      · simp [hw]
    linarith
  refine ⟨heq, ?_⟩
  change kpWeight V i_true * (1 - (B.transform (Φ i_true) G π).eval u) ≤ _
  rw [heq]
  exact hsum_loss.le_tsum i_true fun i _ =>
    mul_nonneg (kpWeight_nonneg V i) (hloss_nonneg i)

/-- **Contrast Theorem (`cartesian_locator_penalty_contrast`)**:
Any Cartesian hypothesis prior `V_cart : PrefixMachine (LawIdx × Fin (2 ^ L))` that must jointly
encode the physical law `i_true` AND an explicit observer/subsystem locator `loc ∈ Fin (2 ^ L)` is
forced by Kraft's inequality to assign weight `≤ 2^{-L}` to at least one physical location, whereas
`dominance_without_locator_cost` achieves `L`-independent weight `2^{-KP(i_true)}`. -/
theorem cartesian_locator_penalty_contrast
    (L : ℕ) (V_cart : PrefixMachine (LawIdx × Fin (2 ^ L))) (i_true : LawIdx) :
    ∃ loc : Fin (2 ^ L), (twoPowNeg (V_cart.KP (i_true, loc))).toReal ≤ (2⁻¹ : ℝ) ^ L := by
  by_contra h
  push Not at h
  have hsum_le : ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) ≤ 1 := by
    classical
    have himg : ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) =
        ∑ p ∈ Finset.univ.image (fun loc : Fin (2 ^ L) => (i_true, loc)), kpWeight V_cart p :=
      (Finset.sum_image fun _ _ _ _ heq => (Prod.mk.inj heq).2).symm
    rw [himg]
    exact ((summable_kpWeight V_cart).sum_le_tsum _
      (fun p _ => kpWeight_nonneg V_cart p)).trans (tsum_kpWeight_le_one V_cart)
  have hgt : 1 < ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) := by
    have hcard : (Finset.univ : Finset (Fin (2 ^ L))).Nonempty :=
      ⟨⟨0, Nat.two_pow_pos L⟩, Finset.mem_univ _⟩
    calc (1 : ℝ)
        = (2 : ℝ) ^ L * (2⁻¹ : ℝ) ^ L := by
          rw [← mul_pow]
          norm_num
      _ = ∑ _loc : Fin (2 ^ L), (2⁻¹ : ℝ) ^ L := by
          simp
      _ < ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) :=
          Finset.sum_lt_sum_of_nonempty hcard fun loc _ => h loc
  linarith

end ZeroBridgeComplexityPenalty

/-! ### Headline Theorem 2: Automatic Suppression of Multiplicity Pumping -/

section MultiplicityInvariance

/-- **Zero Copies = Zero Leverage (`zero_copies_zero_leverage`)**:
If `G` never executes on any world in `H` (so every world is vacuously consistent with every policy),
`B.transform H G π₁` and `B.transform H G π₂` assign identical expectations to every payoff `u`. -/
theorem zero_copies_zero_leverage {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
    (B : Bridge PhysState Comp Inp Out) (H : InfraMeasure PhysState) (G : Comp)
    (hnever : ∀ w inp out, ¬ B.executes w G inp out)
    (π₁ π₂ : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform H G π₁).eval u = (B.transform H G π₂).eval u := by
  rw [B.eval_transform_eq H G π₁ hu, B.eval_transform_eq H G π₂ hu]
  have h1 : ∀ π, B.payoff G π u = u := fun π => by
    funext w
    have hw : w ∈ B.consistentSet G π := fun inp out hex => absurd hex (hnever w inp out)
    simp [hw]
  rw [h1 π₁, h1 π₂]

/-- Canonical single-input causal world space `Bool × Out`: `(false, _)` means no copy of `G`
exists in the universe; `(true, out)` means `G` executes at `inp₀` with output `out`. -/
private def singleExecutionBridge (Inp Out : Type*) [MeasurableSpace Out] [MeasurableSingletonClass Out]
    (inp₀ : Inp) :
    Bridge (Bool × Out) Unit Inp Out where
  executes w _ inp out := w.1 = true ∧ inp = inp₀ ∧ w.2 = out
  measurable_consistent _ π := by
    have heq : {w : Bool × Out | ∀ inp out, (w.1 = true ∧ inp = inp₀ ∧ w.2 = out) → π inp = out} =
        (Prod.fst ⁻¹' ({false} : Set Bool)) ∪ (({true} : Set Bool) ×ˢ ({π inp₀} : Set Out)) := by
      ext ⟨b, o⟩
      cases b with
      | false =>
        simp
      | true =>
        simp only [Set.mem_ofPred_eq, true_and, Set.mem_union, Set.mem_preimage,
          Set.mem_singleton_iff, Bool.true_eq_false, Set.mem_prod, true_and, false_or]
        exact ⟨fun h => (h inp₀ o ⟨rfl, rfl⟩).symm, by rintro rfl _ _ ⟨rfl, rfl⟩; rfl⟩
    rw [heq]
    exact (measurable_fst (measurableSet_singleton false)).union
      ((measurableSet_singleton true).prod (measurableSet_singleton (π inp₀)))

/-- Replicate each execution on a finite set of identical copies. The support assumption
only concerns worlds in which an execution takes place. -/
def Bridge.withCopies {W G I A : Type*} [MeasurableSpace W] (B : Bridge W G I A)
    (copies : W → ℕ) (h : ∀ w g i a, B.executes w g i a → 0 < copies w) : Bridge W G I A where
  executes w g i a := ∃ _ : Fin (copies w), B.executes w g i a
  measurable_consistent g π := by
    convert B.measurable_consistent g π using 1
    ext w
    exact ⟨fun hc i a ha => hc i a ⟨⟨0, h w g i a ha⟩, ha⟩,
      fun hc i a ⟨_, ha⟩ => hc i a ha⟩

@[simp] theorem Bridge.withCopies_eq {W G I A : Type*} [MeasurableSpace W] (B : Bridge W G I A)
    (copies : W → ℕ) (h) : B.withCopies copies h = B := by
  cases B with
  | mk exec meas =>
    unfold withCopies
    congr 1
    funext w g i a
    exact propext ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨⟨0, h w g i a ha⟩, ha⟩⟩

/-- The existence flag enables a single deterministic computation on every one of its copies. -/
def causalExistenceBridge (Inp Out : Type*) [MeasurableSpace Out] [MeasurableSingletonClass Out]
    (inp₀ : Inp) (copies : Bool × Out → ℕ) (h : ∀ o, 0 < copies (true, o)) :
    Bridge (Bool × Out) Unit Inp Out :=
  (singleExecutionBridge Inp Out inp₀).withCopies copies fun ⟨b, o⟩ _ _ _ hex => by
    have hb : b = true := hex.1
    simpa [hb] using h o

theorem causalExistenceBridge_copies_eq {Inp Out : Type*} [MeasurableSpace Out]
    [MeasurableSingletonClass Out] (inp₀ : Inp) (c d : Bool × Out → ℕ) (hc hd) :
    causalExistenceBridge Inp Out inp₀ c hc = causalExistenceBridge Inp Out inp₀ d hd := by
  simp [causalExistenceBridge]

/-- Logical uncertainty ranges over all possible outputs when the agent exists. -/
noncomputable def causalExistenceInfra {Out : Type*} [MeasurableSpace Out] (absent : Out)
    (p : unitInterval) : InfraMeasure (Bool × Out) where
  carrier := Set.range fun o : Out =>
    InfraDist.mixPair p p.2.1 p.2.2 (InfraPair.dirac (true, o)) (InfraPair.dirac (false, absent))
  nonempty := ⟨_, absent, rfl⟩

theorem causalExistenceInfra_isUnitSum {Out : Type*} [MeasurableSpace Out] (absent : Out)
    (p : unitInterval) : (causalExistenceInfra absent p).IsUnitSum := by
  rintro _ ⟨o, rfl⟩
  rw [← InfraPair.eval_const_one, InfraDist.eval_mixPair _ _ _ _ _ BoundedMeasurable.one]
  simp

section CausalExistence

variable {Inp Out : Type*} [MeasurableSpace Out] [MeasurableSingletonClass Out]
  (i : Inp) (absent : Out) (p : unitInterval) (copies : Bool × Out → ℕ)
  (hc : ∀ o, 0 < copies (true, o)) {u : Bool × Out → ℝ} (hu : BoundedMeasurable u)
  (hmax : ∀ o, u (true, o) ≤ 1)

include hu hmax

/-- A consistent execution attains the lower envelope. Every refuted output receives utility one. -/
theorem causalExistence_eval (π : Inp → Out) :
    ((causalExistenceBridge Inp Out i copies hc).transform (causalExistenceInfra absent p) () π).eval u =
      (1 - (p : ℝ)) * u (false, absent) + p * u (true, π i) := by
  classical
  let B := singleExecutionBridge Inp Out i
  let H := causalExistenceInfra absent p
  simp only [causalExistenceBridge, Bridge.withCopies_eq]
  change (B.transform H () π).eval u = _
  rw [B.eval_transform_eq H () π hu]
  have hfalse : (false, absent) ∈ B.consistentSet () π := by rintro _ _ ⟨⟨⟩, _⟩
  have htrue (o : Out) : (true, o) ∈ B.consistentSet () π ↔ π i = o :=
    ⟨fun h => h i o ⟨rfl,rfl,rfl⟩, by rintro rfl _ _ ⟨_, rfl, rfl⟩; rfl⟩
  let point (o : Out) := InfraDist.mixPair p p.2.1 p.2.2
    (InfraPair.dirac (true, o)) (InfraPair.dirac (false, absent))
  have val (o : Out) : (point o).eval (B.payoff () π u) =
      (1 - (p : ℝ)) * u (false, absent) + p * (if π i = o then u (true, o) else 1) := by
    simp only [point, InfraDist.eval_mixPair _ _ _ _ _ (B.boundedMeasurable_payoff () π hu),
      InfraPair.eval_dirac, Bridge.payoff, hfalse, htrue, ite_true, add_comm]
  refine le_antisymm ((H.eval_le_of_mem (p := point (π i)) ⟨π i, rfl⟩
    (B.boundedMeasurable_payoff () π hu)).trans_eq (by simp [val])) ?_
  refine le_ciInf fun q => ?_
  obtain ⟨o, ho⟩ := q.2
  change point o = q.val at ho
  rw [← ho, val]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ p.2.1
  split_ifs with h
  · rw [h]
  · exact hmax _

/-- Policy leverage is the payoff difference on execution, weighted by the probability of existence. -/
theorem existence_weighted_leverage (π₁ π₂ : Inp → Out) :
    let B := causalExistenceBridge Inp Out i copies hc
    let H := causalExistenceInfra absent p
    (B.transform H () π₁).eval u - (B.transform H () π₂).eval u =
      p * (u (true, π₁ i) - u (true, π₂ i)) := by
  dsimp only
  rw [causalExistence_eval i absent p copies hc hu hmax, causalExistence_eval i absent p copies hc hu hmax]
  ring

end CausalExistence

/-- Any world `w_spam` realizing every output of `G` at `inp₀` is logically inconsistent with
every policy `π`. -/
theorem Bridge.notMem_consistentSet_of_exhaustive {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out) (π : Inp → Out) :
    w_spam ∉ B.consistentSet G π := by
  intro hcons
  obtain ⟨o₁, o₂, hne⟩ := exists_pair_ne Out
  have h1 : π inp₀ = o₁ := hcons inp₀ o₁ (hspam o₁)
  have h2 : π inp₀ = o₂ := hcons inp₀ o₂ (hspam o₂)
  exact hne (h1.symm.trans h2)

/-- Under the bridge transform, a Dirac world realizing every output of `G` at `inp₀` collapses to
Nirvāṇa expectation `1` for every bounded measurable utility `u`. -/
theorem Bridge.eval_transform_dirac_of_exhaustive {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out) (π : Inp → Out)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform (InfraDist.singleton (InfraPair.dirac w_spam)) G π).eval u = 1 := by
  have hnot_cons := B.notMem_consistentSet_of_exhaustive G inp₀ w_spam hspam π
  rw [B.eval_transform_eq _ G π hu, InfraDist.eval_singleton,
    ← B.eval_transformPair_eq G π (InfraPair.dirac w_spam) hu,
    Bridge.transformPair, InfraPair.eval_mk]
  have hC := B.measurableSet_consistent G π
  have hC0 : Measure.dirac w_spam (B.consistentSet G π) = 0 := by
    rw [Measure.dirac_apply' w_spam hC, Set.indicator_of_notMem hnot_cons]
  have hCc1 : (Measure.dirac w_spam).real (B.consistentSet G π)ᶜ = 1 := by
    rw [measureReal_def, Measure.dirac_apply' w_spam hC.compl,
      Set.indicator_of_mem hnot_cons, Pi.one_apply, ENNReal.toReal_one]
  have hrest0 : (Measure.dirac w_spam).restrict (B.consistentSet G π) = 0 :=
    Measure.restrict_eq_zero.2 hC0
  simp [hrest0, hCc1]

/-- Mixing any physical infra-hypothesis `H` with an exhaustive copy-pumped world `w_spam` shifts
every bridge-transformed expectation linearly toward Nirvāṇa `1` by `+ p_spam`. -/
theorem Bridge.eval_transform_pumped_eq {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out)
    (H : InfraMeasure PhysState) {p_spam : ℝ} (hp0 : 0 ≤ p_spam) (hp1 : p_spam ≤ 1)
    (π : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π).eval u =
      (1 - p_spam) * (B.transform H G π).eval u + p_spam := by
  let H_spam := InfraDist.singleton (InfraPair.dirac w_spam)
  have hbp := B.boundedMeasurable_payoff G π hu
  rw [B.eval_transform_eq _ G π hu,
    InfraDist.eval_mix H H_spam (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0) hbp,
    ← B.eval_transform_eq H G π hu,
    ← B.eval_transform_eq H_spam G π hu,
    B.eval_transform_dirac_of_exhaustive G inp₀ w_spam hspam π hu]
  ring

/-- Mixing `H` with an exhaustive copy-pumped world `w_spam` scales strategic policy differences by
`1 - p_spam` with zero distortion. -/
theorem pumping_zero_leverage {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out)
    (H : InfraMeasure PhysState) {p_spam : ℝ} (hp0 : 0 ≤ p_spam) (hp1 : p_spam ≤ 1)
    (π₁ π₂ : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₁).eval u -
      (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₂).eval u =
      (1 - p_spam) * ((B.transform H G π₁).eval u - (B.transform H G π₂).eval u) := by
  rw [B.eval_transform_pumped_eq G inp₀ w_spam hspam H hp0 hp1 π₁ hu,
    B.eval_transform_pumped_eq G inp₀ w_spam hspam H hp0 hp1 π₂ hu]
  ring

theorem integral_finset_sum_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : α → ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, c • Measure.dirac a) = ∑ a ∈ s, c.toReal * f a := by
  rw [← Measure.sum_coe_finset,
    integral_sum_dirac (x := Subtype.val) (c := fun _ : s => c) (fun _ => hc)]
  simpa [tsum_fintype] using Finset.sum_attach s (fun a => c.toReal * f a)

/-- Bridge for `N` independent noisy copies `(Fin N → Out)` running at `inp₀`. -/
def noisyCopiesBridge (N : ℕ) (Inp Out : Type*) [Fintype Out]
    [MeasurableSpace (Fin N → Out)] [MeasurableSingletonClass (Fin N → Out)] (inp₀ : Inp) :
    Bridge (Fin N → Out) Unit Inp Out where
  executes ω _ inp out := inp = inp₀ ∧ ∃ k : Fin N, ω k = out
  measurable_consistent _ _ := (Set.toFinite _).measurableSet

/-- Crisp uniform infra-hypothesis over `N` independent noisy copies `(Fin N → Out)`. -/
noncomputable def noisyCopiesInfra (N : ℕ) (Out : Type*) [Fintype Out] [Nonempty Out]
    [MeasurableSpace (Fin N → Out)] :
    InfraMeasure (Fin N → Out) :=
  let m := Measure.uniformOfFinset (Finset.univ : Finset (Fin N → Out))
  have hsub : m Set.univ ≤ 1 := by
    simp only [m, Measure.uniformOfFinset, sum_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_le_one _
  InfraDist.singleton
    { m := m
      subprob := hsub
      b := 0
      b_nonneg := le_rfl }

/-- **Exponential Leverage Decay of Stochastic Copy Spam (`stochastic_spam_leverage_decay`)**:
In a world running `N` independent uniformly noisy copies of `G` (`2 ≤ Fintype.card Out`), only the
single unanimous configuration `fun _ => π inp₀` (probability `|Out|^{-N}`) is logically consistent
with `π`. Consequently:
1. `(B.transform H () π).eval u = 1 - |Out|^{-N} * (1 - u (fun _ => π inp₀))`,
2. outcome-blind world utilities `u = const u₀` have **zero** policy leverage, and
3. for *any* `[0, 1]`-valued world utility `u`, policy leverage decays exponentially:
   `|(B.transform H () π₁).eval u - (B.transform H () π₂).eval u| ≤ (2⁻¹ : ℝ) ^ N`. -/
theorem stochastic_spam_leverage_decay (N : ℕ) {Inp Out : Type*} [Fintype Out] [Nonempty Out]
    [DecidableEq Out] [MeasurableSpace (Fin N → Out)] [DiscreteMeasurableSpace (Fin N → Out)]
    (hcard : 2 ≤ Fintype.card Out) (inp₀ : Inp)
    {u : (Fin N → Out) → ℝ} (hu0 : ∀ ω, 0 ≤ u ω) (hu1 : ∀ ω, u ω ≤ 1) :
    let B := noisyCopiesBridge N Inp Out inp₀
    let H := noisyCopiesInfra N Out
    (∀ π : Inp → Out,
      (B.transform H () π).eval u =
        1 - (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - u (fun _ => π inp₀))) ∧
    (∀ (u₀ : ℝ) (π₁ π₂ : Inp → Out),
      (B.transform H () π₁).eval (fun _ => u₀) = (B.transform H () π₂).eval (fun _ => u₀)) ∧
    (∀ π₁ π₂ : Inp → Out,
      |(B.transform H () π₁).eval u - (B.transform H () π₂).eval u| ≤ (2⁻¹ : ℝ) ^ N) := by
  intro B H
  have hcons_iff : ∀ (π : Inp → Out) (ω : Fin N → Out),
      ω ∈ B.consistentSet () π ↔ ω = fun _ => π inp₀ := by
    intro π ω
    constructor
    · intro h
      funext k
      exact (h inp₀ (ω k) ⟨rfl, k, rfl⟩).symm
    · rintro rfl inp out ⟨rfl, k, rfl⟩
      rfl
  have hc_ne_top : (Fintype.card (Fin N → Out) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hc_toReal : ((Fintype.card (Fin N → Out) : ℝ≥0∞)⁻¹).toReal =
      (Fintype.card Out : ℝ)⁻¹ ^ N := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, inv_pow]
  have heval_any : ∀ (f : (Fin N → Out) → ℝ) (π : Inp → Out),
      BoundedMeasurable f →
      (B.transform H () π).eval f =
        1 - (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - f (fun _ => π inp₀)) := by
    intro f π hf
    rw [B.eval_transform_eq H () π hf]
    rw [show H = noisyCopiesInfra N Out from rfl, noisyCopiesInfra, InfraDist.eval_singleton,
      InfraPair.eval_mk, Measure.uniformOfFinset, Finset.card_univ, add_zero,
      integral_finset_sum_dirac Finset.univ hc_ne_top, hc_toReal]
    have hsum_one : ∑ _ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_pow,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_pow]
    have hdiff : 1 - ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω =
        ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) := by
      calc 1 - ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω
          = (∑ _ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N) -
              ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω := by
            rw [hsum_one]
        _ = ∑ ω : Fin N → Out,
              ((Fintype.card Out : ℝ)⁻¹ ^ N - (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) :=
            Finset.sum_congr rfl fun ω _ => by ring
    have hsingle : ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) =
        (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - f (fun _ => π inp₀)) := by
      rw [Finset.sum_eq_single (fun _ => π inp₀)]
      · have hc : (fun _ : Fin N => π inp₀) ∈ B.consistentSet () π := (hcons_iff π _).2 rfl
        simp [hc]
      · intro ω _ hne
        have hnc : ω ∉ B.consistentSet () π := fun hm => hne ((hcons_iff π ω).1 hm)
        simp [hnc]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    linarith
  have hu : BoundedMeasurable u :=
    BoundedMeasurable.of_unitInterval
      (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _) hu0 hu1
  refine ⟨fun π => heval_any u π hu, fun u₀ π₁ π₂ => ?_, fun π₁ π₂ => ?_⟩
  · rw [heval_any _ π₁ (BoundedMeasurable.const u₀),
      heval_any _ π₂ (BoundedMeasurable.const u₀)]
  · rw [heval_any u π₁ hu, heval_any u π₂ hu]
    set c : ℝ := (Fintype.card Out : ℝ)⁻¹ ^ N
    have hc0 : 0 ≤ c := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) N
    have hc_le : c ≤ (2⁻¹ : ℝ) ^ N := by
      refine pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) ?_ N
      have h2 : (2 : ℝ) ≤ (Fintype.card Out : ℝ) := by exact_mod_cast hcard
      exact inv_anti₀ (by norm_num) h2
    have hdiff_abs : |(1 - c * (1 - u (fun _ => π₁ inp₀))) -
        (1 - c * (1 - u (fun _ => π₂ inp₀)))| ≤ c := by
      have ha0 := hu0 (fun _ => π₁ inp₀)
      have ha1 := hu1 (fun _ => π₁ inp₀)
      have hb0 := hu0 (fun _ => π₂ inp₀)
      have hb1 := hu1 (fun _ => π₂ inp₀)
      rw [abs_le]
      constructor <;> nlinarith
    exact hdiff_abs.trans hc_le

end MultiplicityInvariance

/-! ### Headline Theorem 3: `NewcombLike` Counterfactual (CDT) vs. Physicalist (`UDT`) Optimality -/

section NewcombLike

/-- A **Newcomb-like decision problem** normalized into `[0, 1]`:
* `boxB` is the opaque predictor box payoff (`$1M`), placed iff the predictor forecasts one-boxing
  (`pred = true`);
* `bonus` is the transparent two-boxing bonus (`$1K`), received iff the agent two-boxes
  (`act = false`), with `0 ≤ bonus < boxB` and `boxB + bonus ≤ 1`. -/
structure NewcombProblem where
  /-- Payoff of the predicted opaque box. -/
  boxB : ℝ
  /-- Payoff of taking the extra transparent box. -/
  bonus : ℝ
  /-- Nonnegativity of the two-boxing bonus. -/
  bonus_nonneg : 0 ≤ bonus
  /-- Predicting full opaque box strictly exceeds taking only the transparent bonus. -/
  bonus_lt_boxB : bonus < boxB
  /-- Normalization into `[0, 1]`. -/
  sum_le_one : boxB + bonus ≤ 1

/-- World payoff `N.payoff pred act` (`act = true` is one-boxing; `act = false` is two-boxing). -/
def NewcombProblem.payoff (N : NewcombProblem) (pred act : Bool) : ℝ :=
  (if pred then N.boxB else 0) + (if act then 0 else N.bonus)

theorem NewcombProblem.payoff_bounds (N : NewcombProblem) (pred act : Bool) :
    0 ≤ N.payoff pred act ∧ N.payoff pred act ≤ 1 := by
  have hbox0 : 0 ≤ N.boxB := le_trans N.bonus_nonneg N.bonus_lt_boxB.le
  cases pred <;> cases act <;> constructor <;>
    (simp only [NewcombProblem.payoff, Bool.false_eq_true, ite_true, ite_false];
     linarith [N.bonus_nonneg, N.sum_le_one, hbox0])

/-- Holding the predictor's state `pred` fixed, two-boxing strictly beats one-boxing whenever
`0 < N.bonus`. -/
theorem newcomb_cdt_oneBox_lt_twoBox (N : NewcombProblem) (pred : Bool) (hpos : 0 < N.bonus) :
    N.payoff pred true < N.payoff pred false := by
  cases pred <;> (simp [NewcombProblem.payoff]; linarith)

theorem newcomb_cdt_pointwise_twoBox (N : NewcombProblem) (pred : Bool) :
    N.payoff pred false - N.payoff pred true = N.bonus := by
  simp [NewcombProblem.payoff]

/-- Physicalist Newcomb bridge on `Bool × Bool`: world state `(pred, act)` runs `G` both inside the
predictor (output `pred`) and inside the agent (output `act`). -/
def newcombBridge : Bridge (Bool × Bool) Unit Unit Bool where
  executes w _ _ out := out = w.1 ∨ out = w.2
  measurable_consistent _ _ := (Set.toFinite _).measurableSet

/-- Physicalist Newcomb infra-measure: Knightian/logical uncertainty over `G`'s deterministic output
`g : Bool`, represented by the two crisp correlated diagonal worlds `(true, true)` and
`(false, false)`. -/
noncomputable def newcombInfraDist : InfraMeasure (Bool × Bool) where
  carrier := Set.range fun b : Bool => InfraPair.dirac (b, b)
  nonempty := Set.range_nonempty _

theorem newcombInfraDist_isUnitSum : newcombInfraDist.IsUnitSum := by
  rintro _ ⟨b, rfl⟩
  simp

private theorem mem_newcombBridge_consistentSet_diag (b : Bool) (π : Unit → Bool) :
    (b, b) ∈ newcombBridge.consistentSet () π ↔ π () = b := by
  constructor
  · intro h
    exact h () b (Or.inl rfl)
  · intro h inp out hout
    cases inp
    rcases hout with rfl | rfl <;> exact h

private theorem boundedMeasurable_newcombPayoff (N : NewcombProblem) :
    BoundedMeasurable (fun w : Bool × Bool => N.payoff w.1 w.2) :=
  BoundedMeasurable.of_unitInterval
    (fun _ _ => (Set.toFinite _).measurableSet)
    (fun w => (N.payoff_bounds w.1 w.2).1)
    (fun w => (N.payoff_bounds w.1 w.2).2)

/-- With an exact predictor the unique consistent diagonal world realizes the policy. -/
theorem newcomb_udt_eval (N : NewcombProblem) (π : Unit → Bool) :
    (newcombBridge.transform newcombInfraDist () π).eval (fun w => N.payoff w.1 w.2) =
      N.payoff (π ()) (π ()) := by
  let u : Bool × Bool → ℝ := fun w => N.payoff w.1 w.2
  have hu := boundedMeasurable_newcombPayoff N
  rw [newcombBridge.eval_transform_eq _ _ _ hu]
  refine le_antisymm ((newcombInfraDist.eval_le_of_mem (Set.mem_range_self (π ()))
    (newcombBridge.boundedMeasurable_payoff () π hu)).trans_eq ?_) ?_
  · rw [InfraPair.eval_dirac, Bridge.payoff_of_mem _ _ _ _ ((mem_newcombBridge_consistentSet_diag _ π).2 rfl)]
  · refine le_ciInf fun ⟨_, ⟨b, rfl⟩⟩ => ?_
    rw [InfraPair.eval_dirac]
    by_cases h : π () = b
    · rw [Bridge.payoff_of_mem _ _ _ _ ((mem_newcombBridge_consistentSet_diag _ π).2 h), h]
    · rw [Bridge.payoff_of_notMem _ _ _ _ (mt (mem_newcombBridge_consistentSet_diag _ π).1 h)]
      exact (N.payoff_bounds _ _).2

/-- One-boxing is strictly preferable to two-boxing under every exact-predictor problem. -/
theorem newcomb_udt_oneBox_optimal (N : NewcombProblem) (π : Unit → Bool) :
    (newcombBridge.transform newcombInfraDist () π).eval (fun w => N.payoff w.1 w.2) ≤
      (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval (fun w => N.payoff w.1 w.2) ∧
    ((newcombBridge.transform newcombInfraDist () π).eval (fun w => N.payoff w.1 w.2) =
      N.boxB ↔ π () = true) := by
  rw [newcomb_udt_eval, newcomb_udt_eval]
  cases π () <;> simp [NewcombProblem.payoff, N.bonus_lt_boxB.le, N.bonus_lt_boxB.ne]

end NewcombLike

/-! ### Cross-Module Unification: `SOA.Solomonoff.Bridge` & `MultiplicityPumping` vs. `Bridge.transform` -/

section AnthropicBridgeComparison

/-- Extract an updateless physical execution `Bridge` from the logical support `{o | b.sel w o ≠ 0}`
of an anthropic `SOA.Solomonoff.Bridge W O` (`SOA.Solomonoff.BridgeMixture`) paired with an observer
input–output relation `runs : W → O → Inp → Out → Prop`. -/
def Bridge.ofSolomonoffSupport {W O Inp Out : Type*} [MeasurableSpace W]
    (b : SOA.Solomonoff.Bridge W O)
    (runs : W → O → Inp → Out → Prop)
    (hmeas : ∀ π : Inp → Out,
      MeasurableSet {w : W | ∀ inp out, (∃ o, b.sel w o ≠ 0 ∧ runs w o inp out) → π inp = out}) :
    Bridge W Unit Inp Out where
  executes w _ inp out := ∃ o, b.sel w o ≠ 0 ∧ runs w o inp out
  measurable_consistent _ π := hmeas π

/-- **Multiplicity-Scaling Invariance (`ofSolomonoffSupport_scale_invariant`)**:
Whereas `SOA.Solomonoff.Bridge.post` size-biases world posteriors whenever observer weights `b.sel w o`
are rescaled by positive multiplicity factors `mult w o ≠ 0`, `Bridge.ofSolomonoffSupport` depends
exclusively on the logical support `{o | b.sel w o ≠ 0}` and is strictly invariant under arbitrary
positive multiplicity rescaling. -/
theorem ofSolomonoffSupport_scale_invariant {W O Inp Out : Type*} [MeasurableSpace W]
    (b : SOA.Solomonoff.Bridge W O)
    (mult : W → O → ℝ≥0∞) (hmult : ∀ w o, mult w o ≠ 0)
    (runs : W → O → Inp → Out → Prop)
    (hmeas : ∀ π : Inp → Out,
      MeasurableSet {w : W | ∀ inp out, (∃ o, b.sel w o ≠ 0 ∧ runs w o inp out) → π inp = out}) :
    let b_scaled : SOA.Solomonoff.Bridge W O := ⟨fun w o => mult w o * b.sel w o⟩
    have hmeas_scaled : ∀ π' : Inp → Out,
        MeasurableSet {w : W | ∀ inp out,
          (∃ o, b_scaled.sel w o ≠ 0 ∧ runs w o inp out) → π' inp = out} := by
      intro π'
      convert hmeas π' using 1
      ext w
      simp [b_scaled, hmult w]
    Bridge.ofSolomonoffSupport b_scaled runs hmeas_scaled = Bridge.ofSolomonoffSupport b runs hmeas := by
  intro b_scaled hmeas_scaled
  unfold Bridge.ofSolomonoffSupport
  congr 1
  funext w _ inp out
  simp [b_scaled, hmult w]

open SOA.Stream.Example (pumped X)

section Mariven

variable {Act : Type*} [MeasurableSpace Act] [MeasurableSingletonClass Act]

/-- A fixed action leaves the physical world distributed according to Mariven's prior. -/
private noncomputable def marivenAction (a : Act) : InfraPair ((Bool × Bool) × Act) where
  m := pumped.priorMeasure.prod (Measure.dirac a)
  subprob := by simp
  b := 0
  b_nonneg := le_rfl

/-- The stochastic world has a common prior across all Knightian action hypotheses. -/
noncomputable def marivenPumpedInfra (Act : Type*) [MeasurableSpace Act] [Nonempty Act] :
    InfraMeasure ((Bool × Bool) × Act) where
  carrier := Set.range (marivenAction (Act := Act))
  nonempty := Set.range_nonempty _

/-- All copies execute the action coordinate. Duplication depends only on the physical world. -/
def marivenCopyBridge (Act : Type*) [MeasurableSpace Act] [MeasurableSingletonClass Act]
    (k : ℕ) (hk : 0 < k) : Bridge ((Bool × Bool) × Act) Unit Unit Act :=
  let B : Bridge ((Bool × Bool) × Act) Unit Unit Act :=
    { executes := fun s _ _ out => out = s.2
      measurable_consistent := fun _ π => by
        convert measurable_snd (measurableSet_singleton (π ())) using 1
        ext s
        simp [Unique.forall_iff, eq_comm] }
  B.withCopies (fun s => if s.1.2 then k else 1) fun s _ _ _ _ => by split <;> positivity

@[simp] theorem marivenCopyBridge_consistent (k : ℕ) (hk : 0 < k) (π : Unit → Act) (s) :
    s ∈ (marivenCopyBridge Act k hk).consistentSet () π ↔ π () = s.2 := by
  simp [marivenCopyBridge, Bridge.consistentSet, Bridge.Consistent, Unique.forall_iff]

variable [Nonempty Act]

/-- The policy selects its own action hypothesis. The physical prior is unchanged for every
positive copy count, including when utility depends jointly on the world and the action. -/
theorem marivenPumpedInfra_eval (k : ℕ) (hk : 0 < k) (π : Unit → Act) (u : (Bool × Bool) × Act → ℝ)
    (hu : ∀ s, u s ≤ 1) :
    ((marivenCopyBridge Act k hk).transform (marivenPumpedInfra Act) () π).eval u =
      ∫ w, u (w, π ()) ∂pumped.priorMeasure := by
  classical
  let B := marivenCopyBridge Act k hk
  let C := B.consistentSet () π
  have hC := B.measurableSet_consistent () π
  let value := ∫ w, u (w, π ()) ∂pumped.priorMeasure
  have hv : value ≤ 1 := by
    have hi : Integrable (fun w : Bool × Bool => u (w, π ())) pumped.priorMeasure :=
      integrableOn_univ.mp (IntegrableOn.of_finite (Set.toFinite _))
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun w => hu (w, π ()))
  have evaluate (a : Act) : (B.transformPair () π (marivenAction a)).eval u =
      if π () = a then value else 1 := by
    let embed := fun w : Bool × Bool => (w, a)
    have he := measurableEmbedding_prod_mk_right (β := Bool × Bool) a
    change (∫ s, u s ∂((pumped.priorMeasure.prod (Measure.dirac a)).restrict C)) +
      (0 + (pumped.priorMeasure.prod (Measure.dirac a)).real Cᶜ) = _
    rw [Measure.prod_dirac, Measure.restrict_map he.measurable hC, he.integral_map,
      measureReal_def, Measure.map_apply he.measurable hC.compl]
    have pre : embed ⁻¹' C = {_w : Bool × Bool | π () = a} := by
      ext w
      exact marivenCopyBridge_consistent k hk π (w, a)
    change (∫ w, u (embed w) ∂(pumped.priorMeasure.restrict (embed ⁻¹' C))) +
      (0 + (pumped.priorMeasure (embed ⁻¹' Cᶜ)).toReal) = _
    rw [Set.preimage_compl, pre]
    by_cases ha : π () = a
    · subst a
      simp [embed, value]
    · simp [ha]
  apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩⟩
    rw [evaluate]
    split
    · exact le_rfl
    · exact hv
  · intro z hz
    refine ⟨⟨_, marivenAction (π ()), ⟨π (), rfl⟩, rfl⟩, ?_⟩
    change (B.transformPair () π (marivenAction (π ()))).eval u < z
    rwa [evaluate, ite_eq_left rfl]

/-- On the attractiveness event, SIA assigns the two-copy posterior `6/11`. The physicalist
evaluation equals the world prior `1/2` for every positive copy count and every policy. -/
theorem sia_pumping_vs_infra_immunity (k : ℕ) (hk : 0 < k) (π : Unit → Act) :
    pumped.priorMeasure.real X = 1 / 2 ∧
    (pumped.addressBridge.worldPosterior ()).real X = 6 / 11 ∧
    ((marivenCopyBridge Act k hk).transform (marivenPumpedInfra Act) () π).eval
      (fun s => X.indicator (1 : (Bool × Bool) → ℝ) s.1) = 1 / 2 := by
  refine ⟨SOA.Stream.Example.prior_real, SOA.Stream.Example.address_real, ?_⟩
  rw [marivenPumpedInfra_eval k hk π _ (fun s => by by_cases h : s.1 ∈ X <;> simp [h]),
    integral_indicator_one (Set.toFinite X).measurableSet]
  exact SOA.Stream.Example.prior_real

end Mariven

end AnthropicBridgeComparison

end SOA.Embedded

#print axioms SOA.Embedded.InfraDist.eval_mono
#print axioms SOA.Embedded.InfraDist.eval_concave
#print axioms SOA.Embedded.InfraDist.eval_add_const_of_isCrisp
#print axioms SOA.Embedded.InfraDist.eval_const_one_of_unitSum
#print axioms SOA.Embedded.InfraDist.nirvana_not_shift_equivariant
#print axioms SOA.Embedded.InfraDist.eval_eq_iInf_dualPenalty
#print axioms SOA.Embedded.InfraDist.dualPenalty_singleton_eq
#print axioms SOA.Embedded.InfraDist.dualPenalty_closed_epigraph
#print axioms SOA.Embedded.InfraDist.eval_mix
#print axioms SOA.Embedded.eval_universalInfraPrior
#print axioms SOA.Embedded.Bridge.transform_isUnitSum
#print axioms SOA.Embedded.Bridge.eval_transform_eq
#print axioms SOA.Embedded.Bridge.nirvana_invariant
#print axioms SOA.Embedded.dominance_without_locator_cost
#print axioms SOA.Embedded.loss_bridgeTransform_universalInfraPrior
#print axioms SOA.Embedded.cartesian_locator_penalty_contrast
#print axioms SOA.Embedded.zero_copies_zero_leverage
#print axioms SOA.Embedded.existence_weighted_leverage
#print axioms SOA.Embedded.pumping_zero_leverage
#print axioms SOA.Embedded.stochastic_spam_leverage_decay
#print axioms SOA.Embedded.newcomb_cdt_pointwise_twoBox
#print axioms SOA.Embedded.newcomb_udt_oneBox_optimal
#print axioms SOA.Embedded.ofSolomonoffSupport_scale_invariant
#print axioms SOA.Embedded.sia_pumping_vs_infra_immunity

#print axioms SOA.Embedded.InfraDist.dualPenalty_singleton_of_ne
#print axioms SOA.Embedded.causalExistence_eval
#print axioms SOA.Embedded.marivenPumpedInfra_eval
