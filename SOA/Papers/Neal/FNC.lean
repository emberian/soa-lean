import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

/-!
# Full non-indexical conditioning (Neal 2006)

Radford M. Neal, *Puzzles of Anthropic Reasoning Resolved Using Full Non-indexical
Conditioning*, arXiv:math/0608592 (2006), read at `source/neal/neal2006.txt`.

Neal's rule (§2.3): "you should condition on everything you know — your entire set of memories
[...] conditioning only on the fact that someone in the universe with your memories exists. I
refer to this procedure as 'Full Non-indexical Conditioning' (FNC)."

Memories carry fine random detail (§3.2: "On Monday, a fly on the wall may crawl upwards; on
Tuesday, it may crawl downwards. [...] Treating these and other differences as random, the
probability of Beauty having at some time the exact memories and experiences she has after
being woken this time is twice as great if the coin lands Tails than if the coin lands Heads,
since with Tails there are two chances for these experiences to occur rather than only one.
This computation assumes that the chance on any given day of Beauty experiencing exactly what
she finds herself experiencing is extremely small").

## The model

This file is self-contained: it has its own world and detail model and imports no other module
of the project.

* Worlds `W` with any measure `μ`; finitely many candidate observers `O`; `S w` is the set of
  observers who share my *coarse* history in world `w`.
* Every observer's fine detail is drawn independently from a probability law `ν` on `D`
  (`detailLaw μ ν = μ ⊗ ν^O`). What I remember of the detail is a measurable set `A ⊆ D`, the
  details compatible with my memories (`A = {x}` when I remember all of it). `ε = ν A` is the
  chance that a given observer has my memories.
* `someMatch S A`: somebody in `S w` has a detail in `A`. `fncPost μ ν S A E` is the conditional
  probability of the world event `E` given that event, a genuine conditional probability in
  `detailLaw μ ν`.

## Main results

* `pi_someMatch`, `fncJoint_eq`, `fncPost_eq_fncPostOf`: given the world, somebody matches with
  probability `matchProb ε n = 1 - (1 - ε)^n`, `n = |S w|`. `fncPostOf` is this closed form, for
  any world-dependent per-observer probability (Neal's `ε_A`, `ε_B`).
* Endpoints. `fncPostOf_one`, `fncPost_univ`: with no detail (`ε = 1`) FNC conditions on
  "somebody shares my coarse history". `fncPostOf_of_le_one`: if at most one observer can share
  my history, FNC is SIA by counting (`countPost`) at every `ε ∈ (0, 1]`.
* `tendsto_fncPostOf`: as the detail gets finer (`ε = t · e w`, `t → 0`), FNC tends to Neal's
  eq. (12) ("SSA+SIA"), `∫_E e·n / ∫ e·n` (`ssaSiaPost`), provided `0 < ∫ e·n < ∞`.
  `tendsto_fncPostOf_countPost` is the case `e = 1` (SIA); `tendsto_fncPostOf_pow` is
  "conditioning on more observations" (`ε = ε₀^m`, `m → ∞`).
* Sleeping Beauty (§3.2). `fncPostOf_beauty`, `fncPost_beauty`: `P(heads) = 1/(3 - ε)` exactly;
  `tendsto_fncPostOf_beauty`: `→ 1/3`; `fncPostOf_beauty_one`: `1/2` at `ε = 1`;
  `fncPostOf_beauty_ne_third`: never `1/3` at `ε > 0`.
* The Sailor's Child (§3.4). `fncPost_sailor`: `1/3` for every detail law; after reading the
  Guide, `fncPost_sailor_told`: `1/2`.
* Remembering more moves the credence one way. `fncPost_beauty_lt_of_lt`: if Beauty's memories
  `A'` are less probable than `A` then her FNC credence in heads is strictly smaller.
  `beauty_not_lawOfTotalProbability`: for memories `A` and any finite family of refinements
  `A' i` with `ν (A' i) < ν A`, no distribution over the refinements averages the refined
  credences back to the credence at `A`. The gap is at most `ν A / 4`
  (`inv_three_sub_sub_le`), so it vanishes in Neal's regime. `beauty_predictive_mass`,
  `one_lt_beauty_predictive_mass`: the FNC weights of the possible complete details sum to
  `3/2 - (1/2) Σ ν{x}² > 1`.

## Modelling caveats

* **Small `ε` is Neal's own assumption.** "FNC gives `1/3` for Beauty" is the limit `ε → 0`. The
  exact value is `1/(3 - ε)`. Neal says so (quoted above), and in §2.3: "Provided that
  `ε_A |C|_A` and `ε_B |C|_B` are both close to zero (as they will be if the universe is not
  excessively huge), the same result will be obtained by applying FNC". `tendsto_fncPostOf`
  assumes the same: `∫ e·n` finite and nonzero.
* **The law-of-total-probability result.** An earlier version compared Beauty's credence after
  a detail `x` with her credence on the coarse history alone (`A = univ`, value `1/2`). That
  coarse state is not an FNC credence of any Beauty who has detailed memories: FNC says to
  condition on all of them. `beauty_not_lawOfTotalProbability` is stated for an arbitrary
  memory set `A` and its refinements, so both sides are FNC credences of the same model; the
  coarse comparison is the instance `A = univ` (`fncPost_beauty_lt_half`), and it should be read
  with this caveat. Each FNC posterior is a conditional probability; the events "somebody has a
  detail in `A' i`" overlap in the tails world, so they do not partition "somebody has a detail
  in `A`". No law of probability fails inside `detailLaw`: what fails is reflection, i.e. the
  law of total probability over *my* mutually exclusive histories (Armstrong's desideratum 3).
* **The size of that failure is `O(ε)`.** The credences at `ε' ≤ ε` differ by at most `ε / 4`
  (`inv_three_sub_sub_le`). Under Neal's assumption that `ε` is extremely small the failure
  is negligible; it is a feature of coarse memories.
* **Memories of probability zero.** If `ν A' = 0` the FNC posterior is `0 / 0`, which is `0`
  here (`fncPost_beauty_of_measure_eq_zero`). `fncPost_beauty_lt_of_lt` and
  `beauty_not_lawOfTotalProbability` cover that case, and there the strict inequality comes
  from this convention, not from a credence.
* The observers' details are independent of each other and of the world. Infinite populations
  (Neal §6, §7.2) are in `SOA.Papers.Neal.Infinite`.

## Comparison with bridge formulations

The endpoint values of FNC—the `ε = 1` limit (`fncPostOf_one`), the `ε → 0` counting limit
(`tendsto_fncPostOf_countPost`), and the single-observer specialisation (`fncPostOf_of_le_one`)
—are proved directly in the population model without committing to a separate content-addressed
bridge family.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Papers.Neal.FNC

variable {W O D : Type*}

/-! ## The match probability -/

/-- The probability that at least one of `n` observers, each matching independently with
probability `p`, matches: `1 - (1 - p)^n`. -/
noncomputable def matchProb (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := 1 - (1 - p) ^ n

theorem pow_add_mul_geom {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n + p * ∑ k ∈ range n, (1 - p) ^ k = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 - p + p = 1 := tsub_add_cancel_of_le hp
    calc (1 - p) ^ (n + 1) + p * ∑ k ∈ range (n + 1), (1 - p) ^ k
        = (1 - p) ^ n * (1 - p + p) + p * ∑ k ∈ range n, (1 - p) ^ k := by
          rw [sum_range_succ]; ring
      _ = 1 := by rw [h1, mul_one, ih]

/-- `1 - (1 - p)^n = p · Σ_{k<n} (1 - p)^k`. -/
theorem matchProb_eq_mul {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    matchProb p n = p * ∑ k ∈ range n, (1 - p) ^ k :=
  ENNReal.sub_eq_of_eq_add (ENNReal.pow_ne_top (by simp))
    (by rw [add_comm, pow_add_mul_geom hp])

@[simp] theorem matchProb_zero_right (p : ℝ≥0∞) : matchProb p 0 = 0 := by simp [matchProb]

theorem matchProb_one_right {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 1 = p := by
  rw [matchProb_eq_mul hp]; simp

theorem matchProb_one_left (n : ℕ) : matchProb 1 n = if n = 0 then 0 else 1 := by
  rcases n with _ | n <;> simp [matchProb]

/-- Two observers: `1 - (1 - p)² = p (2 - p)`, written without subtraction of `p` from `2`. -/
theorem matchProb_two {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 2 = p * (1 + (1 - p)) := by
  rw [matchProb_eq_mul hp]
  simp [sum_range_succ]

/-! ## Neal's model: fine-grained random detail -/

theorem measurableSet_coord [MeasurableSpace D] (o : O) {A : Set D} (hA : MeasurableSet A) :
    MeasurableSet {d : O → D | d o ∈ A} :=
  (measurable_pi_apply (X := fun _ : O => D) o) hA

/-- **The chance that somebody among `S` has memories in `A`**, when every observer's detail is
drawn independently from `ν`: `1 - (1 - ν A)^{|S|}`. -/
theorem pi_someMatch [Fintype O] [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    (S : Finset O) {A : Set D} (hA : MeasurableSet A) :
    Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o ∈ A} = matchProb (ν A) S.card := by
  classical
  have hm : MeasurableSet {d : O → D | ∃ o ∈ S, d o ∈ A} := by
    have : {d : O → D | ∃ o ∈ S, d o ∈ A} = ⋃ o ∈ S, {d | d o ∈ A} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun o _ => measurableSet_coord o hA
  have hc : {d : O → D | ∃ o ∈ S, d o ∈ A}ᶜ =
      Set.univ.pi fun o => if o ∈ S then (Aᶜ : Set D) else Set.univ := by
    ext d
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_pi,
      Set.mem_univ, true_implies]
    refine ⟨fun h o => ?_, fun h o ho => ?_⟩
    · split_ifs with ho
      · exact h o ho
      · exact Set.mem_univ _
    · simpa [ho] using h o
  have hpi : Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o ∈ A}ᶜ = (1 - ν A) ^ S.card := by
    rw [hc, Measure.pi_pi]
    simp only [apply_ite (ν ·), measure_univ, prob_compl_eq_one_sub hA]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [matchProb, ← hpi, prob_compl_eq_one_sub hm, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    prob_le_one]

/-- Neal's non-indexical event: somebody, among the observers `S w` who share my coarse history
in world `w`, has a detailed experience compatible with my memories `A`. -/
def someMatch (S : W → Finset O) (A : Set D) : Set (W × (O → D)) :=
  {p | ∃ o ∈ S p.1, p.2 o ∈ A}

theorem measurableSet_someMatch [MeasurableSpace W] [Countable O] [MeasurableSpace D]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) : MeasurableSet (someMatch S A) := by
  have : someMatch S A = ⋃ o, {w | o ∈ S w} ×ˢ {d : O → D | d o ∈ A} := by
    ext; simp [someMatch]
  rw [this]
  exact MeasurableSet.iUnion fun o => (hS o).prod (measurableSet_coord o hA)

/-- The joint law of the world and of everyone's detail: `μ` for the world, independent
detail `ν` for every candidate observer. -/
noncomputable def detailLaw [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) : Measure (W × (O → D)) :=
  μ.prod (Measure.pi fun _ : O => ν)

/-- `P(world ∈ E ∧ somebody has memories in A)`. -/
noncomputable def fncJoint [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (A : Set D) (E : Set W) : ℝ≥0∞ :=
  detailLaw (O := O) μ ν (E ×ˢ Set.univ ∩ someMatch S A)

/-- **Full non-indexical conditioning** (Neal 2006, §2.3): `P(world ∈ E | somebody in the
world has my memories)`, the memories being my coarse history (shared by the observers `S w`)
together with a fine detail in `A`. -/
noncomputable def fncPost [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (A : Set D) (E : Set W) : ℝ≥0∞ :=
  fncJoint μ ν S A E / fncJoint μ ν S A Set.univ

/-- The FNC weight of the world, closed form: `∫⁻_E 1 - (1 - ν A)^{|S w|}`. -/
theorem fncJoint_eq [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) {E : Set W} (hE : MeasurableSet E) :
    fncJoint μ ν S A E = ∫⁻ w in E, matchProb (ν A) (S w).card ∂μ := by
  rw [fncJoint, detailLaw, Measure.prod_apply ((hE.prod MeasurableSet.univ).inter
    (measurableSet_someMatch hS hA)), ← lintegral_indicator hE]
  congr 1
  ext w
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw, ← pi_someMatch ν (S w) hA]
    congr 1
    ext d
    simp [someMatch, hw]
  · rw [Set.indicator_of_notMem hw]
    convert measure_empty (μ := Measure.pi fun _ : O => ν)
    ext d
    simp [hw]

/-- The FNC posterior in closed form, for any per-observer match probability `p w` (which may
depend on the world, as Neal's `ε_A`, `ε_B` do) and any count `n w` of observers sharing my
coarse history: worlds are weighted by `1 - (1 - p w)^{n w}`. -/
noncomputable def fncPostOf [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (p : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProb (p w) (n w) ∂μ) / ∫⁻ w, matchProb (p w) (n w) ∂μ

/-- The FNC posterior of the detail model is the closed form with `p = ν A`, `n = |S w|`. -/
theorem fncPost_eq_fncPostOf [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) {E : Set W} (hE : MeasurableSet E) :
    fncPost μ ν S A E = fncPostOf μ (fun w => (S w).card) (fun _ => ν A) E := by
  rw [fncPost, fncJoint_eq μ ν hS hA hE, fncJoint_eq μ ν hS hA MeasurableSet.univ,
    Measure.restrict_univ, fncPostOf]

/-! ## The two endpoints: `ε = 1` is existential, small `ε` is SSA+SIA -/

/-- Neal's eq. (12) (his "SSA+SIA"): weight world `w` by `e w · n w`, the relative chance
`e w` that a given observer has my memories times the number `n w` who might. With `e = 1` it
is SIA by counting (`countPost`). -/
noncomputable def ssaSiaPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (e : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, e w * n w ∂μ) / ∫⁻ w, e w * n w ∂μ

/-- SIA by counting: weight each world by the number of observers who share my history. -/
noncomputable def countPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, (n w : ℝ≥0∞) ∂μ) / ∫⁻ w, (n w : ℝ≥0∞) ∂μ

theorem ssaSiaPost_one [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ssaSiaPost μ n (fun _ => 1) E = countPost μ n E := by
  simp only [ssaSiaPost, one_mul, countPost]

/-- **Without detail randomness (`p = 1`) FNC is existential conditioning**: a world counts
once if anybody shares my history, however many do. -/
theorem fncPostOf_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (E : Set W) :
    fncPostOf μ n (fun _ => 1) E = μ (E ∩ {w | n w ≠ 0}) / μ {w | n w ≠ 0} := by
  have hs : MeasurableSet {w | n w ≠ 0} := hn (measurableSet_singleton 0).compl
  have h : (fun w => matchProb 1 (n w)) = {w | n w ≠ 0}.indicator 1 := by
    ext w; by_cases hw : n w = 0 <;> simp [matchProb_one_left, hw]
  rw [fncPostOf, h, lintegral_indicator_one hs, lintegral_indicator_one hs,
    Measure.restrict_apply hs, Set.inter_comm]

/-- **FNC on the coarse history alone** (`A = univ`: no detail remembered) is the conditional
probability given "somebody shares my coarse history". -/
theorem fncPost_univ [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {E : Set W}
    (hE : MeasurableSet E) :
    fncPost μ ν S Set.univ E = μ (E ∩ {w | (S w).Nonempty}) / μ {w | (S w).Nonempty} := by
  classical
  have hn : Measurable fun w => (S w).card := by
    have : (fun w => (S w).card) = fun w => ∑ o, if o ∈ S w then 1 else 0 := by
      ext w; simp
    rw [this]
    exact Finset.measurable_sum _ fun o _ =>
      Measurable.ite (hS o) measurable_const measurable_const
  rw [fncPost_eq_fncPostOf μ ν hS MeasurableSet.univ hE, measure_univ, fncPostOf_one μ hn]
  simp only [ne_eq, Finset.card_eq_zero, ← Finset.nonempty_iff_ne_empty]

/-- **If at most one observer can share my history, FNC is SIA for every `ε > 0`**: the
detail probability cancels exactly. -/
theorem fncPostOf_of_le_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn1 : ∀ w, n w ≤ 1)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) (E : Set W) :
    fncPostOf μ n (fun _ => ε) E = countPost μ n E := by
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have h : ∀ w, matchProb ε (n w) = ε * n w := fun w => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn1 w) with h | h <;>
      simp [h, matchProb_one_right hε1]
  simp only [fncPostOf, h, lintegral_const_mul' _ _ hεt, countPost]
  exact ENNReal.mul_div_mul_left _ _ hε0 hεt

/-! ## Convergence to SSA+SIA and to SIA -/

/-- The detail-normalised FNC weight: `matchProb (t·e) n = t · fncDensity t e n`. -/
noncomputable def fncDensity (t e : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  e * ∑ k ∈ range n, (1 - t * e) ^ k

theorem matchProb_mul_eq {t e : ℝ≥0∞} (h : t * e ≤ 1) (n : ℕ) :
    matchProb (t * e) n = t * fncDensity t e n := by
  rw [matchProb_eq_mul h, fncDensity, mul_assoc]

theorem fncDensity_le (t e : ℝ≥0∞) (n : ℕ) : fncDensity t e n ≤ e * n := by
  rw [fncDensity]
  gcongr
  calc ∑ k ∈ range n, (1 - t * e) ^ k ≤ ∑ _k ∈ range n, (1 : ℝ≥0∞) :=
        sum_le_sum fun k _ => pow_le_one₀ zero_le tsub_le_self
    _ = n := by simp

theorem measurable_fncDensity [MeasurableSpace W] (t : ℝ≥0∞) {e : W → ℝ≥0∞} (he : Measurable e)
    {n : W → ℕ} (hn : Measurable n) : Measurable fun w => fncDensity t (e w) (n w) := by
  have hF : Measurable fun q : ℝ≥0∞ × ℕ => fncDensity t q.1 q.2 :=
    measurable_from_prod_countable_left fun m => by
      simp only [fncDensity]
      exact measurable_id.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const k))
  exact hF.comp (he.prodMk hn)

theorem tendsto_fncDensity {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0))
    {e : ℝ≥0∞} (he : e ≠ ∞) (n : ℕ) :
    Tendsto (fun i => fncDensity (t i) e n) l (𝓝 (e * n)) := by
  have h1 : Tendsto (fun i => 1 - t i * e) l (𝓝 1) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.mul_const ht (Or.inr he))
      (Or.inl ENNReal.one_ne_top) (a := 1)
    simpa using this
  have h2 : Tendsto (fun i => ∑ k ∈ range n, (1 - t i * e) ^ k) l (𝓝 n) := by
    have := tendsto_finsetSum (range n) fun k _ => ENNReal.Tendsto.pow (n := k) h1
    simpa using this
  exact ENNReal.Tendsto.const_mul h2 (Or.inr he)

/-- **FNC tends to Neal's SSA+SIA formula (12)** as the chance of a detailed match goes to
zero. The per-observer match probability in world `w` is `t · e w`: `e w ≤ 1` is the relative
rarity of my memories in world `w` (Neal's `ε_A`, `ε_B` up to a common factor), `t → 0` is
"more detail". The hypotheses: the expected number of would-be matches `∫ e·n` is finite and
nonzero (Neal: "the universe is not excessively huge"). The limit is taken along any
countably generated filter on which `t → 0` with `t ≠ 0` eventually (`ε → 0⁺`, or `ε₀^m` as
`m → ∞`, see `tendsto_fncPostOf_pow`). -/
theorem tendsto_fncPostOf [MeasurableSpace W] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) {n : W → ℕ} (hn : Measurable n) {e : W → ℝ≥0∞} (he : Measurable e)
    (he1 : ∀ w, e w ≤ 1) (hfin : ∫⁻ w, e w * n w ∂μ ≠ ∞) (hpos : ∫⁻ w, e w * n w ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun w => t i * e w) E) l (𝓝 (ssaSiaPost μ n e E)) := by
  have hev : ∀ᶠ i in l, t i ≤ 1 := ht.eventually (ge_mem_nhds zero_lt_one)
  have heq : ∀ᶠ i in l, (∫⁻ w in E, fncDensity (t i) (e w) (n w) ∂μ) /
      ∫⁻ w, fncDensity (t i) (e w) (n w) ∂μ = fncPostOf μ n (fun w => t i * e w) E := by
    filter_upwards [hev, ht0] with i hi1 hi0
    have hit : t i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hi1
    have hm : ∀ w, matchProb (t i * e w) (n w) = t i * fncDensity (t i) (e w) (n w) :=
      fun w => matchProb_mul_eq (mul_le_one' hi1 (he1 w)) _
    simp only [fncPostOf, hm, lintegral_const_mul' _ _ hit]
    exact (ENNReal.mul_div_mul_left _ _ hi0 hit).symm
  refine Tendsto.congr' heq ?_
  have hmeas : ∀ i, Measurable fun w => fncDensity (t i) (e w) (n w) :=
    fun i => measurable_fncDensity _ he hn
  have hbound : ∀ i, ∀ w, fncDensity (t i) (e w) (n w) ≤ e w * n w :=
    fun i w => fncDensity_le _ _ _
  have hlim : ∀ w, Tendsto (fun i => fncDensity (t i) (e w) (n w)) l (𝓝 (e w * n w)) :=
    fun w => tendsto_fncDensity ht (ne_top_of_le_ne_top ENNReal.one_ne_top (he1 w)) _
  have hnum : Tendsto (fun i => ∫⁻ w in E, fncDensity (t i) (e w) (n w) ∂μ) l
      (𝓝 (∫⁻ w in E, e w * n w ∂μ)) :=
    tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall hmeas)
      (.of_forall fun i => .of_forall (hbound i))
      (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)) (.of_forall hlim)
  have hden : Tendsto (fun i => ∫⁻ w, fncDensity (t i) (e w) (n w) ∂μ) l
      (𝓝 (∫⁻ w, e w * n w ∂μ)) :=
    tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall hmeas)
      (.of_forall fun i => .of_forall (hbound i)) hfin (.of_forall hlim)
  exact ENNReal.Tendsto.div hnum (Or.inr hpos) hden (Or.inl hfin)

/-- **FNC tends to SIA** (constant detail probability `ε → 0`), for finite nonzero expected
population. -/
theorem tendsto_fncPostOf_countPost [MeasurableSpace W] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 (countPost μ n E)) := by
  have := tendsto_fncPostOf μ hn measurable_const (fun _ => le_rfl) (by simpa using hfin)
    (by simpa using hpos) ht ht0 E
  simpa [ssaSiaPost_one] using this

/-- **Conditioning on more observations converges to SIA.** If each further independent
detailed observation matches a given observer with probability `ε₀ ∈ (0, 1)`, then after `m`
of them the match probability is `ε₀^m`, and the FNC posterior tends to SIA as `m → ∞`. -/
theorem tendsto_fncPostOf_pow [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0) {ε₀ : ℝ≥0∞}
    (h0 : ε₀ ≠ 0) (h1 : ε₀ < 1) (E : Set W) :
    Tendsto (fun m : ℕ => fncPostOf μ n (fun _ => ε₀ ^ m) E) atTop (𝓝 (countPost μ n E)) :=
  tendsto_fncPostOf_countPost μ hn hfin hpos (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
    (.of_forall fun _ => pow_ne_zero _ h0) E

/-! ## Finite world spaces -/

/-- The uniform law on a finite world space. -/
noncomputable def uniform (V : Type*) [Fintype V] [MeasurableSpace V] : Measure V :=
  (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count

theorem uniform_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (w : V) : uniform V {w} = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  simp [uniform]

instance isProbabilityMeasure_uniform {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] :
    IsProbabilityMeasure (uniform V) :=
  ⟨by simp [uniform, Measure.count_univ, ENNReal.inv_mul_cancel]⟩

/-- On a finite world space, integrals over an event are finite sums. -/
theorem lintegral_restrict_fintype {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) (S : Set V) (g : V → ℝ≥0∞) :
    ∫⁻ w in S, g w ∂μ = ∑ w, S.indicator g w * μ {w} := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.restrict_apply (measurableSet_singleton w)]
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_mem hw, Set.singleton_inter_of_mem hw]
  · rw [Set.indicator_of_notMem hw, Set.singleton_inter_of_notMem hw, measure_empty, zero_mul,
      mul_zero]

/-! ## Sleeping Beauty (Neal 2006, §3.2) -/

section Beauty

/-- On the two-world space with the uniform prior, the posterior on `true` is
`m_true / (m_true + m_false)`. -/
theorem fncPostOf_bool (n : Bool → ℕ) (p : Bool → ℝ≥0∞) :
    fncPostOf (uniform Bool) n p {true} =
      matchProb (p true) (n true) / (matchProb (p true) (n true) + matchProb (p false) (n false))
    := by
  rw [fncPostOf, lintegral_singleton, lintegral_fintype, Fintype.sum_bool,
    uniform_singleton, uniform_singleton, Fintype.card_bool, ← add_mul]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
    (ENNReal.inv_ne_top.mpr (by norm_num))

theorem countPost_bool (n : Bool → ℕ) :
    countPost (uniform Bool) n {true} = (n true : ℝ≥0∞) / (n true + n false) := by
  rw [countPost, lintegral_singleton, lintegral_fintype, Fintype.sum_bool,
    uniform_singleton, uniform_singleton, Fintype.card_bool, ← add_mul]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
    (ENNReal.inv_ne_top.mpr (by norm_num))

/-- Beauty's awakenings that share her coarse history (`true` = heads): Monday (`0`) only if
heads, Monday and Tuesday if tails. -/
def awake : Bool → Finset (Fin 2)
  | true => {0}
  | false => Finset.univ

theorem card_awake_true : (awake true).card = 1 := rfl
theorem card_awake_false : (awake false).card = 2 := rfl

theorem three_sub_eq {ε : ℝ≥0∞} (h : ε ≤ 1) : 3 - ε = 1 + (1 + (1 - ε)) := by
  refine ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top h) ?_
  rw [add_assoc, add_assoc, tsub_add_cancel_of_le h]; norm_num

/-- **Sleeping Beauty under FNC, exactly**: if each awakening independently has probability
`ε` of producing the detailed experience Beauty now remembers, `P(heads) = 1/(3 - ε)`. -/
theorem fncPostOf_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} = (3 - ε)⁻¹ := by
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  rw [fncPostOf_bool, card_awake_true, card_awake_false, matchProb_one_right h1,
    matchProb_two h1, three_sub_eq h1]
  calc ε / (ε + ε * (1 + (1 - ε))) = (ε * 1) / (ε * (1 + (1 + (1 - ε)))) := by ring_nf
    _ = (1 + (1 + (1 - ε)))⁻¹ := by rw [ENNReal.mul_div_mul_left _ _ h0 hεt, one_div]

/-- The same in Neal's detail model: Beauty's detail is drawn from any law `ν`, and she
conditions on "some awakening has a detail compatible with my memories `A`". -/
theorem fncPost_beauty {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform Bool) ν awake A {true} = (3 - ν A)⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) hA
    (measurableSet_singleton _), fncPostOf_beauty h0 prob_le_one]

/-- With memories of probability zero the FNC posterior is `0 / 0`, which is `0` here. -/
theorem fncPost_beauty_of_measure_eq_zero {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {A : Set D} (hA : MeasurableSet A) (h0 : ν A = 0) :
    fncPost (uniform Bool) ν awake A {true} = 0 := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) hA
    (measurableSet_singleton _), fncPostOf_bool, h0]
  simp [matchProb]

/-- **`P(heads) → 1/3`** as the detail becomes fine (`ε → 0⁺`), via the general limit theorem. -/
theorem tendsto_fncPostOf_beauty :
    Tendsto (fun ε => fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε)
      {true}) (𝓝[>] 0) (𝓝 3⁻¹) := by
  have hcp : countPost (uniform Bool) (fun w => (awake w).card) {true} = 3⁻¹ := by
    rw [countPost_bool, card_awake_true, card_awake_false]; norm_num
  have hint : ∫⁻ w, ((awake w).card : ℝ≥0∞) ∂uniform Bool = 3 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, ← add_mul]; norm_num
  rw [← hcp]
  refine tendsto_fncPostOf_countPost _ (measurable_of_countable _)
    (by rw [hint]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp))
    (by rw [hint]; simp) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ _
  filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε

/-- **Identical experiences (`ε = 1`) give the halfer answer**: FNC without fine detail is
existential conditioning, and somebody is awake whatever the coin. -/
theorem fncPostOf_beauty_one :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => 1) {true} = 2⁻¹ := by
  rw [fncPostOf_bool, card_awake_true, card_awake_false, matchProb_one_left,
    matchProb_one_left]
  norm_num

/-- A false variant refuted: at any `ε > 0` FNC is **not** exactly SIA's `1/3` in Sleeping
Beauty; the agreement with SIA is only in the limit. -/
theorem fncPostOf_beauty_ne_third {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} ≠ 3⁻¹ := by
  rw [fncPostOf_beauty h0 h1, Ne, inv_inj]
  intro h
  have : (3 : ℝ≥0∞) - ε + ε = 3 + ε := by rw [h]
  rw [tsub_add_cancel_of_le (h1.trans (by norm_num))] at this
  exact h0 ((ENNReal.add_right_inj ENNReal.ofNat_ne_top).mp ((add_zero 3).trans this)).symm

/-- Non-vacuity of `tendsto_fncPostOf` with a world-dependent rarity (Neal's `ε_A ≠ ε_B`):
if a tails awakening is half as likely to produce my exact memories, the limit is `1/2`. -/
example : Tendsto (fun t => fncPostOf (uniform Bool) (fun w => (awake w).card)
    (fun w => t * bif w then 1 else 2⁻¹) {true}) (𝓝[>] 0) (𝓝 2⁻¹) := by
  have hint : ∫⁻ w, (bif w then 1 else 2⁻¹ : ℝ≥0∞) * ((awake w).card : ℝ≥0∞)
      ∂uniform Bool = 2 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, Bool.cond_true, Bool.cond_false, ← add_mul]
    simp only [Nat.cast_ofNat]
    rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, Nat.cast_one, mul_one,
      one_add_one_eq_two]
  have hlim : ssaSiaPost (uniform Bool) (fun w => (awake w).card)
      (fun w => bif w then 1 else 2⁻¹) {true} = 2⁻¹ := by
    rw [ssaSiaPost, hint, lintegral_singleton, uniform_singleton, Fintype.card_bool,
      card_awake_true]
    simp only [Bool.cond_true, Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have ht0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0∞), id ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε
  have := tendsto_fncPostOf (e := fun w => bif w then 1 else 2⁻¹) (uniform Bool)
    (measurable_of_countable _) (measurable_of_countable _) (fun w => by cases w <;> simp)
    (by rw [hint]; simp) (by rw [hint]; simp) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ht0
    {true}
  rwa [hlim] at this

/-- Non-vacuity of `tendsto_fncPostOf_pow`: each further observation halves the chance of a
match, and Beauty's FNC credence tends to `1/3`. -/
example : Tendsto (fun m : ℕ => fncPostOf (uniform Bool) (fun w => (awake w).card)
    (fun _ => (2⁻¹ : ℝ≥0∞) ^ m) {true}) atTop (𝓝 3⁻¹) := by
  have hcp : countPost (uniform Bool) (fun w => (awake w).card) {true} = 3⁻¹ := by
    rw [countPost_bool, card_awake_true, card_awake_false]; norm_num
  have hint : ∫⁻ w, ((awake w).card : ℝ≥0∞) ∂uniform Bool = 3 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, ← add_mul]; norm_num
  rw [← hcp]
  exact tendsto_fncPostOf_pow _ (measurable_of_countable _)
    (by rw [hint]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp)) (by rw [hint]; simp)
    (by simp) (by norm_num) _

end Beauty

/-! ## The Sailor's Child (Neal 2006, §3.4) -/

section Sailor

/-- Worlds `(coin is heads, my mother's port is listed first in the Guide)`. -/
abbrev SailorWorld := Bool × Bool

/-- Observers who share my coarse history (the child of my mother, `0`; the other woman's
child `1` never does). I exist unless the coin lands heads and the other port is listed
first. -/
def sailorShared (w : SailorWorld) : Finset (Fin 2) :=
  if w.1 = true ∧ w.2 = false then ∅ else {0}

/-- After reading the Guide and finding my port listed first, my history is shared only in
worlds where it is listed first. -/
def sailorTold (w : SailorWorld) : Finset (Fin 2) :=
  if w.2 = true then {0} else ∅

/-- The event "the coin landed heads". -/
def sailorHeads : Set SailorWorld := {w | w.1 = true}

theorem countPost_sailor (S : SailorWorld → Finset (Fin 2)) :
    countPost (uniform SailorWorld) (fun w => (S w).card) sailorHeads =
      ((S (true, true)).card + (S (true, false)).card : ℝ≥0∞) /
        ((S (true, true)).card + (S (true, false)).card + (S (false, true)).card +
          (S (false, false)).card) := by
  rw [countPost, lintegral_restrict_fintype, lintegral_fintype]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, uniform_singleton,
    sailorHeads, Set.indicator, Set.mem_ofPred_eq, ite_true, Bool.false_eq_true, ite_false,
    zero_mul, add_zero, ← add_mul, Fintype.card_prod, Fintype.card_bool]
  rw [← add_assoc]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (by norm_num))
    (ENNReal.inv_ne_top.mpr (by norm_num))

/-- **The Sailor's Child: `P(heads) = 1/3`** under FNC, for every detail law `ν` and all
memories `A` of positive probability. No limit is needed: only one child can share my history,
so the detail probability cancels. (Neal: "This 2-to-1 ratio of probabilities for what is
observed (that you were born) given Tails versus Heads leads to the probability of Heads being
1/3.") -/
theorem fncPost_sailor {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform SailorWorld) ν sailorShared A sailorHeads = 3⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) hA
      (Set.toFinite _).measurableSet,
    fncPostOf_of_le_one _ (fun w => by unfold sailorShared; split_ifs <;> simp) h0 prob_le_one,
    countPost_sailor]
  simp [sailorShared]
  norm_num

/-- **After reading the Guide** (my port is listed first): `P(heads) = 1/2`. (Neal: "With this
additional information, your birth becomes certain, regardless of the result of the coin flip
[...] This situation is analogous to Beauty being told that it is Monday sometime after
wakening.") -/
theorem fncPost_sailor_told {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform SailorWorld) ν sailorTold A sailorHeads = 2⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) hA
      (Set.toFinite _).measurableSet,
    fncPostOf_of_le_one _ (fun w => by unfold sailorTold; split_ifs <;> simp) h0 prob_le_one,
    countPost_sailor]
  simp [sailorTold]
  norm_num

end Sailor

/-! ## Remembering more: FNC credences are not averages of their refinements -/

/-- A strict inequality between finite sums of extended reals, from termwise `≤` and one `<`. -/
theorem sum_lt_sum_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞} (hf : ∑ i ∈ s, f i ≠ ∞)
    (hle : ∀ i ∈ s, f i ≤ g i) {i : ι} (hi : i ∈ s) (hlt : f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase s g hi]
  refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt (Finset.sum_le_sum fun j hj => hle j
    (Finset.mem_of_mem_erase hj))
  exact ne_top_of_le_ne_top hf (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))

section Refinement

variable {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

/-- `1/(3 - ε)` is strictly increasing in `ε ∈ [0, 1]`. -/
theorem inv_three_sub_lt {ε ε' : ℝ≥0∞} (h : ε' < ε) (h1 : ε ≤ 1) : (3 - ε')⁻¹ < (3 - ε)⁻¹ := by
  have h1' : ε' ≤ 1 := h.le.trans h1
  rw [ENNReal.inv_lt_inv, three_sub_eq h1, three_sub_eq h1']
  refine ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.add_lt_add_left ENNReal.one_ne_top ?_)
  exact (ENNReal.cancel_of_ne (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self)).tsub_lt_tsub_left_of_le h1 h

/-- A bound on the gap between the credences `1/(3 - ε)` and `1/(3 - ε')`, `0 ≤ ε' ≤ ε ≤ 1`:
at most `ε / 4`. So the failure of `beauty_not_lawOfTotalProbability` is `O(ε)` and vanishes
when the memories are improbable (Neal's regime). Stated over `ℝ`. -/
theorem inv_three_sub_sub_le (ε ε' : ℝ) (h0 : 0 ≤ ε') (h : ε' ≤ ε) (h1 : ε ≤ 1) :
    1 / (3 - ε) - 1 / (3 - ε') ≤ ε / 4 := by
  have a : 0 < 3 - ε := by linarith
  have b : 0 < 3 - ε' := by linarith
  have e : 1 / (3 - ε) - 1 / (3 - ε') = (ε - ε') / ((3 - ε) * (3 - ε')) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

/-- **More detailed memories lower Beauty's FNC credence in heads.** If the memories `A'` are
strictly less probable than `A` (for instance `A' ⊂ A` after one more observation), the FNC
credence at `A'` is strictly below the one at `A`. Both are FNC credences in the same model.

If `ν A' = 0` the value at `A'` is the convention `0 / 0 = 0`
(`fncPost_beauty_of_measure_eq_zero`), and the inequality then holds by that convention. For
`ν A' > 0` the gap is at most `ν A / 4` (`inv_three_sub_sub_le`). -/
theorem fncPost_beauty_lt_of_lt {A A' : Set D} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : ν A' < ν A) :
    fncPost (uniform Bool) ν awake A' {true} < fncPost (uniform Bool) ν awake A {true} := by
  have hA0 : ν A ≠ 0 := (zero_le.trans_lt h).ne'
  rw [fncPost_beauty ν hA hA0]
  by_cases h0 : ν A' = 0
  · rw [fncPost_beauty_of_measure_eq_zero ν hA' h0]
    exact ENNReal.inv_pos.2 (ne_top_of_le_ne_top (by norm_num) tsub_le_self)
  · rw [fncPost_beauty ν hA' h0]
    exact inv_three_sub_lt h prob_le_one

/-- The coarse instance: with no detail remembered Beauty's FNC value is `1/2`. This is the
state `A = univ`, which is not the credence of a Beauty who has detailed memories. -/
theorem fncPost_beauty_univ : fncPost (uniform Bool) ν awake Set.univ {true} = 2⁻¹ := by
  rw [fncPost_beauty ν MeasurableSet.univ (by simp), measure_univ, three_sub_eq le_rfl]
  norm_num

/-- After any uncertain detail the FNC credence in heads is below `1/2`. -/
theorem fncPost_beauty_lt_half {A : Set D} (hA : MeasurableSet A) (h : ν A ≠ 1) :
    fncPost (uniform Bool) ν awake A {true} < 2⁻¹ := by
  rw [← fncPost_beauty_univ ν]
  exact fncPost_beauty_lt_of_lt ν MeasurableSet.univ hA
    (by rw [measure_univ]; exact lt_of_le_of_ne prob_le_one h)

/-- **FNC credences are not the average of their refinements** (a failure of reflection, i.e.
of the law of total probability over Beauty's own exclusive histories). Beauty
remembers `A`. Her next observation will refine her memories to one of the `A' i`, each
strictly less probable than `A`. Then no probability distribution `q` over the refinements
averages the refined FNC credences back to the present one: every refinement lowers the
credence in heads, so she can predict the direction of her update.

Each FNC credence is a genuine conditional probability in `detailLaw`, and no law of
probability fails there: the events "some awakening has a detail in `A' i`" overlap in the
tails world, so they do not partition "some awakening has a detail in `A`". The gap is at most
`ν A / 4` (`inv_three_sub_sub_le`), negligible in Neal's regime. A refinement with
`ν (A' i) = 0` enters with the convention `0 / 0 = 0`.

Both sides are FNC credences. The instance `A = univ` (present credence `1/2`,
`fncPost_beauty_univ`) compares with a state in which no detail is remembered; see the caveat
in the module docstring. -/
theorem beauty_not_lawOfTotalProbability {ι : Type*} [Fintype ι] {A : Set D}
    (hA : MeasurableSet A) (A' : ι → Set D) (hA' : ∀ i, MeasurableSet (A' i))
    (hlt : ∀ i, ν (A' i) < ν A) (q : ι → ℝ≥0∞) (hq : ∑ i, q i = 1) :
    ∑ i, q i * fncPost (uniform Bool) ν awake (A' i) {true} ≠
      fncPost (uniform Bool) ν awake A {true} := by
  refine ne_of_lt ?_
  set c := fncPost (uniform Bool) ν awake A {true} with hc
  have hct : c ≠ ∞ := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      simp at hq
    have hA0 : ν A ≠ 0 := (zero_le.trans_lt (hlt i)).ne'
    rw [hc, fncPost_beauty ν hA hA0, three_sub_eq prob_le_one]
    exact ENNReal.inv_ne_top.2 (by simp)
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ (Finset.univ : Finset ι), q i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hq
    exact zero_ne_one hq
  have hqt : ∀ i, q i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hq ▸ Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ i))
  have hsum : ∑ i, q i * c = c := by rw [← Finset.sum_mul, hq, one_mul]
  have hle : ∀ i, q i * fncPost (uniform Bool) ν awake (A' i) {true} ≤ q i * c := fun i => by
    gcongr
    exact (fncPost_beauty_lt_of_lt ν hA (hA' i) (hlt i)).le
  calc ∑ i, q i * fncPost (uniform Bool) ν awake (A' i) {true}
      < ∑ i, q i * c := by
        refine sum_lt_sum_of_lt ?_ (fun i _ => hle i) (Finset.mem_univ i₀)
          (ENNReal.mul_lt_mul_right hi₀ (hqt i₀) (fncPost_beauty_lt_of_lt ν hA (hA' i₀) (hlt i₀)))
        exact ne_top_of_le_ne_top (b := ∑ i, q i * c) (by rw [hsum]; exact hct)
          (Finset.sum_le_sum fun i _ => hle i)
    _ = c := hsum

/-- **FNC's weights of the complete details sum to more than one.** The events "somebody has
detail `x`" overlap (two awakenings can see different details), so
`Σ_x P(somebody has detail x) = 3/2 - (1/2)·Σ_x ν{x}²`. -/
theorem beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] :
    ∑ x, fncJoint (uniform Bool) ν awake {x} Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 = 1 + 2⁻¹ := by
  have hx : ∀ x, fncJoint (uniform Bool) ν awake {x} Set.univ + 2⁻¹ * ν {x} ^ 2 =
      (1 + 2⁻¹) * ν {x} := fun x => by
    have hp : ν {x} ≤ 1 := prob_le_one
    rw [fncJoint_eq _ ν (fun _ => (Set.toFinite _).measurableSet) (measurableSet_singleton x)
        MeasurableSet.univ,
      Measure.restrict_univ, lintegral_fintype, Fintype.sum_bool, uniform_singleton,
      uniform_singleton, Fintype.card_bool, card_awake_true, card_awake_false,
      matchProb_one_right hp, matchProb_two hp]
    simp only [Nat.cast_ofNat]
    have hs : ν {x} * (1 - ν {x}) + ν {x} ^ 2 = ν {x} := by
      rw [sq, ← mul_add, tsub_add_cancel_of_le hp, mul_one]
    calc ν {x} * 2⁻¹ + ν {x} * (1 + (1 - ν {x})) * 2⁻¹ + 2⁻¹ * ν {x} ^ 2
        = 2⁻¹ * (ν {x} + ν {x} + (ν {x} * (1 - ν {x}) + ν {x} ^ 2)) := by ring
      _ = 2⁻¹ * (ν {x} + ν {x} + ν {x}) := by rw [hs]
      _ = (1 + 2⁻¹) * ν {x} := by
        rw [show ν {x} + ν {x} + ν {x} = 3 * ν {x} by ring, ← mul_assoc]
        congr 1
        rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, mul_add, ENNReal.inv_mul_cancel two_ne_zero
          ENNReal.ofNat_ne_top, mul_one]
  have hsum : ∑ x, ν {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hx x,
    ← Finset.mul_sum, hsum, mul_one]

/-- Unless the detail is certain, those weights sum to strictly more than one. -/
theorem one_lt_beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D]
    (hν : ∀ x, ν {x} ≠ 1) : 1 < ∑ x, fncJoint (uniform Bool) ν awake {x} Set.univ := by
  have hsum : ∑ x, ν {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset D), ν {x} ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    exact zero_ne_one hsum
  have hsq : ∑ x, ν {x} ^ 2 < 1 := by
    rw [← hsum]
    have hle : ∀ x, ν {x} ^ 2 ≤ ν {x} := fun x => by
      calc ν {x} ^ 2 = ν {x} * ν {x} := sq _
        _ ≤ ν {x} * 1 := by gcongr; exact prob_le_one
        _ = ν {x} := mul_one _
    refine sum_lt_sum_of_lt ?_ (fun x _ => hle x) (Finset.mem_univ x₀) ?_
    · exact ne_top_of_le_ne_top (b := ∑ x, ν {x}) (by rw [hsum]; simp)
        (Finset.sum_le_sum fun x _ => hle x)
    · calc ν {x₀} ^ 2 = ν {x₀} * ν {x₀} := sq _
        _ < ν {x₀} * 1 := ENNReal.mul_lt_mul_right hx₀ (measure_ne_top _ _)
            (lt_of_le_of_ne prob_le_one (hν x₀))
        _ = ν {x₀} := mul_one _
  by_contra hle
  push Not at hle
  have := beauty_predictive_mass ν
  have hlt : ∑ x, fncJoint (uniform Bool) ν awake {x} Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 <
      1 + 2⁻¹ := by
    refine ENNReal.add_lt_add_of_le_of_lt ?_ hle ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    calc 2⁻¹ * ∑ x, ν {x} ^ 2 < 2⁻¹ * 1 :=
          ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hsq
      _ = 2⁻¹ := mul_one _
  exact absurd this hlt.ne

end Refinement

/-! ## Instances -/

/-- A fair binary detail (a fly crawling up or down): no detail is certain. -/
theorem uniform_bool_singleton_ne_one (x : Bool) : uniform Bool {x} ≠ 1 := by
  rw [uniform_singleton, Fintype.card_bool, Nat.cast_ofNat]
  exact fun h => absurd (ENNReal.inv_eq_one.mp h) (by norm_num)

/-- Non-vacuity of `one_lt_beauty_predictive_mass`. -/
example : 1 < ∑ x, fncJoint (uniform Bool) (uniform Bool) awake {x} Set.univ :=
  one_lt_beauty_predictive_mass _ uniform_bool_singleton_ne_one

/-- Non-vacuity of `beauty_not_lawOfTotalProbability` with both sides FNC credences of a Beauty
who already remembers a detail: two independent fair flies, `A` = "the first fly went up" (two
of four details), refined by what the second fly did (one of four details each). By
`fncPost_beauty` the present credence is `(3 - ν A)⁻¹` with `ν A = 1/2` and each refined one is
`(3 - ν A')⁻¹` with `ν A' = 1/4`; only the inequality is proved here. -/
example (q : Bool → ℝ≥0∞) (hq : ∑ i, q i = 1) :
    ∑ i, q i * fncPost (uniform Bool) (uniform (Bool × Bool)) awake {(true, i)} {true} ≠
      fncPost (uniform Bool) (uniform (Bool × Bool)) awake {p | p.1 = true} {true} := by
  refine beauty_not_lawOfTotalProbability _ (Set.toFinite _).measurableSet _
    (fun i => measurableSet_singleton _) (fun i => ?_) q hq
  have hA : ({p | p.1 = true} : Set (Bool × Bool)) = {(true, true), (true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hlt : ∀ a b : Bool × Bool, a ≠ b →
      uniform (Bool × Bool) {a} < uniform (Bool × Bool) {a, b} := fun a b hab => by
    rw [Set.insert_eq, measure_union (by simpa using hab) (measurableSet_singleton _),
      uniform_singleton, uniform_singleton]
    exact ENNReal.lt_add_right (by simp) (by simp)
  rw [hA]
  cases i
  · rw [Set.pair_comm]; exact hlt _ _ (by decide)
  · exact hlt _ _ (by decide)

end SOA.Papers.Neal.FNC
