import SOA.General
import SOA.Solomonoff.Complexity

/-!
# Content-addressed and predicate bridges

`SOA/General.lean` treats bridges that pick an observer without reading their stream; for
those the bridge weights are fixed by the bridge alone (`General.mixture_exclusive`). A
program can instead simulate the world, read the streams, and output the stream of an observer
whose stream satisfies a predicate `φ` (for example "begins with the history `g`"), paying
`K(φ)` bits. This file shows what such bridges implement and what they do to Armstrong's
incubator and Sailor's Child problems.

## Setting

* worlds `W` with any measure `μ`; a finite set of candidate observers `O`;
* a `Population`: who is alive in world `w`, and the full stream `stream w o` of each observer.
  Randomness in the lives is part of the world, so `μ` is the joint law of everything;
* `select P φ w`: the observers alive in `w` whose stream satisfies `φ`;
  `matching P g w = select P (startsWith g) w`;
* a bridge is a `General.Bridge W O`; `joint μ P b h E` is the weight of "world in `E` and the
  output stream begins with `h`", `post` the posterior.

## General results

* `post_censusBridge`: a census over any reference class `R` is SSA(`R`) for every history.
* `post_predCensus`: a **predicate census** ("pick uniformly among observers whose stream
  satisfies `φ`") is SSA with reference class `select P φ`; `post_censusTarget` is the case
  `φ = startsWith g`: SSA over the observers whose history begins with `g`. This prefix
  reading is *not* Armstrong's rule ("the agents you could be / could have been", which
  includes the post-anthropic copy who does not share your history): read literally after the
  label it gives `1/3` (`lateBeauty_full`), and for §1.8 its only both-copy target is the null
  history, diluted by bystanders (`early_null`). Matching the other copy after the divergence
  needs a non-prefix, label-blind test (`restIsShared`, `Test.rest`).
* `post_predHalt`, `post_haltTarget`: the **halting** version ("name an observer, output it if
  its stream satisfies `φ`, else halt") is SIA, for every history whose continuations satisfy `φ`.
* `post_firstTarget_self`: "output the first observer with history `g`" is existential
  (non-indexical) conditioning at `h = g`.
* `post_censusMix`: under a mixture of census bridges with program weights `a i`, bridge `i`
  enters with weight `a i * evidence (R i) h`, and **the evidence depends on `h`**.

## The four-world problems

`World = Bool × Bool` (coin is heads, heads-room/first port is `A`), uniform `prior`; the two
experimental places and `n` bystanders who are always alive (`population n life`).

* Late-label Beauty (`lateLife r = [validate, room r]`): target "shared pre-label history"
  gives `1/2` (`lateBeauty_shared`), target "full room-A history" `1/3` (`lateBeauty_full`).
  Mixture with weights `w₀, w_A, w_B`: `(w₀ + w_A)/(2w₀ + 3w_A)` (`lateBeauty_mix`); before the
  label `(2w₀ + w_A + w_B)/(4w₀ + 3w_A + 3w_B)` (`lateBeauty_mix_pre`); equal when
  `w_A = w_B` (`lateBeauty_pre_eq_post`). The evidence ratio shared : room-A target is `4/3`
  before the label and `2/3` after (`lateBeauty_evidence`): history moves bridge weights.
* Early-label Beauty (`earlyLife r = [room r, validate]`): target "null
  history" (shared with the bystanders) gives `(n+2)/(3n+4)` (`early_null`), target "own
  place" `1/3` (`early_full`, halting version `early_halt`), the §1.8 orbit `{h_A, f h_A}`
  `1/2` (`early_orbit`). Single target (`a`) plus orbit (`b`): `(a + b)/(3a + 2b)`
  (`early_orbit_mix`); at most `2/5` *if* the pair test costs at least as much as the single
  test (`early_orbit_mix_le`, a conditional). Likelihoods of `h_A`: `3/4` single, `1/2` pair
  (`early_evidence`), so the posterior odds pair : single are `(2/3)(b/a)`.
* **Equal prices** (`late_eq_early`): early-label Beauty with the label-blind pair test
  `restIsShared` and the two full histories gives `(w_P + w_A)/(2w_P + 3w_A)`
  (`earlyBeauty_mix`), the same function of the weights as late-label Beauty
  (`lateBeauty_mix`). `late_eq_early` *assumes* the pair test is priced like the shared prefix;
  a cheap test matching `h_A` and `f h_A` is exactly Armstrong's §1.8 condition 4. Under
  complexity pricing the assumption fails for complex content once the cheap label test is
  included (`earlyC_thirder`, see Verdict).
* Untold Sailor's child (`sailorLife r = [room r, childhood r, validate]`, lives differ after
  the divergence): no label-blind rest test matches both (`sailor_rest_not_pair`); the own-rest
  test gives `1/3` (`sailor_rest`), the null target `(n+2)/(3n+4)` (`sailor_null`); single
  test plus any test matching both lives gives `(a + b)/(3a + 2b)` (`sailor_pair_mix`).
* Told Sailor's child (`toldLife r = [room r, childhood r, told, validate]`): the predicate
  "has been told who the father is" gives `1/2` (`told_shared`); mixed with the single
  target, `(a + c)/(3a + 2c)` (`told_mix`, `told_mix_full`).
* Pricing (`Test`, `testWeight U t = 2^{-KU U t}`): `testWeight_rest_ge`,
  `testWeight_finite`, `earlyBeauty_priced`, `told_priced`, `untold_priced`; content families
  `earlyC`, `lateC`: `post_two_tests`, `earlyC_mix`, `earlyC_thirder`,
  `lateC_single_determines`, `lateC_single_finite`, `lateC_pair_ge`, `lateC_single_le`,
  `lateC_priced`.

The weights `a i` stand for `2^{-K(test)}`; nothing here computes `K`. Every comparison between
weights (such as `b ≤ a` in `early_orbit_mix_le`) is a hypothesis.

## Verdict

Census bridges priced by `2^{-K(test)}` give SSA over whatever their test matches. The answer
leans halfer to the extent that the cheapest test matching both copies is not much dearer than
the cheapest test matching only yours.
* **The answer depends on which cheap tests the mixture contains.** Early room information:
  against the content pair test, the fixed-price label test `start [room A]` drives the answer
  towards the thirder value for all but finitely many contents (`earlyC_thirder`). But the same
  language also has a fixed-price test matching *both* early copies (`both [room A] [room B]`),
  and with it the halfer share stays bounded for every content. Late room information: every
  test in our language that matches exactly one copy must carry the content
  (`lateC_single_determines`, `lateC_single_finite`), and against the shared-prefix pair test
  the answer stays at least `(1 + 2^{-c})/(3 + 2·2^{-c})` (`lateC_priced`). A cheap
  single-copy test outside our language ("last observation is plaque A") makes the late case
  behave like the early one (`late_lastIsA_mix`). So the early/late contrast is an artefact of the test
  language and of which tests enter each mixture. It is **not** a result that information order
  matters in `P_L`. Condition 4 (a cheap `f` from `h_A` to `h_B`) holds for early-label Beauty;
  whether it yields a halfer share depends on the mixture.
* Told Sailor's child: if the token test "told the father is #ID" outweighs the single-history
  test by a factor `δ`, the answer is at least `(1 + δ)/(3 + 2δ)` (`told_priced`). The
  comparison is a hypothesis; Kraft (`testWeight_finite`) is the heuristic reason to expect it.
* Untold Sailor's child: no label-blind test matches both lives (`sailor_rest_not_pair`); the
  thirder answer (`untold_priced`) needs the hypothesis `hpair`, a lower bound on complexity
  that `SOA.Solomonoff.Complexity` does not provide.

Scope: `lateC_priced` compares the full-history single test with the shared-prefix pair test;
single tests of the other forms are covered only by the finiteness statement
`lateC_single_finite`, not by a uniform constant.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.ContentAddressed

open SOA.General (Bridge censusBridge)

variable {W O α : Type*} [Fintype O]

/-- Who is alive in each world, and the full stream of observations of each observer. -/
structure Population (W O α : Type*) where
  /-- `alive w o`: observer `o` exists in world `w`. -/
  alive : W → O → Bool
  /-- The stream observer `o` receives in world `w`. -/
  stream : W → O → List α

/-- The observers alive in `w` whose stream satisfies the predicate `φ`. -/
def select (P : Population W O α) (φ : List α → Bool) (w : W) : Finset O :=
  Finset.univ.filter fun o => P.alive w o = true ∧ φ (P.stream w o) = true

/-- The predicate "the stream begins with `g`". -/
def startsWith [DecidableEq α] (g : List α) (s : List α) : Bool := decide (g <+: s)

/-- The observers alive in `w` whose stream begins with `g`. -/
def matching [DecidableEq α] (P : Population W O α) (g : List α) (w : W) : Finset O :=
  select P (startsWith g) w

theorem mem_select {P : Population W O α} {φ : List α → Bool} {w : W} {o : O} :
    o ∈ select P φ w ↔ P.alive w o = true ∧ φ (P.stream w o) = true := by
  simp only [select, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_matching [DecidableEq α] {P : Population W O α} {g : List α} {w : W} {o : O} :
    o ∈ matching P g w ↔ P.alive w o = true ∧ g <+: P.stream w o := by
  simp only [matching, mem_select, startsWith, decide_eq_true_eq]

/-- If every stream beginning with `h` satisfies `φ`, the observers with history `h` are among
those selected by `φ`. -/
theorem matching_subset_select [DecidableEq α] {P : Population W O α} {φ : List α → Bool}
    {h : List α} (hφ : ∀ s, h <+: s → φ s = true) (w : W) :
    matching P h w ⊆ select P φ w := fun _ ho => by
  rw [mem_matching] at ho
  rw [mem_select]
  exact ⟨ho.1, hφ _ ho.2⟩

variable [DecidableEq O]

/-- `Σ_o [o ∈ A]·c·[o ∈ B] = |A ∩ B|·c`. -/
theorem sum_ite_mem_mul_ite_mem (A B : Finset O) (c : ℝ≥0∞) :
    ∑ o, (if o ∈ A then c else 0) * (if o ∈ B then 1 else 0) = ((A ∩ B).card : ℝ≥0∞) * c := by
  have : ∀ o, (if o ∈ A then c else 0) * (if o ∈ B then (1 : ℝ≥0∞) else 0) =
      if o ∈ A ∩ B then c else 0 := by
    intro o
    by_cases hA : o ∈ A <;> by_cases hB : o ∈ B <;>
      simp only [hA, hB, Finset.mem_inter, and_self, and_false, false_and, ↓reduceIte, mul_one,
        mul_zero]
  rw [Finset.sum_congr rfl fun o _ => this o, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]

variable [DecidableEq α]

/-- SSA weight of world `w` for history `h` with reference class `R`: the fraction of `R w`
that is alive with history `h`. -/
noncomputable def ssaWeight (P : Population W O α) (R : W → Finset O) (h : List α) (w : W) :
    ℝ≥0∞ :=
  ((R w ∩ matching P h w).card : ℝ≥0∞) * ((R w).card : ℝ≥0∞)⁻¹

/-- Counting form of the SSA weight of a predicate reference class. -/
theorem ssaWeight_select (P : Population W O α) (φ : List α → Bool) (h : List α) (w : W) :
    ssaWeight P (select P φ) h w =
      ((∑ o, if P.alive w o = true ∧ φ (P.stream w o) = true ∧ h <+: P.stream w o then 1 else 0
        : ℕ) : ℝ≥0∞) *
      ((∑ o, if P.alive w o = true ∧ φ (P.stream w o) = true then 1 else 0 : ℕ) : ℝ≥0∞)⁻¹ := by
  have e : select P φ w ∩ matching P h w = Finset.univ.filter fun o =>
      P.alive w o = true ∧ φ (P.stream w o) = true ∧ h <+: P.stream w o := by
    ext o
    simp only [Finset.mem_inter, mem_select, mem_matching, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  rw [ssaWeight, e, Finset.card_filter, select, Finset.card_filter]

theorem select_inter_matching (P : Population W O α) (φ : List α → Bool) (h : List α) (w : W) :
    select P φ w ∩ matching P h w = select P (fun s => φ s && startsWith h s) w := by
  ext o
  simp only [Finset.mem_inter, mem_select, mem_matching, Bool.and_eq_true, startsWith,
    decide_eq_true_eq]
  tauto

/-! ## Predicate bridges -/

/-- **Predicate census bridge**: list the observers whose stream satisfies `φ`, pick one
uniformly. Its program weight is `≈ 2^{-K(φ)}`. -/
noncomputable def predCensus (P : Population W O α) (φ : List α → Bool) : Bridge W O :=
  censusBridge (select P φ)

/-- **Predicate halting bridge**: name an observer, output its stream if it satisfies `φ`,
otherwise halt. -/
def predHalt (P : Population W O α) (φ : List α → Bool) : Bridge W O :=
  ⟨fun w o => if o ∈ select P φ w then 1 else 0⟩

/-- Content target `g`: census over the observers whose stream begins with `g`. -/
noncomputable def censusTarget (P : Population W O α) (g : List α) : Bridge W O :=
  predCensus P (startsWith g)

/-- Orbit target (Stuart's §1.8 condition 4 with `g' = f g`): census over observers whose stream
begins with `g` or with `g'`. -/
noncomputable def orbitTarget (P : Population W O α) (g g' : List α) : Bridge W O :=
  predCensus P fun s => startsWith g s || startsWith g' s

/-- Output the first (in a fixed order) observer whose stream begins with `g`. -/
def firstTarget [LinearOrder O] (P : Population W O α) (g : List α) : Bridge W O :=
  ⟨fun w o => if (matching P g w).min = o then 1 else 0⟩

variable [MeasurableSpace W]

/-- `P_L`-weight of: the world lies in `E` and the output stream begins with `h`. Bridge
weight on an observer who is not alive, or whose stream does not begin with `h`, is lost. -/
noncomputable def joint (μ : Measure W) (P : Population W O α) (b : Bridge W O) (h : List α)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * (if o ∈ matching P h w then 1 else 0) ∂μ

/-- `P(world ∈ E | the stream begins with h)`. -/
noncomputable def post (μ : Measure W) (P : Population W O α) (b : Bridge W O) (h : List α)
    (E : Set W) : ℝ≥0∞ :=
  joint μ P b h E / joint μ P b h Set.univ

/-! ## Classical theories, stated for histories -/

/-- SSA posterior with reference class `R`. -/
noncomputable def ssaPost (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, ssaWeight P R h w ∂μ) / ∫⁻ w, ssaWeight P R h w ∂μ

/-- SIA posterior: weight each world by the number of observers with history `h`. -/
noncomputable def siaPost (μ : Measure W) (P : Population W O α) (h : List α) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, ((matching P h w).card : ℝ≥0∞) ∂μ) / ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ

/-- Existential (non-indexical) posterior: condition on "somebody has history `h`". -/
noncomputable def existPost (μ : Measure W) (P : Population W O α) (h : List α) (E : Set W) :
    ℝ≥0∞ :=
  μ (E ∩ {w | (matching P h w).Nonempty}) / μ {w | (matching P h w).Nonempty}

/-- **A census over any reference class is SSA** with that reference class, for any history. -/
theorem post_censusBridge (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) (E : Set W) :
    post μ P (censusBridge R) h E = ssaPost μ P R h E := by
  have : ∀ w, ∑ o, (censusBridge R).sel w o * (if o ∈ matching P h w then 1 else 0) =
      ssaWeight P R h w := fun _ => sum_ite_mem_mul_ite_mem _ _ _
  simp only [post, joint, this, ssaPost, Measure.restrict_univ]

/-- **A predicate census bridge is SSA with reference class "observers whose stream satisfies
`φ`".** -/
theorem post_predCensus (μ : Measure W) (P : Population W O α) (φ : List α → Bool) (h : List α)
    (E : Set W) :
    post μ P (predCensus P φ) h E = ssaPost μ P (select P φ) h E :=
  post_censusBridge μ P _ h E

/-- A census over a content target `g` is SSA over the observers whose history begins with
`g`. -/
theorem post_censusTarget (μ : Measure W) (P : Population W O α) (g h : List α) (E : Set W) :
    post μ P (censusTarget P g) h E = ssaPost μ P (matching P g) h E :=
  post_predCensus μ P _ h E

/-- **A predicate halting bridge is SIA** for every history all of whose continuations satisfy
`φ`. -/
theorem post_predHalt (μ : Measure W) (P : Population W O α) {φ : List α → Bool} {h : List α}
    (hφ : ∀ s, h <+: s → φ s = true) (E : Set W) :
    post μ P (predHalt P φ) h E = siaPost μ P h E := by
  have : ∀ w, ∑ o, (predHalt P φ).sel w o * (if o ∈ matching P h w then 1 else 0) =
      ((matching P h w).card : ℝ≥0∞) := fun w => by
    rw [predHalt, sum_ite_mem_mul_ite_mem, mul_one,
      Finset.inter_eq_right.mpr (matching_subset_select hφ w)]
  simp only [post, joint, this, siaPost, Measure.restrict_univ]

/-- A content target `g` followed by a halt, for a history `h` extending `g`, is SIA. -/
theorem post_haltTarget (μ : Measure W) (P : Population W O α) {g h : List α} (hg : g <+: h)
    (E : Set W) :
    post μ P (predHalt P (startsWith g)) h E = siaPost μ P h E :=
  post_predHalt μ P (fun _ hs => decide_eq_true (hg.trans hs)) E

/-- **The first-match content-addressed bridge is existential conditioning** at its own
target: the world counts once if anybody has history `g`, however many do. -/
theorem post_firstTarget_self [LinearOrder O] (μ : Measure W) (P : Population W O α)
    (g : List α) (E : Set W) (hS : MeasurableSet {w | (matching P g w).Nonempty}) :
    post μ P (firstTarget P g) g E = existPost μ P g E := by
  have key : ∀ w, ∑ o, (firstTarget P g).sel w o * (if o ∈ matching P g w then 1 else 0) =
      {w | (matching P g w).Nonempty}.indicator 1 w := fun w => by
    simp only [firstTarget]
    by_cases hne : (matching P g w).Nonempty
    · have hmin := Finset.min'_mem _ hne
      rw [Set.indicator_of_mem (show w ∈ {w | (matching P g w).Nonempty} from hne),
        Finset.sum_eq_single ((matching P g w).min' hne)]
      · simp only [Finset.coe_min' hne, hmin, ↓reduceIte, mul_one, Pi.one_apply]
      · intro o _ ho
        have : (matching P g w).min ≠ o := by
          rw [← Finset.coe_min' hne]; exact fun e => ho (WithTop.coe_injective e).symm
        simp only [this, ↓reduceIte, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Set.indicator_of_notMem (show w ∉ {w | (matching P g w).Nonempty} from hne)]
      refine Finset.sum_eq_zero fun o _ => ?_
      have : o ∉ matching P g w := fun ho => hne ⟨o, ho⟩
      simp only [this, ↓reduceIte, mul_zero]
  simp only [post, joint, key, existPost]
  rw [lintegral_indicator_one hS, lintegral_indicator_one hS, Measure.restrict_apply hS,
    Measure.restrict_apply hS, Set.inter_univ, Set.inter_comm]

/-! ## Mixtures: the bridge weights now depend on the history -/

/-- The evidence that history `h` gives a census bridge with reference class `R`
(its likelihood for `h`). -/
noncomputable def evidence (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) : ℝ≥0∞ :=
  ∫⁻ w, ssaWeight P R h w ∂μ

/-- `P_L` sums over census bridges on reference classes `R i` (targets, orbits, predicates)
with program weights `a i ≈ 2^{-K(i)}`. -/
noncomputable def censusMix {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) (R : ι → W → Finset O) :
    Bridge W O :=
  General.mix a fun i => censusBridge (R i)

/-- **The posterior under a mixture of census bridges.** Bridge `i` enters with weight
`a i` times its evidence for `h`; unlike `General.mixture_exclusive`, that evidence depends
on `h`. -/
theorem post_censusMix {ι : Type*} [Fintype ι] (μ : Measure W) (P : Population W O α)
    (a : ι → ℝ≥0∞) (R : ι → W → Finset O) (h : List α)
    (hm : ∀ i, Measurable (ssaWeight P (R i) h)) (E : Set W) :
    post μ P (censusMix a R) h E =
      (∑ i, a i * ∫⁻ w in E, ssaWeight P (R i) h w ∂μ) / ∑ i, a i * evidence μ P (R i) h := by
  have key : ∀ w, ∑ o, (censusMix a R).sel w o * (if o ∈ matching P h w then 1 else 0) =
      ∑ i, a i * ssaWeight P (R i) h w := fun w => by
    simp only [censusMix, General.mix, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (sum_ite_mem_mul_ite_mem _ _ _)
  simp only [post, joint, key, evidence, Measure.restrict_univ]
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul (a i),
    lintegral_finsetSum _ fun i _ => (hm i).const_mul (a i)]
  simp only [lintegral_const_mul _ (hm _)]

/-! ## The four-world problems

Worlds `(coin is heads, heads-room is A)` with the uniform prior; observers: the two rooms /
cities (`true` = `A`) and `n` bystanders who are always alive and never share the experiment. -/

/-- The four worlds. -/
abbrev World := Bool × Bool

/-- Uniform prior on the four worlds. -/
noncomputable def prior : Measure World := (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- The event "the coin landed heads". -/
def headsEv : Set World := {w | w.1 = true}

theorem setLIntegral_prior (f : World → ℝ≥0∞) (E : Set World) :
    ∫⁻ w in E, f w ∂prior = 4⁻¹ * ∑ w, E.indicator f w := by
  rw [← lintegral_indicator (Set.toFinite E).measurableSet, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prior, FunLike.coe_smul, Pi.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    mul_comm]

theorem lintegral_prior (f : World → ℝ≥0∞) : ∫⁻ w, f w ∂prior = 4⁻¹ * ∑ w, f w := by
  rw [← setLIntegral_univ, setLIntegral_prior]
  simp only [Set.indicator_univ]

/-- The posterior on heads for a world weighting `f`. -/
theorem post_heads (f : World → ℝ≥0∞) :
    (∫⁻ w in headsEv, f w ∂prior) / ∫⁻ w, f w ∂prior =
      (f (true, true) + f (true, false)) /
        (f (true, true) + f (true, false) + (f (false, true) + f (false, false))) := by
  rw [setLIntegral_prior, lintegral_prior,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, headsEv,
    Set.indicator_apply, Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, add_zero]

/-- Symbols: a validation step, a room plaque / city of childhood, being told who your father
is, and a bystander's unrelated life. -/
inductive Signal
  /-- A step of the model-validating history, the same for every experimental subject. -/
  | validate
  /-- The room plaque (Beauty) or the city of childhood (Sailor's child); `true` is `A`. -/
  | room (r : Bool)
  /-- "Your father is sailor #ID". -/
  | told
  /-- A bystander's life, unrelated to the experiment. -/
  | elsewhere
  /-- An episode of a life (canals, the American Revolution, …), indexed by `k`. -/
  | scene (k : ℕ)
  deriving DecidableEq

/-- `Signal` as `Fin 5 ⊕ ℕ`. -/
def Signal.equivSum : Signal ≃ Fin 5 ⊕ ℕ where
  toFun
    | .validate => .inl 0
    | .room true => .inl 1
    | .room false => .inl 2
    | .told => .inl 3
    | .elsewhere => .inl 4
    | .scene k => .inr k
  invFun
    | .inl 0 => .validate
    | .inl 1 => .room true
    | .inl 2 => .room false
    | .inl 3 => .told
    | .inl 4 => .elsewhere
    | .inr k => .scene k
  left_inv x := by
    rcases x with _ | ⟨_ | _⟩ | _ | _ | _ <;> rfl
  right_inv x := by
    rcases x with i | k
    · fin_cases i <;> rfl
    · rfl

instance : Primcodable Signal := Primcodable.ofEquiv _ Signal.equivSum

/-- Observers: the two experimental places and `n` bystanders. -/
abbrev Agent (n : ℕ) := Bool ⊕ Fin n

/-- Who exists: on tails both places are occupied, on heads only the heads-room. -/
def aliveIn (n : ℕ) (w : World) : Agent n → Bool
  | .inl r => !w.1 || (w.2 == r)
  | .inr _ => true

/-- The population whose experimental observer at place `r` lives `life r`. -/
def population (n : ℕ) (life : Bool → List Signal) : Population World (Agent n) Signal :=
  ⟨aliveIn n, fun _ o => match o with
    | .inl r => life r
    | .inr _ => [Signal.elsewhere]⟩

/-- Figure 1: validation, then the room label. -/
def lateLife (r : Bool) : List Signal := [Signal.validate, Signal.room r]

/-- Figure 3, early-label Beauty: the room label first, then the validation history, which is
the same for both copies. -/
def earlyLife (r : Bool) : List Signal := [Signal.room r, Signal.validate]

/-- The scene that fills the Amsterdam (`true`) or Boston (`false`) childhood. -/
def childhood (r : Bool) : Signal := Signal.scene (if r then 0 else 1)

/-- The untold Sailor's child: city of birth, then a childhood whose content differs between
the two cities, then validation. No label-blind test matches both lives
(`sailor_rest_not_pair`). -/
def sailorLife (r : Bool) : List Signal := [Signal.room r, childhood r, Signal.validate]

/-- The told Sailor's child: as `sailorLife`, but told "your father is sailor #ID" before
validating. The two lives still differ in content. -/
def toldLife (r : Bool) : List Signal := [Signal.room r, childhood r, Signal.told, Signal.validate]

/-- Counting the observers a predicate selects in the four-world population. -/
theorem card_select_population (n : ℕ) (life : Bool → List Signal) (φ : List Signal → Bool)
    (w : World) :
    (select (population n life) φ w).card =
      (if aliveIn n w (.inl true) = true ∧ φ (life true) = true then 1 else 0) +
      (if aliveIn n w (.inl false) = true ∧ φ (life false) = true then 1 else 0) +
      (if φ [Signal.elsewhere] = true then n else 0) := by
  rw [select, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_bool]
  congr 1
  split_ifs with hφ <;>
    simp only [population, aliveIn, hφ, and_true, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Bool.false_eq_true, and_false,
      mul_zero]

/-- The SSA weight of a predicate reference class in the four-world population. -/
theorem ssaWeight_population (n : ℕ) (life : Bool → List Signal) (φ : List Signal → Bool)
    (h : List Signal) (w : World) :
    ssaWeight (population n life) (select (population n life) φ) h w =
      ((select (population n life) (fun s => φ s && startsWith h s) w).card : ℝ≥0∞) *
        ((select (population n life) φ w).card : ℝ≥0∞)⁻¹ := by
  rw [ssaWeight, select_inter_matching]

theorem inv_four_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
    (Or.inl ENNReal.ofNat_ne_top), mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
    ENNReal.ofNat_ne_top, mul_one]

/-- The arithmetic shared by the orbit and "told" mixtures. -/
theorem orbit_algebra (a b : ℝ≥0∞) :
    (a * 4⁻¹ + b * 4⁻¹) /
        (a * (4⁻¹ * (1 + (1 + 1))) + b * (4⁻¹ * (1 + ((1 + 1)⁻¹ + (1 + 1)⁻¹)))) =
      (a + b) / (3 * a + 2 * b) := by
  rw [one_add_one_eq_two, ENNReal.inv_two_add_inv_two, one_add_one_eq_two,
    show a * 4⁻¹ + b * 4⁻¹ = (a + b) * 4⁻¹ by ring,
    show a * (4⁻¹ * (1 + 2)) + b * (4⁻¹ * 2) = (3 * a + 2 * b) * 4⁻¹ by ring]
  exact ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)

/-- `(a + b)/(3a + 2b) ≤ 2/5` when `b ≤ a < ∞`. -/
theorem frac_le_two_fifths (a b : ℝ≥0∞) (hb : b ≤ a) (ha : a ≠ ⊤) :
    (a + b) / (3 * a + 2 * b) ≤ 2 / 5 := by
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ha hb
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [nonpos_iff_eq_zero.mp hb]; simp
  have hd0 : 3 * a + 2 * b ≠ 0 := by simp [ha0]
  have hdt : 3 * a + 2 * b ≠ ⊤ := by finiteness
  rw [ENNReal.div_le_iff hd0 hdt, ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add ha hbt, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hb' := ENNReal.toReal_mono ha hb
  norm_num
  linarith

section Late
variable (n : ℕ)

/-- Late-label Beauty, target = the shared pre-label history: **halfer**. -/
theorem lateBeauty_shared :
    post prior (population n lateLife) (censusTarget (population n lateLife) [Signal.validate])
      (lateLife true) headsEv = 2⁻¹ := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [lateLife, ssaWeight_population, startsWith, card_select_population, aliveIn,
    Bool.not_true, BEq.rfl, Bool.or_true, List.cons_prefix_cons, List.nil_prefix,
    and_self, decide_true, List.prefix_rfl, Bool.and_self, ↓reduceIte, beq_false,
    Bool.or_self, Bool.false_eq_true, Signal.room.injEq, Bool.true_eq_false, and_true,
    and_false, decide_false, Bool.and_false, add_zero, reduceCtorEq, List.prefix_nil,
    List.cons_ne_self, Nat.cast_one, inv_one, mul_one, beq_true, CharP.cast_eq_zero,
    zero_add, Bool.not_false, Bool.or_false, Nat.reduceAdd, Nat.cast_ofNat, one_mul,
    one_div, inv_inj]
  rw [ENNReal.inv_two_add_inv_two, one_add_one_eq_two]

/-- Late-label Beauty, target = the full room-`A` history: **thirder**. -/
theorem lateBeauty_full :
    post prior (population n lateLife) (censusTarget (population n lateLife) (lateLife true))
      (lateLife true) headsEv = 3⁻¹ := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [lateLife, ssaWeight_population, startsWith, Bool.and_self,
    card_select_population, aliveIn, Bool.not_true, BEq.rfl, Bool.or_true,
    List.prefix_rfl, decide_true, and_self, ↓reduceIte, beq_false, Bool.or_self,
    Bool.false_eq_true, List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false,
    and_true, and_false, decide_false, add_zero, reduceCtorEq, List.prefix_nil,
    List.cons_ne_self, Nat.cast_one, inv_one, mul_one, beq_true, CharP.cast_eq_zero,
    ENNReal.inv_zero, zero_mul, Bool.not_false, Bool.or_false, one_div, inv_inj]
  norm_num

/-- The evidence for the shared-history target and for the room-`A` target, before the label
(`h = [validate]`) and after it (`h = lateLife true`). Before the label the shared target has
`4/3` of the room-`A` target's evidence, after it `2/3`: **observing the label moves the bridge
weights**, by a factor of 2. -/
theorem lateBeauty_evidence :
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith [Signal.validate])) [Signal.validate] = 1 ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith [Signal.validate])) (lateLife true) = 2⁻¹ ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith (lateLife true))) [Signal.validate] = 3 / 4 ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith (lateLife true))) (lateLife true) = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [evidence, lintegral_prior] <;>
    simp only [ssaWeight_population, startsWith, Bool.and_self, card_select_population,
    aliveIn, beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, lateLife,
    List.cons_prefix_cons, List.nil_prefix, and_self, decide_true, and_true, beq_false,
    reduceCtorEq, List.prefix_rfl, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, or_true, or_false, Finset.sum_singleton, inv_one, mul_one,
    zero_add, Signal.room.injEq, and_false, Bool.and_false, List.prefix_nil,
    List.cons_ne_self, ite_mul, one_mul, zero_mul, Bool.and_true]
  · rw [one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_add_one_eq_two, two_add_two_eq_four, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · rw [one_add_one_eq_two, ENNReal.inv_two_add_inv_two, one_add_one_eq_two, inv_four_mul_two]
  · rw [div_eq_mul_inv]; ring
  · rw [div_eq_mul_inv]; ring

/-- The three late-label targets: shared history (weight `w₀`), room `A`, room `B`. -/
noncomputable def lateTargets (w₀ wA wB : ℝ≥0∞) : Bridge World (Agent n) :=
  censusMix ![w₀, wA, wB] ![select (population n lateLife) (startsWith [Signal.validate]),
    select (population n lateLife) (startsWith (lateLife true)),
    select (population n lateLife) (startsWith (lateLife false))]

/-- **Late-label Beauty under a mixture of targets**, after seeing room `A`. -/
theorem lateBeauty_mix (w₀ wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ wA wB) (lateLife true) headsEv =
      (w₀ + wA) / (2 * w₀ + 3 * wA) := by
  rw [lateTargets, post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [headsEv, lateLife, Set.indicator_apply, Set.mem_ofPred_eq,
    ssaWeight_population, startsWith, card_select_population, aliveIn, beq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.cons_prefix_cons,
    List.nil_prefix, and_self, decide_true, List.prefix_rfl, Bool.and_self, and_true,
    beq_false, Signal.room.injEq, Bool.true_eq_false, and_false, decide_false,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero, reduceCtorEq,
    List.prefix_nil, List.cons_ne_self, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero,
    Nat.cast_add, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, Fintype.univ_bool,
    Finset.sum_ite_irrel, Finset.mem_singleton, not_false_eq_true, Finset.sum_insert,
    or_true, or_false, Finset.sum_singleton, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_insert, inv_one, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.tail_cons, Matrix.head_cons, Bool.and_true, zero_add, ite_self, mul_zero]
  rw [one_add_one_eq_two, ENNReal.inv_two_add_inv_two, one_add_one_eq_two,
    show w₀ * 4⁻¹ + wA * 4⁻¹ = (w₀ + wA) * 4⁻¹ by ring,
    show w₀ * (4⁻¹ * 2) + wA * (4⁻¹ * (1 + 2)) = (2 * w₀ + 3 * wA) * 4⁻¹ by ring]
  exact ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)

/-- Before the label (`h = [validate]`). -/
theorem lateBeauty_mix_pre (w₀ wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ wA wB) [Signal.validate] headsEv =
      (2 * w₀ + wA + wB) / (4 * w₀ + 3 * wA + 3 * wB) := by
  rw [lateTargets, post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [headsEv, Set.indicator_apply, Set.mem_ofPred_eq, ssaWeight_population,
    startsWith, Bool.and_self, card_select_population, aliveIn, beq_true, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, lateLife, List.cons_prefix_cons,
    List.nil_prefix, and_self, decide_true, and_true, beq_false, reduceCtorEq,
    List.prefix_rfl, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add,
    Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.sum_ite_irrel, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, or_true, or_false, Finset.sum_singleton,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert, inv_one, mul_one,
    zero_add, Signal.room.injEq, and_false, Bool.and_true, List.prefix_nil,
    List.cons_ne_self, ite_mul, one_mul, zero_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.tail_cons, Matrix.head_cons]
  rw [one_add_one_eq_two, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_add_one_eq_two,
    show w₀ * (4⁻¹ * 2) + wA * 4⁻¹ + wB * 4⁻¹ = (2 * w₀ + wA + wB) * 4⁻¹ by ring,
    show w₀ * (4⁻¹ * (2 + 2)) + wA * (4⁻¹ * (1 + 2)) + wB * (4⁻¹ * (1 + 2)) =
      (4 * w₀ + 3 * wA + 3 * wB) * 4⁻¹ by ring]
  exact ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)

/-- **Conservation of expected evidence holds**: with symmetric room weights the answer before
the label equals the answer after it, although the bridge weights moved
(`lateBeauty_evidence`). -/
theorem lateBeauty_pre_eq_post (w₀ w₁ : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ w₁ w₁) [Signal.validate] headsEv =
      post prior (population n lateLife) (lateTargets n w₀ w₁ w₁) (lateLife true) headsEv := by
  rw [lateBeauty_mix_pre, lateBeauty_mix,
    show 2 * w₀ + w₁ + w₁ = 2 * (w₀ + w₁) by ring,
    show 4 * w₀ + 3 * w₁ + 3 * w₁ = 2 * (2 * w₀ + 3 * w₁) by ring,
    ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]

end Late

theorem inv_div_inv_add (x y : ℝ≥0∞) (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (hy0 : y ≠ 0)
    (hyt : y ≠ ⊤) : x⁻¹ / (x⁻¹ + (y⁻¹ + y⁻¹)) = y / (y + (x + x)) := by
  rw [← ENNReal.mul_div_mul_right _ _ (mul_ne_zero hx0 hy0) (ENNReal.mul_ne_top hxt hyt),
    add_mul, add_mul]
  have e1 : x⁻¹ * (x * y) = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel hx0 hxt, one_mul]
  have e2 : y⁻¹ * (x * y) = x := by
    rw [mul_comm x, ← mul_assoc, ENNReal.inv_mul_cancel hy0 hyt, one_mul]
  rw [e1, e2]

/-- `(n+1)⁻¹ / ((n+1)⁻¹ + 2 (n+2)⁻¹) = (n+2)/(3n+4)`, the SSA answer among `n` bystanders. -/
theorem null_formula (n : ℕ) :
    (1 + (n : ℝ≥0∞))⁻¹ / ((1 + (n : ℝ≥0∞))⁻¹ + ((2 + (n : ℝ≥0∞))⁻¹ + (2 + (n : ℝ≥0∞))⁻¹)) =
      ((n : ℝ≥0∞) + 2) / (3 * n + 4) := by
  rw [inv_div_inv_add _ _ (by positivity) (by simp) (by positivity) (by simp)]
  congr 1 <;> ring

section Early
variable (n : ℕ)

/-- Early-label Beauty, target = the null history before the divergence,
shared with the `n` bystanders: SSA over everybody. -/
theorem early_null :
    post prior (population n earlyLife) (censusTarget (population n earlyLife) [])
      (earlyLife true) headsEv = ((n : ℝ≥0∞) + 2) / (3 * n + 4) := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [earlyLife, ssaWeight_population, startsWith, List.nil_prefix, decide_true,
    Bool.true_and, card_select_population, aliveIn, Bool.not_true, BEq.rfl, Bool.or_true,
    List.prefix_rfl, and_self, ↓reduceIte, beq_false, Bool.or_self, Bool.false_eq_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, and_true, decide_false,
    add_zero, reduceCtorEq, List.prefix_nil, List.cons_ne_self, Nat.cast_one,
    Nat.cast_add, one_mul, beq_true, and_false, CharP.cast_eq_zero, zero_add, zero_mul,
    Bool.not_false, Bool.or_false, Nat.reduceAdd, Nat.cast_ofNat]
  exact null_formula n

/-- Target = the history after the divergence: **thirder**. -/
theorem early_full :
    post prior (population n earlyLife) (censusTarget (population n earlyLife) [Signal.room true])
      (earlyLife true) headsEv = 3⁻¹ := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [earlyLife, ssaWeight_population, startsWith, card_select_population, aliveIn,
    Bool.not_true, BEq.rfl, Bool.or_true, List.cons_prefix_cons, List.nil_prefix,
    and_self, decide_true, List.prefix_rfl, Bool.and_self, ↓reduceIte, beq_false,
    Bool.or_self, Bool.false_eq_true, Signal.room.injEq, Bool.true_eq_false, and_true,
    decide_false, add_zero, reduceCtorEq, List.prefix_nil, List.cons_ne_self,
    Nat.cast_one, inv_one, mul_one, beq_true, and_false, CharP.cast_eq_zero,
    ENNReal.inv_zero, zero_mul, Bool.not_false, Bool.or_false, one_div, inv_inj]
  norm_num

/-- §1.8 condition 4: the orbit target `{h_A, f h_A}` (`f` swaps the label): **halfer**. -/
theorem early_orbit :
    post prior (population n earlyLife)
      (orbitTarget (population n earlyLife) (earlyLife true) (earlyLife false))
      (earlyLife true) headsEv = 2⁻¹ := by
  rw [orbitTarget, post_predCensus, ssaPost, post_heads]
  simp only [startsWith, earlyLife, ssaWeight_population, card_select_population, aliveIn,
    Bool.not_true, BEq.rfl, Bool.or_true, List.prefix_rfl, decide_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.false_eq_true, and_true, decide_false,
    Bool.or_false, Bool.and_self, and_self, ↓reduceIte, beq_false, Bool.or_self,
    Bool.true_eq_false, Bool.and_false, add_zero, reduceCtorEq, List.prefix_nil,
    List.cons_ne_self, Nat.cast_one, inv_one, mul_one, beq_true, and_false,
    CharP.cast_eq_zero, zero_add, Bool.not_false, Nat.reduceAdd, Nat.cast_ofNat, one_mul,
    one_div, inv_inj]
  rw [ENNReal.inv_two_add_inv_two, one_add_one_eq_two]

/-- The single target `h_A` (weight `a`) and the orbit `{h_A, f h_A}` (weight `b`). -/
theorem early_orbit_mix (a b : ℝ≥0∞) :
    post prior (population n earlyLife)
      (censusMix ![a, b] ![select (population n earlyLife) (startsWith (earlyLife true)),
        select (population n earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv = (a + b) / (3 * a + 2 * b) := by
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, earlyLife, Set.indicator_apply, Set.mem_ofPred_eq,
    ssaWeight_population, startsWith, Bool.and_self, card_select_population, aliveIn,
    beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.prefix_rfl,
    decide_true, and_true, beq_false, List.cons_prefix_cons, Signal.room.injEq,
    Bool.true_eq_false, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, add_zero,
    reduceCtorEq, List.prefix_nil, List.cons_ne_self, and_self, Nat.cast_ite,
    Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.sum_ite_irrel, Finset.mem_singleton, not_false_eq_true,
    Finset.sum_insert, or_true, inv_one, Finset.sum_singleton, or_false,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert, mul_one, Bool.or_false,
    Bool.or_true, Bool.and_false, Bool.or_self, Nat.cast_add]
  exact orbit_algebra a b

/-- **If the pair test costs at least as much as the single test, the answer is at most
`2/5`.** This is a conditional: a predicate bridge is priced by its test, and the pair test
"any label, then the shared rest" is not in general dearer than "label `A`, then the shared
rest", so `b ≤ a` is an assumption, not a consequence of describing `g` and `f`. With equal
prices the answer is the same as for late-label Beauty (`late_eq_early`). With `b = 0` it is
`1/3`. -/
theorem early_orbit_mix_le (a b : ℝ≥0∞) (hb : b ≤ a) (ha : a ≠ ⊤) :
    post prior (population n earlyLife)
      (censusMix ![a, b] ![select (population n earlyLife) (startsWith (earlyLife true)),
        select (population n earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv ≤ 2 / 5 := by
  rw [early_orbit_mix]
  exact frac_le_two_fifths a b hb ha

/-- Likelihoods (H2): for `h_A` the single target has evidence `3/4`, the orbit `1/2`. So
posterior odds orbit : single are `(2/3)·(b/a)`. -/
theorem early_evidence :
    evidence prior (population n earlyLife)
      (select (population n earlyLife) (startsWith (earlyLife true))) (earlyLife true) = 3 / 4 ∧
    evidence prior (population n earlyLife)
      (select (population n earlyLife)
        fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s)
      (earlyLife true) = 2⁻¹ := by
  refine ⟨?_, ?_⟩ <;> rw [evidence, lintegral_prior] <;>
    simp only [earlyLife, ssaWeight_population, startsWith, Bool.and_self,
    card_select_population, aliveIn, beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.prefix_rfl, decide_true, and_true, beq_false,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, decide_false,
    Bool.false_eq_true, and_false, ↓reduceIte, add_zero, reduceCtorEq, List.prefix_nil,
    List.cons_ne_self, and_self, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, ite_mul,
    one_mul, zero_mul, Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton,
    not_false_eq_true, Finset.sum_insert, or_true, inv_one, Finset.sum_singleton,
    or_false, Bool.or_false, Bool.or_true, Bool.and_false, Bool.or_self, Nat.cast_add]
  · rw [div_eq_mul_inv]; ring
  · rw [one_add_one_eq_two, ENNReal.inv_two_add_inv_two, one_add_one_eq_two, inv_four_mul_two]

/-- The halting version of the single target is SIA: thirder. -/
theorem early_halt :
    post prior (population n earlyLife) (predHalt (population n earlyLife)
      (startsWith [Signal.room true])) (earlyLife true) headsEv = 3⁻¹ := by
  rw [post_haltTarget _ _ (by decide), siaPost, post_heads]
  simp only [matching, earlyLife, card_select_population, aliveIn, Bool.not_true, BEq.rfl,
    Bool.or_true, startsWith, List.prefix_rfl, decide_true, and_self, ↓reduceIte,
    beq_false, Bool.or_self, Bool.false_eq_true, List.cons_prefix_cons, Signal.room.injEq,
    Bool.true_eq_false, and_true, decide_false, add_zero, reduceCtorEq, List.prefix_nil,
    List.cons_ne_self, Nat.cast_one, beq_true, and_false, CharP.cast_eq_zero,
    Bool.not_false, Bool.or_false, one_div, inv_inj]
  norm_num

/-- The label-blind pair test for early-label Beauty: "after the first symbol, the stream is
the shared validation content". It matches both copies and no bystander. -/
def restIsShared (s : List Signal) : Bool := decide (s.tail = [Signal.validate])

/-- The three early-label tests, priced by their own descriptions: the pair test (weight `wP`)
and the two full histories. -/
noncomputable def earlyTargets (wP wA wB : ℝ≥0∞) : Bridge World (Agent n) :=
  censusMix ![wP, wA, wB] ![select (population n earlyLife) restIsShared,
    select (population n earlyLife) (startsWith (earlyLife true)),
    select (population n earlyLife) (startsWith (earlyLife false))]

/-- Early-label Beauty under the three tests. -/
theorem earlyBeauty_mix (wP wA wB : ℝ≥0∞) :
    post prior (population n earlyLife) (earlyTargets n wP wA wB) (earlyLife true) headsEv =
      (wP + wA) / (2 * wP + 3 * wA) := by
  rw [earlyTargets, post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [headsEv, earlyLife, Set.indicator_apply, Set.mem_ofPred_eq,
    ssaWeight_population, restIsShared, startsWith, card_select_population, aliveIn,
    beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.tail_cons,
    decide_true, List.prefix_rfl, Bool.and_self, and_true, beq_false,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, decide_false,
    Bool.and_false, Bool.false_eq_true, and_false, ↓reduceIte, add_zero,
    List.ne_cons_self, reduceCtorEq, List.prefix_nil, List.cons_ne_self, and_self,
    Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, Nat.cast_add, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_ite_irrel,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_insert, or_true, or_false,
    Finset.sum_singleton, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert,
    inv_one, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
    Matrix.head_cons, Bool.and_true, zero_add, ite_self, mul_zero]
  rw [one_add_one_eq_two, ENNReal.inv_two_add_inv_two, one_add_one_eq_two,
    show wP * 4⁻¹ + wA * 4⁻¹ = (wP + wA) * 4⁻¹ by ring,
    show wP * (4⁻¹ * 2) + wA * (4⁻¹ * (1 + 2)) = (2 * wP + 3 * wA) * 4⁻¹ by ring]
  exact ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)

end Early

/-- **Order invariance at equal prices.** Late-label Beauty has the tests {shared pre-label
prefix, full `A` history, full `B` history}; early-label Beauty has {label-blind "the rest is
the shared content", full `A`, full `B`}. Both have one test matching the two copies and two
matching one copy each, so if the pair test is priced like the shared prefix the posteriors
agree. That pricing assumption is Armstrong's §1.8 condition 4 (a cheap test matching `h_A`
and `f h_A`); `earlyBeauty_priced` derives the price comparison from `KU`. -/
theorem late_eq_early (n : ℕ) (w wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w wA wB) (lateLife true) headsEv =
      post prior (population n earlyLife) (earlyTargets n w wA wB) (earlyLife true) headsEv := by
  rw [lateBeauty_mix, earlyBeauty_mix]

section Told
variable (n : ℕ)

/-- The predicate "I have been told my father is sailor #ID". -/
def toldPred (s : List Signal) : Bool := decide (Signal.told ∈ s)

/-- (H3) The told Sailor's children, predicate census on "told": **halfer**, although their
lives diverge from birth. -/
theorem told_shared :
    post prior (population n toldLife) (predCensus (population n toldLife) toldPred)
      (toldLife true) headsEv = 2⁻¹ := by
  rw [post_predCensus, ssaPost, post_heads]
  simp only [toldLife, childhood, ↓reduceIte, ssaWeight_population, toldPred, startsWith,
    card_select_population, aliveIn, Bool.not_true, BEq.rfl, Bool.or_true, List.mem_cons,
    reduceCtorEq, List.not_mem_nil, or_self, or_false, or_true, decide_true,
    List.prefix_rfl, Bool.and_self, and_self, beq_false, Bool.or_self, Bool.false_eq_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, Signal.scene.injEq,
    zero_ne_one, and_true, decide_false, Bool.and_false, add_zero, List.prefix_nil,
    Nat.cast_one, inv_one, mul_one, beq_true, and_false, CharP.cast_eq_zero, zero_add,
    Bool.not_false, Bool.or_false, Nat.reduceAdd, Nat.cast_ofNat, one_mul, one_div,
    inv_inj]
  rw [ENNReal.inv_two_add_inv_two, one_add_one_eq_two]

/-- The told child, target = own childhood `[room A]`: **thirder**. -/
theorem told_single :
    post prior (population n toldLife) (censusTarget (population n toldLife) [Signal.room true])
      (toldLife true) headsEv = 3⁻¹ := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [toldLife, childhood, ↓reduceIte, ssaWeight_population, startsWith,
    card_select_population, aliveIn, Bool.not_true, BEq.rfl, Bool.or_true,
    List.cons_prefix_cons, List.nil_prefix, and_self, decide_true, List.prefix_rfl,
    Bool.and_self, beq_false, Bool.or_self, Bool.false_eq_true, Signal.room.injEq,
    Bool.true_eq_false, and_true, decide_false, Signal.scene.injEq, zero_ne_one, add_zero,
    reduceCtorEq, List.prefix_nil, Nat.cast_one, inv_one, mul_one, beq_true, and_false,
    CharP.cast_eq_zero, ENNReal.inv_zero, zero_mul, Bool.not_false, Bool.or_false,
    one_div, inv_inj]
  norm_num

/-- (H3) Mixture of the single test `[room A]` (weight `a`) and the "told" predicate
(weight `c`): `(a + c)/(3a + 2c)`. -/
theorem told_mix (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith [Signal.room true]),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c) := by
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, toldLife, childhood, ↓reduceIte, Set.indicator_apply,
    Set.mem_ofPred_eq, ssaWeight_population, startsWith, card_select_population, aliveIn,
    beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.cons_prefix_cons, List.nil_prefix, and_self, decide_true, List.prefix_rfl,
    Bool.and_self, and_true, beq_false, Bool.false_eq_true, Signal.room.injEq,
    Bool.true_eq_false, decide_false, Signal.scene.injEq, zero_ne_one, and_false,
    add_zero, reduceCtorEq, List.prefix_nil, Nat.cast_ite, Nat.cast_one,
    CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.sum_ite_irrel, Finset.mem_singleton, not_false_eq_true,
    Finset.sum_insert, or_true, inv_one, Finset.sum_singleton, or_false,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert, mul_one, toldPred,
    List.mem_cons, List.not_mem_nil, or_self, Bool.and_false, Nat.cast_add]
  exact orbit_algebra a c

/-- The same with the single test = the child's whole history. -/
theorem told_mix_full (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith (toldLife true)),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c) := by
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, toldLife, childhood, ↓reduceIte, Set.indicator_apply,
    Set.mem_ofPred_eq, ssaWeight_population, startsWith, Bool.and_self,
    card_select_population, aliveIn, beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.prefix_rfl, decide_true, and_true, beq_false, Bool.false_eq_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, Signal.scene.injEq,
    zero_ne_one, and_self, decide_false, and_false, add_zero, reduceCtorEq,
    List.prefix_nil, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_ite_irrel,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_insert, or_true, inv_one,
    Finset.sum_singleton, or_false, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_insert, mul_one, toldPred, List.mem_cons, List.not_mem_nil, or_self,
    Bool.and_false, Nat.cast_add]
  exact orbit_algebra a c

end Told

/-! ## The untold Sailor's child, with lives that differ -/

section Sailor
variable (n : ℕ)

/-- The label-blind test "after the first symbol, my stream is `c`". For early-label Beauty
with `c = [validate]` it matches both copies (it is `restIsShared`); for the Sailor's children
it matches only one. -/
def restIs (c : List Signal) (s : List Signal) : Bool := decide (s.tail = c)

theorem restIs_validate : restIs [Signal.validate] = restIsShared := rfl

/-- **No label-blind rest test matches both untold children**: their lives differ after the
first symbol. -/
theorem sailor_rest_not_pair (c : List Signal) :
    ¬ (restIs c (sailorLife true) = true ∧ restIs c (sailorLife false) = true) := by
  rintro ⟨h1, h2⟩
  simp only [restIs, sailorLife, List.tail_cons] at h1 h2
  have h2 := of_decide_eq_true h2
  subst h2
  simp [childhood] at h1

/-- The untold child's own-rest test matches only the child: **thirder**. -/
theorem sailor_rest :
    post prior (population n sailorLife)
      (predCensus (population n sailorLife) (restIs (sailorLife true).tail))
      (sailorLife true) headsEv = 3⁻¹ := by
  rw [post_predCensus, ssaPost, post_heads]
  simp only [sailorLife, childhood, ↓reduceIte, List.tail_cons, ssaWeight_population,
    restIs, startsWith, card_select_population, aliveIn, Bool.not_true, BEq.rfl,
    Bool.or_true, decide_true, List.prefix_rfl, Bool.and_self, and_self, beq_false,
    Bool.or_self, Bool.false_eq_true, List.cons.injEq, Signal.scene.injEq, one_ne_zero,
    and_true, decide_false, List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false,
    zero_ne_one, add_zero, List.nil_eq, reduceCtorEq, List.prefix_nil, Nat.cast_one,
    inv_one, mul_one, beq_true, and_false, CharP.cast_eq_zero, ENNReal.inv_zero, zero_mul,
    Bool.not_false, Bool.or_false, one_div, inv_inj]
  norm_num

/-- The null target (before the divergence, shared with the bystanders). -/
theorem sailor_null :
    post prior (population n sailorLife) (censusTarget (population n sailorLife) [])
      (sailorLife true) headsEv = ((n : ℝ≥0∞) + 2) / (3 * n + 4) := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [sailorLife, childhood, ↓reduceIte, ssaWeight_population, startsWith,
    List.nil_prefix, decide_true, Bool.true_and, card_select_population, aliveIn,
    Bool.not_true, BEq.rfl, Bool.or_true, List.prefix_rfl, and_self, beq_false,
    Bool.or_self, Bool.false_eq_true, List.cons_prefix_cons, Signal.room.injEq,
    Bool.true_eq_false, Signal.scene.injEq, zero_ne_one, and_true, decide_false, add_zero,
    reduceCtorEq, List.prefix_nil, Nat.cast_one, Nat.cast_add, one_mul, beq_true,
    and_false, CharP.cast_eq_zero, zero_add, zero_mul, Bool.not_false, Bool.or_false,
    Nat.reduceAdd, Nat.cast_ofNat]
  exact null_formula n

/-- Single test (weight `a`, the child's own history) plus any test `φ` that matches both
children's lives and no bystander (weight `b`): `(a + b)/(3a + 2b)`. -/
theorem sailor_pair_mix (φ : List Signal → Bool) (hA : φ (sailorLife true) = true)
    (hB : φ (sailorLife false) = true) (hX : φ [Signal.elsewhere] = false) (a b : ℝ≥0∞) :
    post prior (population n sailorLife)
      (censusMix ![a, b] ![select (population n sailorLife) (startsWith (sailorLife true)),
        select (population n sailorLife) φ])
      (sailorLife true) headsEv = (a + b) / (3 * a + 2 * b) := by
  simp only [sailorLife, childhood, ↓reduceIte, Bool.false_eq_true] at hA hB
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, sailorLife, childhood, ↓reduceIte, Set.indicator_apply,
    Set.mem_ofPred_eq, ssaWeight_population, startsWith, Bool.and_self,
    card_select_population, aliveIn, beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.prefix_rfl, decide_true, and_true, beq_false, Bool.false_eq_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, Signal.scene.injEq,
    zero_ne_one, and_self, decide_false, and_false, add_zero, reduceCtorEq,
    List.prefix_nil, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_ite_irrel,
    Finset.mem_singleton, not_false_eq_true, Finset.sum_insert, or_true, inv_one,
    Finset.sum_singleton, or_false, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_insert, mul_one, hA, hB, Bool.and_false, hX, Nat.cast_add]
  exact orbit_algebra a b

end Sailor

/-! ## Pricing tests by description complexity

Tests are data: `Test` codes a prefix test, a label-blind rest test, a pair of prefixes, or the
"told" token. A census bridge on test `t` has program weight `testWeight U t = 2^{-KU U t}`,
with `KU` from `SOA.Solomonoff.Complexity` and `U` any universal machine over `Test`. -/

/-- Codes for tests. -/
abbrev Test := List Signal ⊕ List Signal ⊕ (List Signal × List Signal) ⊕ Unit

/-- "The stream begins with `g`". -/
def Test.start (g : List Signal) : Test := .inl g
/-- "After the first symbol the stream is `c`" (label-blind). -/
def Test.rest (c : List Signal) : Test := .inr (.inl c)
/-- "The stream begins with `g` or with `g'`". -/
def Test.both (g g' : List Signal) : Test := .inr (.inr (.inl (g, g')))
/-- "I have been told who my father is". -/
def Test.told : Test := .inr (.inr (.inr ()))

/-- What a test code means. -/
def Test.eval : Test → List Signal → Bool
  | .inl g, s => startsWith g s
  | .inr (.inl c), s => restIs c s
  | .inr (.inr (.inl (g, g'))), s => startsWith g s || startsWith g' s
  | .inr (.inr (.inr _)), s => toldPred s

/-- Drop the label from a prefix test: `start (x :: c) ↦ rest c`. -/
def Test.dropLabel : Test → Test
  | .inl g => Test.rest g.tail
  | t => t

theorem Test.computable_dropLabel : Computable Test.dropLabel := by
  refine (Primrec.sumCasesOn Primrec.id
    ((Primrec.sumInr.comp (Primrec.sumInl.comp (Primrec.list_tail.comp Primrec.snd))).to₂)
    ((Primrec.sumInr.comp Primrec.snd).to₂)).to_comp.of_eq fun t => ?_
  rcases t with g | t <;> rfl

/-- Program weight of the census bridge on test `t`. -/
noncomputable def testWeight (U : SOA.Solomonoff.MonoMachine Test) (t : Test) : ℝ≥0∞ :=
  SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU U t)

theorem twoPowNeg_add_nat (k : ℕ∞) (c : ℕ) :
    SOA.Solomonoff.twoPowNeg (k + c) = 2⁻¹ ^ c * SOA.Solomonoff.twoPowNeg k := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe k => rw [← ENat.natCast_add, SOA.Solomonoff.twoPowNeg_coe, SOA.Solomonoff.twoPowNeg_coe,
      pow_add, mul_comm]

/-- **The label-blind test costs at most a constant more than the labelled one**, with one
constant `c` for all contents `g` (`Universal.KU_map_le` applied to `Test.dropLabel`). -/
theorem testWeight_rest_ge {U : SOA.Solomonoff.MonoMachine Test}
    (hU : SOA.Solomonoff.Universal U) :
    ∃ c : ℕ, ∀ g : List Signal, 2⁻¹ ^ c * testWeight U (Test.start g) ≤
      testWeight U (Test.rest g.tail) := by
  obtain ⟨c, hc⟩ := hU.KU_map_le (U := U) Test.dropLabel Test.computable_dropLabel
  refine ⟨c, fun g => ?_⟩
  rw [testWeight, testWeight, ← twoPowNeg_add_nat]
  exact SOA.Solomonoff.twoPowNeg_antitone (hc (Test.start g))

theorem testWeight_pos {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (t : Test) : testWeight U t ≠ 0 := by
  have h := hU.KU_lt_top t
  rw [testWeight]
  generalize SOA.Solomonoff.KU U t = k at h ⊢
  induction k using ENat.recTopCoe with
  | top => exact absurd h (lt_irrefl _)
  | coe k => simp

theorem testWeight_ne_top (U : SOA.Solomonoff.MonoMachine Test) (t : Test) :
    testWeight U t ≠ ⊤ := by
  rw [testWeight]
  induction SOA.Solomonoff.KU U t using ENat.recTopCoe with
  | top => simp
  | coe k => simp

/-- **Kraft**: for every `ε > 0` only finitely many tests have weight at least `ε`. Hence any
fixed test is heavier than all but finitely many single-history tests. This is the heuristic
behind `told_priced`'s hypothesis; it is not applied to a family of lives in this file. -/
theorem testWeight_finite (U : SOA.Solomonoff.MonoMachine Test) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    {t | ε ≤ testWeight U t}.Finite :=
  ENNReal.finite_const_le_of_tsum_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (SOA.Solomonoff.tsum_twoPowNeg_KU_le_one U)) hε

/-- `(1+δ)/(3+2δ) ≤ (a+b)/(3a+2b)` when `δ a ≤ b`. -/
theorem mix_ge_of_le (a b δ : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) (hbt : b ≠ ⊤) (hδt : δ ≠ ⊤)
    (h : δ * a ≤ b) : (1 + δ) / (3 + 2 * δ) ≤ (a + b) / (3 * a + 2 * b) := by
  have h' := ENNReal.toReal_mono hbt h
  rw [ENNReal.toReal_mul] at h'
  rw [← ENNReal.toReal_le_toReal (by finiteness) (ENNReal.div_ne_top (by finiteness)
    (by simp [ha])), ENNReal.toReal_div, ENNReal.toReal_div]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha hat
  have hb0 := ENNReal.toReal_nonneg (a := b)
  have hd0 := ENNReal.toReal_nonneg (a := δ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `(a+b)/(3a+2b) ≤ (1+ε)/(3+2ε)` when `b ≤ ε a`. -/
theorem mix_le_of_le (a b ε : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) (hεt : ε ≠ ⊤)
    (h : b ≤ ε * a) : (a + b) / (3 * a + 2 * b) ≤ (1 + ε) / (3 + 2 * ε) := by
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul] at h'
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by simp [ha]))
    (ENNReal.div_ne_top (by finiteness) (by simp)), ENNReal.toReal_div, ENNReal.toReal_div]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha hat
  have hb0 := ENNReal.toReal_nonneg (a := b)
  have he0 := ENNReal.toReal_nonneg (a := ε)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

section Priced
variable (n : ℕ) {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
include hU

/-- **Early-label Beauty, relative to the full-history single test.** In the mixture of the
label-blind pair test and the *full-history* single test, both weighted by `2^{-KU}`, the answer
is at least `(1 + 2^{-c})/(3 + 2·2^{-c})`, `c` depending only on `U`. The bound is relative to
that single test: the cheap label test `start [room A]` also matches only the `A`-copy, and
with it included the answer tends to `1/3` for complex content (`earlyC_thirder`). -/
theorem earlyBeauty_priced : ∃ c : ℕ, ∀ wB : ℝ≥0∞,
    (1 + 2⁻¹ ^ c) / (3 + 2 * 2⁻¹ ^ c) ≤
      post prior (population n earlyLife)
        (earlyTargets n (testWeight U (Test.rest [Signal.validate]))
          (testWeight U (Test.start (earlyLife true))) wB) (earlyLife true) headsEv := by
  obtain ⟨c, hc⟩ := testWeight_rest_ge hU
  refine ⟨c, fun wB => ?_⟩
  have h := hc (earlyLife true)
  simp only [earlyLife, List.tail_cons] at h
  rw [earlyBeauty_mix]
  refine (mix_ge_of_le _ _ _ (testWeight_pos hU _) (testWeight_ne_top U _)
    (testWeight_ne_top U _) (by finiteness) h).trans_eq ?_
  congr 1 <;> rw [earlyLife] <;> ring

/-- **Told Sailor's child, priced by complexity.** The token test `Test.told` has a fixed
weight. Whenever the single-history test weighs at most `δ⁻¹` times it, the answer is at least
`(1 + δ)/(3 + 2δ)`. The weight comparison is a hypothesis (see `testWeight_finite` for why it
is expected for long lives). -/
theorem told_priced (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (h : δ * testWeight U (Test.start (toldLife true)) ≤ testWeight U Test.told) :
    (1 + δ) / (3 + 2 * δ) ≤
      post prior (population n toldLife)
        (censusMix ![testWeight U (Test.start (toldLife true)), testWeight U Test.told]
          ![select (population n toldLife) (startsWith (toldLife true)),
            select (population n toldLife) toldPred]) (toldLife true) headsEv := by
  rw [told_mix_full]
  exact mix_ge_of_le _ _ _ (testWeight_pos hU _) (testWeight_ne_top U _) (testWeight_ne_top U _)
    hδ h

/-- **Untold Sailor's child, priced by complexity, under the one hypothesis that separates
it from the told child**: every test matching both lives costs at least `log₂(1/ε)` bits more
than the child's own history (`hpair`). That is a *lower* bound on complexity, which
`SOA.Solomonoff.Complexity` does not provide; it is the claim that the cheapest description
of the pair must encode both lives. Under it the answer is at most `(1 + ε)/(3 + 2ε)`. -/
theorem untold_priced (ε : ℝ≥0∞) (hε : ε ≠ ⊤) (t : Test)
    (hA : t.eval (sailorLife true) = true) (hB : t.eval (sailorLife false) = true)
    (hX : t.eval [Signal.elsewhere] = false)
    (hpair : testWeight U t ≤ ε * testWeight U (Test.start (sailorLife true))) :
    post prior (population n sailorLife)
      (censusMix ![testWeight U (Test.start (sailorLife true)), testWeight U t]
        ![select (population n sailorLife) (startsWith (sailorLife true)),
          select (population n sailorLife) t.eval]) (sailorLife true) headsEv ≤
      (1 + ε) / (3 + 2 * ε) := by
  rw [sailor_pair_mix n t.eval hA hB hX]
  exact mix_le_of_le _ _ _ (testWeight_pos hU _) (testWeight_ne_top U _) hε hpair

end Priced

/-! ## Families of shared contents: early and late labels against particular test mixtures -/

/-- **Two tests, general form.** A single test `φ₁` matching only the `A`-life and a pair test
`φ₂` matching both lives (neither matching a bystander), weights `a`, `b`:
`P(H | life true) = (a + b)/(3a + 2b)`. -/
theorem post_two_tests (n : ℕ) (life : Bool → List Signal) (φ₁ φ₂ : List Signal → Bool)
    (h1A : φ₁ (life true) = true) (h1B : φ₁ (life false) = false)
    (h1X : φ₁ [Signal.elsewhere] = false) (h2A : φ₂ (life true) = true)
    (h2B : φ₂ (life false) = true) (h2X : φ₂ [Signal.elsewhere] = false)
    (hpB : startsWith (life true) (life false) = false)
    (hpX : startsWith (life true) [Signal.elsewhere] = false) (a b : ℝ≥0∞) :
    post prior (population n life)
      (censusMix ![a, b] ![select (population n life) φ₁, select (population n life) φ₂])
      (life true) headsEv = (a + b) / (3 * a + 2 * b) := by
  have hpA : startsWith (life true) (life true) = true := by simp [startsWith]
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, Set.indicator_apply, Set.mem_ofPred_eq, ssaWeight_population,
    card_select_population, aliveIn, beq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, h1A, hpA, Bool.and_self, and_true, beq_false, h1B, hpB,
    Bool.false_eq_true, and_false, ↓reduceIte, add_zero, h1X, hpX, Nat.cast_ite,
    Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.sum_ite_irrel, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, or_true, inv_one, Finset.sum_singleton,
    or_false, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert, mul_one, h2A,
    h2B, Bool.and_false, h2X, Nat.cast_add]
  exact orbit_algebra a b

/-- Early-label Beauty with shared content `c`: the label, then `c`. -/
def earlyC (c : List Signal) (r : Bool) : List Signal := Signal.room r :: c

/-- **Early label, with the cheap label test.** Adding the single test `start [room A]`
(weight `W`) to the label-blind pair test `rest c` (weight `b`): `(W + b)/(3W + 2b)`. -/
theorem earlyC_mix (n : ℕ) (c : List Signal) (hc : c ≠ []) (W b : ℝ≥0∞) :
    post prior (population n (earlyC c))
      (censusMix ![W, b] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.rest c).eval]) (earlyC c true) headsEv =
      (W + b) / (3 * W + 2 * b) := by
  refine post_two_tests n (earlyC c) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W b <;>
    simp [earlyC, Test.eval, Test.start, Test.rest, restIs, startsWith, hc.symm]

/-- **Early-label Beauty tends to the thirder answer for complex content.** For every `δ > 0`,
all but finitely many shared contents give `P(H | h_A) ≤ (1 + δ)/(3 + 2δ)` (which tends to `1/3`
as `δ → 0`), because the label test `start [room A]` has fixed weight while, by Kraft, the pair
test `rest c` is light for all but finitely many `c`. -/
theorem earlyC_thirder {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (n : ℕ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδt : δ ≠ ⊤) :
    {c : List Signal | c ≠ [] ∧ (1 + δ) / (3 + 2 * δ) <
      post prior (population n (earlyC c))
        (censusMix ![testWeight U (Test.start [Signal.room true]), testWeight U (Test.rest c)]
          ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
            select (population n (earlyC c)) (Test.rest c).eval])
          (earlyC c true) headsEv}.Finite := by
  have hW0 := testWeight_pos hU (Test.start [Signal.room true])
  have hWt := testWeight_ne_top U (Test.start [Signal.room true])
  refine ((testWeight_finite U (ε := δ * testWeight U (Test.start [Signal.room true]))
    (mul_ne_zero hδ hW0)).preimage (f := Test.rest)
    (fun x _ y _ h => Sum.inl_injective (Sum.inr_injective h))).subset ?_
  rintro c ⟨hc, hlt⟩
  rw [earlyC_mix n c hc] at hlt
  by_contra hle
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hle
  exact absurd (mix_le_of_le _ _ _ hW0 hWt hδt hle.le) (not_le.mpr hlt)

/-- Late-label Beauty with shared content `validate :: d`: the content, then the label. -/
def lateC (d : List Signal) (r : Bool) : List Signal := Signal.validate :: d ++ [Signal.room r]

/-- The contents a test could single out. -/
def Test.candidates : Test → List (List Signal)
  | .inl g => [g.dropLast.tail]
  | .inr (.inl e) => [e.dropLast]
  | .inr (.inr (.inl (g, g'))) => [g.dropLast.tail, g'.dropLast.tail]
  | .inr (.inr (.inr _)) => []

theorem eq_of_prefix_concat {g L : List Signal} {x y : Signal}
    (h1 : g <+: L ++ [x]) (h2 : ¬ g <+: L ++ [y]) : g = L ++ [x] := by
  rcases List.prefix_concat_iff.mp h1 with h | h
  · exact h
  · exact absurd (h.trans (List.prefix_append L [y])) h2

/-- **Every test in our language that matches exactly one late-label copy encodes the
content**: `d` is among the test's candidates. (The told token matches both or neither.) -/
theorem lateC_single_determines (d : List Signal) (t : Test)
    (hA : t.eval (lateC d true) = true) (hB : t.eval (lateC d false) = false) :
    d ∈ t.candidates := by
  have key : ∀ g : List Signal, startsWith g (lateC d true) = true →
      startsWith g (lateC d false) = false → g.dropLast.tail = d := by
    intro g h1 h2
    have := eq_of_prefix_concat (L := Signal.validate :: d) (of_decide_eq_true h1)
      (of_decide_eq_false h2)
    rw [this, List.dropLast_concat, List.tail_cons]
  rcases t with g | e | ⟨g, g'⟩ | u
  · exact List.mem_singleton.mpr (key g hA hB).symm
  · have h := of_decide_eq_true hA
    simp only [lateC, List.cons_append, List.tail_cons] at h
    subst h
    simp [Test.candidates]
  · simp only [Test.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hA hB
    rcases hA with h | h
    · simp [Test.candidates, key g h hB.1]
    · simp [Test.candidates, key g' h hB.2]
  · have : toldPred (lateC d true) = toldPred (lateC d false) := by simp [toldPred, lateC]
    simp only [Test.eval] at hA hB
    rw [this, hB] at hA
    exact absurd hA Bool.false_ne_true

/-- **Late label: single-copy tests are as light as the content is complex.** For `ε > 0`, only
finitely many contents `d` admit a test of weight `≥ ε` that matches exactly one late copy. -/
theorem lateC_single_finite (U : SOA.Solomonoff.MonoMachine Test) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    {d : List Signal | ∃ t : Test, t.eval (lateC d true) = true ∧
      t.eval (lateC d false) = false ∧ ε ≤ testWeight U t}.Finite := by
  refine ((testWeight_finite U hε).biUnion fun t _ => (t.candidates.finite_toSet)).subset ?_
  rintro d ⟨t, hA, hB, hw⟩
  exact Set.mem_biUnion hw (lateC_single_determines d t hA hB)

/-- **Late label: the pair test costs at most a constant more than the content.**
`start (validate :: d)` is a computable function of `d`. -/
theorem lateC_pair_ge {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (V : SOA.Solomonoff.MonoMachine (List Signal)) :
    ∃ c : ℕ, ∀ d, 2⁻¹ ^ c * SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU V d) ≤
      testWeight U (Test.start (Signal.validate :: d)) := by
  obtain ⟨c, hc⟩ := hU.KU_map_le (U := V) (fun d => Test.start (Signal.validate :: d))
    (Primrec.sumInl.comp (Primrec.list_cons.comp (Primrec.const _) Primrec.id)).to_comp
  exact ⟨c, fun d => by
    rw [testWeight, ← twoPowNeg_add_nat]; exact SOA.Solomonoff.twoPowNeg_antitone (hc d)⟩

/-- Read the content off a prefix or rest test. -/
def Test.decode : Test → List Signal
  | .inl g => g.reverse.tail.reverse.tail
  | .inr (.inl e) => e.reverse.tail.reverse
  | _ => []

theorem Test.computable_decode : Computable Test.decode := by
  refine (Primrec.sumCasesOn Primrec.id
    ((Primrec.list_tail.comp (Primrec.list_reverse.comp (Primrec.list_tail.comp
      (Primrec.list_reverse.comp Primrec.snd)))).to₂)
    ((Primrec.sumCasesOn Primrec.snd
      ((Primrec.list_reverse.comp (Primrec.list_tail.comp
        (Primrec.list_reverse.comp Primrec.snd))).to₂)
      ((Primrec.const []).to₂)).to₂)).to_comp.of_eq fun t => ?_
  rcases t with g | e | t <;> rfl

/-- **Late label: the full-history single test is no heavier than the content, up to a
constant.** -/
theorem lateC_single_le (V : SOA.Solomonoff.MonoMachine (List Signal))
    (hV : SOA.Solomonoff.Universal V) (U : SOA.Solomonoff.MonoMachine Test) :
    ∃ c : ℕ, ∀ d, 2⁻¹ ^ c * testWeight U (Test.start (lateC d true)) ≤
      SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU V d) := by
  obtain ⟨c, hc⟩ := hV.KU_map_le (U := U) Test.decode Test.computable_decode
  refine ⟨c, fun d => ?_⟩
  have h := hc (Test.start (lateC d true))
  have e : Test.decode (Test.start (lateC d true)) = d := by
    simp [Test.decode, Test.start, lateC, List.reverse_append]
  rw [e] at h
  rw [testWeight, ← twoPowNeg_add_nat]
  exact SOA.Solomonoff.twoPowNeg_antitone h

/-- **Late-label Beauty stays away from the thirder answer, uniformly in the content.** With
the shared-prefix pair test and the full-history single test priced by `KU`, there is a
constant `c` (depending only on the machines) with `(1 + 2^{-c})/(3 + 2·2^{-c}) ≤ P(H | h_A)`
for every content. Contrast `earlyC_thirder`. -/
theorem lateC_priced {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    {V : SOA.Solomonoff.MonoMachine (List Signal)} (hV : SOA.Solomonoff.Universal V) (n : ℕ) :
    ∃ c : ℕ, ∀ d : List Signal, (1 + 2⁻¹ ^ c) / (3 + 2 * 2⁻¹ ^ c) ≤
      post prior (population n (lateC d))
        (censusMix ![testWeight U (Test.start (lateC d true)),
            testWeight U (Test.start (Signal.validate :: d))]
          ![select (population n (lateC d)) (Test.start (lateC d true)).eval,
            select (population n (lateC d)) (Test.start (Signal.validate :: d)).eval])
        (lateC d true) headsEv := by
  obtain ⟨c₁, h₁⟩ := lateC_single_le V hV U
  obtain ⟨c₂, h₂⟩ := lateC_pair_ge hU V
  refine ⟨c₁ + c₂, fun d => ?_⟩
  have hlast : ∀ r r', (startsWith (lateC d r) (lateC d r') = true) ↔ r = r' := by
    intro r r'
    constructor
    · intro h
      have := (of_decide_eq_true h).eq_of_length (by simp [lateC])
      simpa [lateC] using this
    · rintro rfl; exact decide_eq_true List.prefix_rfl
  rw [post_two_tests n (lateC d) _ _ (by simp [Test.eval, Test.start, startsWith])
    (by simpa [Test.eval, Test.start] using (hlast true false).not.mpr (by simp))
    (by simp [Test.eval, Test.start, startsWith, lateC])
    (by simp [Test.eval, Test.start, startsWith, lateC])
    (by simp [Test.eval, Test.start, startsWith, lateC])
    (by simp [Test.eval, Test.start, startsWith])
    (by simpa using (hlast true false).not.mpr (by simp))
    (by simp [startsWith, lateC])]
  refine mix_ge_of_le _ _ _ (testWeight_pos hU _) (testWeight_ne_top U _)
    (testWeight_ne_top U _) (by finiteness) ?_
  calc 2⁻¹ ^ (c₁ + c₂) * testWeight U (Test.start (lateC d true))
      = 2⁻¹ ^ c₂ * (2⁻¹ ^ c₁ * testWeight U (Test.start (lateC d true))) := by ring
    _ ≤ 2⁻¹ ^ c₂ * SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU V d) := by gcongr; exact h₁ d
    _ ≤ _ := h₂ d

/-! ## Instances and checks -/

/-- With no bystanders (`n = 0`) the null target already gives the untold Sailor's child
`1/2`: the thirder answer also needs the shared null prefix to be diluted (`sailor_null`). -/
example : post prior (population 0 sailorLife) (censusTarget (population 0 sailorLife) [])
    (sailorLife true) headsEv = 2⁻¹ := by
  rw [sailor_null]
  norm_num
  rw [div_eq_mul_inv, mul_comm, inv_four_mul_two]

/-- The bound `2/5` of `early_orbit_mix_le` is attained (orbit as cheap as the single target). -/
example : post prior (population 3 earlyLife)
      (censusMix ![1, 1] ![select (population 3 earlyLife) (startsWith (earlyLife true)),
        select (population 3 earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv = 2 / 5 := by
  rw [early_orbit_mix]; norm_num

/-- Negative check: with the orbit absent the answer is the thirder `1/3`, not `2/5`. -/
example : post prior (population 3 earlyLife)
      (censusMix ![1, 0] ![select (population 3 earlyLife) (startsWith (earlyLife true)),
        select (population 3 earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv ≠ 2 / 5 := by
  rw [early_orbit_mix]
  norm_num
  intro h
  have := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div] at this

/-- The four-world Beauty population without bystanders, ordered rooms. -/
def beauty0 : Population World Bool Signal :=
  ⟨fun w r => aliveIn 0 w (.inl r), fun _ r => lateLife r⟩

/-- The first-match bridge at the shared history: somebody always has it, so the existential
answer is the prior `1/2`. -/
example :
    post prior beauty0 (firstTarget beauty0 [Signal.validate]) [Signal.validate] headsEv = 2⁻¹ := by
  rw [post_firstTarget_self _ _ _ _ (Set.toFinite _).measurableSet, existPost]
  have : {w : World | (matching beauty0 [Signal.validate] w).Nonempty} = Set.univ := by
    ext ⟨c, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨r, by cases c <;> cases r <;> decide⟩
  rw [this, Set.inter_univ, ← setLIntegral_one, ← setLIntegral_one, setLIntegral_prior,
    setLIntegral_prior]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply, headsEv,
    Set.mem_ofPred_eq, Set.mem_univ, ↓reduceIte, Bool.false_eq_true, add_zero]
  rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num), one_add_one_eq_two,
    two_add_two_eq_four, div_eq_mul_inv, mul_comm, inv_four_mul_two]

#print axioms post_censusBridge
#print axioms post_predCensus
#print axioms post_predHalt
#print axioms post_firstTarget_self
#print axioms post_censusMix
#print axioms lateBeauty_shared
#print axioms lateBeauty_full
#print axioms lateBeauty_evidence
#print axioms lateBeauty_mix
#print axioms lateBeauty_pre_eq_post
#print axioms early_null
#print axioms early_full
#print axioms early_halt
#print axioms early_orbit
#print axioms early_orbit_mix
#print axioms early_orbit_mix_le
#print axioms early_evidence
#print axioms told_shared
#print axioms told_single
#print axioms told_mix
#print axioms earlyBeauty_mix
#print axioms late_eq_early
#print axioms sailor_rest_not_pair
#print axioms sailor_rest
#print axioms sailor_null
#print axioms sailor_pair_mix
#print axioms testWeight_rest_ge
#print axioms testWeight_finite
#print axioms earlyBeauty_priced
#print axioms told_priced
#print axioms untold_priced
#print axioms post_two_tests
#print axioms earlyC_mix
#print axioms earlyC_thirder
#print axioms lateC_single_determines
#print axioms lateC_single_finite
#print axioms lateC_pair_ge
#print axioms lateC_single_le
#print axioms lateC_priced

/-! ## Mixture dependence (from the independent audit, checks L1 and E1)

L1. Late label with one cheap, content-free single-copy test ("my last observation is the
room-A plaque", outside the repo's `Test` language) against the shared-prefix pair test: the
same `(W + b)/(3W + 2b)` as `earlyC_mix`. With `W` fixed and `b = 2^{-K}` of the content, the
Kraft argument of `earlyC_thirder` applies verbatim, so late label also goes thirder. The
early/late asymmetry is a property of the prefix-based test language. -/

def lastIsA (s : List Signal) : Bool := decide (s.getLast? = some (Signal.room true))

theorem late_lastIsA_mix (n : ℕ) (d : List Signal) (W b : ℝ≥0∞) :
    post prior (population n (lateC d))
      (censusMix ![W, b] ![select (population n (lateC d)) lastIsA,
        select (population n (lateC d)) (startsWith (Signal.validate :: d))])
      (lateC d true) headsEv = (W + b) / (3 * W + 2 * b) := by
  have hlast : startsWith (lateC d true) (lateC d false) = false := by
    simp only [startsWith, decide_eq_false_iff_not]
    intro h
    have := h.eq_of_length (by simp [lateC])
    simp [lateC] at this
  refine post_two_tests n (lateC d) _ _ ?_ ?_ ?_ ?_ ?_ ?_ hlast ?_ W b
  · simp only [lastIsA, lateC, decide_eq_true_eq, List.getLast?_concat]
  · simp only [lastIsA, lateC, decide_eq_false_iff_not, List.getLast?_concat]; simp
  · simp [lastIsA]
  · simp [startsWith, lateC]
  · simp [startsWith, lateC]
  · simp [startsWith]
  · simp [startsWith, lateC]

/-- Concretely: equal weights give 2/5, and the pair test absent gives 1/3, for every content. -/
example (n : ℕ) (d : List Signal) :
    post prior (population n (lateC d))
      (censusMix ![1, 0] ![select (population n (lateC d)) lastIsA,
        select (population n (lateC d)) (startsWith (Signal.validate :: d))])
      (lateC d true) headsEv = 3⁻¹ := by
  rw [late_lastIsA_mix]; norm_num

/-! E1. Early label, inside the repo's own `Test` language: `Test.both [room A] [room B]`
("my first observation is a room plaque") matches both copies and no bystander, encodes no
content, and has fixed cost. Against the label test it gives `(W + W')/(3W + 2W')` with both
weights independent of the content, so the answer stays a fixed amount above 1/3 for every
content: `earlyC_thirder`'s mixture omits it. -/

theorem early_both_mix (n : ℕ) (c : List Signal) (W W' : ℝ≥0∞) :
    post prior (population n (earlyC c))
      (censusMix ![W, W'] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.both [Signal.room true] [Signal.room false]).eval])
      (earlyC c true) headsEv = (W + W') / (3 * W + 2 * W') := by
  refine post_two_tests n (earlyC c) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W W' <;>
    simp [Test.eval, Test.start, Test.both, startsWith, earlyC]

/-- Same weights: 2/5 for every content, never tending to 1/3. -/
example (n : ℕ) (c : List Signal) :
    post prior (population n (earlyC c))
      (censusMix ![1, 1] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.both [Signal.room true] [Signal.room false]).eval])
      (earlyC c true) headsEv = 2 / 5 := by
  rw [early_both_mix]; norm_num

end SOA.ContentAddressed
