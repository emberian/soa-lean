import SOA.General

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
  `φ = startsWith g`, SSA over "observers sharing my history up to `g`".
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
* Early label / untold Sailor's child (`earlyLife r = [room r, validate]`): target "null
  history" (shared with the bystanders) gives `(n+2)/(3n+4)` (`early_null`), target "own
  place" `1/3` (`early_full`, halting version `early_halt`), the §1.8 orbit `{h_A, f h_A}`
  `1/2` (`early_orbit`). Single target (`a`) plus orbit (`b`): `(a + b)/(3a + 2b)`
  (`early_orbit_mix`); at most `2/5` *if* the pair test costs at least as much as the single
  test (`early_orbit_mix_le`, a conditional). Likelihoods of `h_A`: `3/4` single, `1/2` pair
  (`early_evidence`), so the posterior odds pair : single are `(2/3)(b/a)`.
* **Order invariance** (`late_eq_early`): price each bridge by its test. Early-label Beauty
  with the label-blind pair test `restIsShared` and the two full histories gives
  `(w_P + w_A)/(2w_P + 3w_A)` (`earlyBeauty_mix`), the same function of the weights as
  late-label Beauty (`lateBeauty_mix`). With equal weights the order in which the label arrives
  is irrelevant. This supports Armstrong's §1.8 *answer* (same as §1.6) by a mechanism other
  than his condition 4.
* Told Sailor's child (`toldLife r = [room r, told, validate]`): the predicate "has been
  told who the father is" gives `1/2` (`told_shared`); mixed with the single target,
  `(a + c)/(3a + 2c)` (`told_mix`).

The weights `a i` stand for `2^{-K(test)}`; nothing here computes `K`. Every comparison between
weights (such as `b ≤ a` in `early_orbit_mix_le`) is a hypothesis.

## Verdict

SOA via predicate bridges is a halfer to the extent that there is a cheap test matching exactly
the copies that share your non-indexical content (`post_predCensus`, the mixtures above). The
untold Sailor's children have no cheap pair test, and their shared null prefix is diluted by
bystanders (`early_null`): thirder-leaning. Told Sailor's children have one ("told the father
is #ID", `told_shared`, `told_mix`): halfer-leaning, which diverges from Armstrong's own
thirder verdict for the Sailor's child.

Reference: S. Armstrong, *Stream of Observations Assumption* (LessWrong, 2026-11-29), §1.6–1.8,
saved in `source/post.md`.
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
  deriving DecidableEq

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

/-- Figure 3 / the Sailor's child: the place first, then validation. -/
def earlyLife (r : Bool) : List Signal := [Signal.room r, Signal.validate]

/-- The Sailor's child who is told "your father is sailor #ID" before validating. -/
def toldLife (r : Bool) : List Signal := [Signal.room r, Signal.told, Signal.validate]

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

/-- Sailor's child (or early-label Beauty), target = the null history before the divergence,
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

/-- **Order invariance for predicate bridges.** Price each bridge by its test. Late-label
Beauty has the tests {shared pre-label prefix, full `A` history, full `B` history}; early-label
Beauty has {label-blind "the rest is the shared content", full `A`, full `B`}. Both have one
test matching the two copies and two matching one copy each, so with equal weights
(`w_shared = w_pair`) the two posteriors on heads agree: the order in which the label arrives
is irrelevant. -/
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
  simp only [toldLife, ssaWeight_population, toldPred, startsWith, card_select_population,
    aliveIn, Bool.not_true, BEq.rfl, Bool.or_true, List.mem_cons, reduceCtorEq,
    List.not_mem_nil, or_self, or_false, or_true, decide_true, List.prefix_rfl,
    Bool.and_self, and_self, ↓reduceIte, beq_false, Bool.or_self, Bool.false_eq_true,
    List.cons_prefix_cons, Signal.room.injEq, Bool.true_eq_false, and_true, decide_false,
    Bool.and_false, add_zero, List.prefix_nil, Nat.cast_one, inv_one, mul_one, beq_true,
    and_false, CharP.cast_eq_zero, zero_add, Bool.not_false, Bool.or_false, Nat.reduceAdd,
    Nat.cast_ofNat, one_mul, one_div, inv_inj]
  rw [ENNReal.inv_two_add_inv_two, one_add_one_eq_two]

/-- The told child, target = own childhood `[room A]`: **thirder**. -/
theorem told_single :
    post prior (population n toldLife) (censusTarget (population n toldLife) [Signal.room true])
      (toldLife true) headsEv = 3⁻¹ := by
  rw [censusTarget, post_predCensus, ssaPost, post_heads]
  simp only [toldLife, ssaWeight_population, startsWith, card_select_population, aliveIn,
    Bool.not_true, BEq.rfl, Bool.or_true, List.cons_prefix_cons, List.nil_prefix,
    and_self, decide_true, List.prefix_rfl, Bool.and_self, ↓reduceIte, beq_false,
    Bool.or_self, Bool.false_eq_true, Signal.room.injEq, Bool.true_eq_false, and_true,
    decide_false, add_zero, reduceCtorEq, List.prefix_nil, Nat.cast_one, inv_one, mul_one,
    beq_true, and_false, CharP.cast_eq_zero, ENNReal.inv_zero, zero_mul, Bool.not_false,
    Bool.or_false, one_div, inv_inj]
  norm_num

/-- (H3) Mixture of the single target (weight `a`) and the "told" predicate (weight `c`):
`(a + c)/(3a + 2c)`. With `K(told) ≤ K(single) + O(1)` the halfer part is not suppressed. -/
theorem told_mix (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith [Signal.room true]),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c) := by
  rw [post_censusMix _ _ _ _ _ (fun _ => measurable_of_countable _)]
  simp only [evidence, setLIntegral_prior, lintegral_prior, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [headsEv, toldLife, Set.indicator_apply, Set.mem_ofPred_eq,
    ssaWeight_population, startsWith, card_select_population, aliveIn, beq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.cons_prefix_cons,
    List.nil_prefix, and_self, decide_true, List.prefix_rfl, Bool.and_self, and_true,
    beq_false, Signal.room.injEq, Bool.true_eq_false, decide_false, Bool.false_eq_true,
    and_false, ↓reduceIte, add_zero, reduceCtorEq, List.prefix_nil, Nat.cast_ite,
    Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Fintype.univ_bool, Finset.sum_ite_irrel, Finset.mem_singleton, not_false_eq_true,
    Finset.sum_insert, or_true, inv_one, Finset.sum_singleton, or_false,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_insert, mul_one, toldPred,
    List.mem_cons, List.not_mem_nil, or_self, Bool.and_false, Nat.cast_add]
  exact orbit_algebra a c

end Told

/-! ## Instances and checks -/

/-- Condition 4 is not necessary for a near-halfer answer: with no bystanders (`n = 0`) the
cheapest target, the null history before the divergence, already gives the Sailor's child
`1/2`. What makes the Sailor's child a thirder is that the shared prefix is shared with many
others (`early_null`), i.e. dilution, not the complexity of `f`. -/
example : post prior (population 0 earlyLife) (censusTarget (population 0 earlyLife) [])
    (earlyLife true) headsEv = 2⁻¹ := by
  rw [early_null]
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

end SOA.ContentAddressed
