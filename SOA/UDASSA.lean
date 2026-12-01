import SOA.Solomonoff.Decomposition

/-!
# UDASSA: the universal distribution over observer-moments

UDASSA ("UD + ASSA") is due to Wei Dai; the primary write-up used here is Hal Finney's *Summary
of UDASSA* (`finney.org/~hal/udassa/summary1.html`, archived; local copy
`source/canon/udassa/summary1.txt`). Finney: "Under the UD, the measure of a bit string is the
probability that a given Universal Turing Machine … will output that bit string, when given a
random program as input"; the ASSA "says that you should think of the OM [observer-moment] you are
presently experiencing as being randomly selected from among all OMs in the universe"; and the
main contribution to an observer's measure comes from programs with "two parts. The first part
creates a universe … and the second part selects the observer for output". On the definition of
the ASSA see also Wei Dai, *how to define ASSA*, everything-list, 2007-10-05
(`source/canon/udassa/weidai-2007-10-05.txt`): "reason as if your current observer-moment was
randomly selected from a distribution that is shared by everyone".

## In the bridge language

UDASSA is the bridge construction with **observer-moments** `(o, t)` in place of observers: a
moment bridge `b : Bridge W (O × T)` gives the program weight of naming moment `(o, t)` in world
`w`, and a moment *is* its content `content (o, t)`, so the kernel is "the content equals `m`"
(`momentKernel`). `udassaJoint` is then literally `General.joint` over moments. SOA instead
outputs the observer's whole **stream** and conditions on its beginning `h`
(`General.joint` with `streamKernel`).

## Main results

* `udassa_clock_eq`, `udassaPost_clock_eq_post`: **when a moment is located by a clock**
  (the moment bridge is an observer bridge times a code `τ t` for the time, independent of the
  world and the observer) **and a moment's content is the observer's history so far** (each
  observer has one deterministic, world-independent life `life o`), the UDASSA measure of the
  current moment `h` is `τ |h|` times SOA's stream measure of `h`. The factor `τ |h|` depends on
  `h`, so the two measures are not proportional as functions of `h`; what agrees is the
  posterior over worlds given a fixed `h`.
* Census-versus-address facts, one hand-picked bridge per side (**not** differences between
  UDASSA and SOA as theories):
  * `longevity_soa`, `longevity_udassa`: SOA with one address per observer gives `1/2`; UDASSA
    with a census over each observer's moments (`momentCensus`) gives `1/3`. UDASSA with
    `momentAddress` (weight `1` per moment) on the same contents gives `1/2`
    (`longevity_udassa_address`).
  * `forgetful_soa`, `forgetful_udassa`, `forgetful_udassa_memory`: with memoryless moments,
    UDASSA with `momentAddress` gives tails `2/3`; SOA here, with *one* tails stream, gives
    `1/2`; UDASSA with memory-carrying moments gives `1/2`. On the same memoryless contents a
    census over moments gives `1/2` (`forgetful_udassa_census`) and a prefix code for the time
    gives `3/5` (`forgetful_udassa_prefixClock`). `forgetful_soa` models tails by one stream,
    unlike `SOA.Forgetful`, which gives tails two streams `(T, Mon)`, `(T, Tue)`.
  A real comparison of the theories needs the same bridge family on both sides.
* `M_composite_eq_udassaPrefix`, `Universal.dominates_udassaPrefix`: Finney's two-part
  programs are `SOA.Solomonoff.Decomposition`'s composite machines with observer type `O × T`;
  their semimeasure is the joint with "the content begins with `m`" (`prefixKernel`), not
  `udassaJoint`. The two agree when no moment's content strictly extends `m`
  (`prefixKernel_eq_momentKernel`); that fails for `clockContent`
  (`clockContent_not_prefix_free`), and on the longevity example the machine side gives `1/2`,
  not `longevity_udassa`'s `1/3` (`longevity_prefixKernel`). Finney's UD is the probability of
  *exact* output, so these composite machines are a prefix-kernel variant of it, not the UD
  itself. Every universal machine dominates them.

What is not formalised: the ASSA's step from measure to subjective probability is the same
normalisation as `General.post`; the "next moment" reading (Wei Dai's definition 2) has no
counterpart in UDASSA's measure, whereas SOA's stream semimeasure gives predictions by
conditioning.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.UDASSA

/-- Closes numeric goals in `ℝ≥0∞` built from numerals, `+`, `*`, `⁻¹`, `/`, via `ℝ`. -/
local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

variable {W O T α : Type*} [MeasurableSpace W] [Fintype O] [Fintype T] [DecidableEq α]

/-- An observer-moment is its content: weight `1` on the content `m`, if the moment exists
(`content x = some m`). -/
def momentKernel (content : O × T → Option (List α)) (x : O × T) (m : List α) : ℝ≥0∞ :=
  if content x = some m then 1 else 0

/-- **The UDASSA measure** of "the current moment's content is `m`, and the world lies in `E`":
the moment bridge weight of all moments with content `m`. -/
noncomputable def udassaJoint (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) : ℝ≥0∞ :=
  General.joint μ b (momentKernel content) m E

/-- The ASSA posterior over worlds given the current moment. -/
noncomputable def udassaPost (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) : ℝ≥0∞ :=
  General.post μ b (momentKernel content) m E

theorem udassaPost_eq (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) :
    udassaPost μ b content m E = udassaJoint μ b content m E / udassaJoint μ b content m Set.univ :=
  rfl

/-- SOA's kernel: the observer's stream begins with `h`. -/
def streamKernel (life : O → List α) (o : O) (h : List α) : ℝ≥0∞ :=
  if h <+: life o then 1 else 0

/-! ## Clock-located, memory-carrying moments: same posterior over worlds -/

/-- Moment `(o, t)` exists while `t ≤ |life o|`, and its content is the history so far. -/
def clockContent {N : ℕ} (life : O → List α) (x : O × Fin (N + 1)) : Option (List α) :=
  if x.2.val ≤ (life x.1).length then some ((life x.1).take x.2) else none

/-- The moment bridge that names the observer with `b` and the time with a code of weight
`τ t`. -/
noncomputable def clockBridge {N : ℕ} (b : General.Bridge W O) (τ : Fin (N + 1) → ℝ≥0∞) :
    General.Bridge W (O × Fin (N + 1)) :=
  ⟨fun w x => b.sel w x.1 * τ x.2⟩

omit [MeasurableSpace W] [Fintype O] in
theorem sum_clock {N : ℕ} (life : O → List α) (τ : Fin (N + 1) → ℝ≥0∞) (o : O) {h : List α}
    (hN : h.length ≤ N) :
    ∑ t : Fin (N + 1), τ t * momentKernel (clockContent life) (o, t) h =
      τ ⟨h.length, Nat.lt_succ_of_le hN⟩ * streamKernel life o h := by
  rw [sum_eq_single ⟨h.length, Nat.lt_succ_of_le hN⟩]
  · simp only [momentKernel, clockContent, streamKernel]
    by_cases hp : h <+: life o
    · have e : (life o).take h.length = h := (List.prefix_iff_eq_take.1 hp).symm
      simp [hp.length_le, e, hp]
    · have hn : ¬ (h.length ≤ (life o).length ∧ (life o).take h.length = h) :=
        fun ⟨_, e⟩ => hp (e ▸ List.take_prefix _ _)
      simp only [hp]
      split_ifs with hl hc <;> simp_all
  · intro t _ ht
    simp only [momentKernel, clockContent]
    split_ifs with hl hc
    · exfalso; apply ht
      have := congrArg List.length (Option.some.inj hc)
      rw [List.length_take, min_eq_left hl] at this
      exact Fin.ext this
    all_goals simp_all
  · simp

/-- **UDASSA with a clock is SOA times `τ |h|`.** If the moment bridge names the observer
with an SOA bridge `b` and the time with a world- and observer-independent code `τ`, and a
moment's content is the history so far of a deterministic world-independent life, the UDASSA
measure of the current moment `h` is `τ |h|` times SOA's measure of the stream beginning `h`.
The factor varies with `h`; only the posterior over worlds at a fixed `h` agrees
(`udassaPost_clock_eq_post`). -/
theorem udassa_clock_eq {N : ℕ} (μ : Measure W) (b : General.Bridge W O)
    (τ : Fin (N + 1) → ℝ≥0∞) (hτ : ∀ t, τ t ≠ ⊤) (life : O → List α) {h : List α}
    (hN : h.length ≤ N) (E : Set W) :
    udassaJoint μ (clockBridge b τ) (clockContent life) h E =
      τ ⟨h.length, Nat.lt_succ_of_le hN⟩ * General.joint μ b (streamKernel life) h E := by
  rw [udassaJoint, General.joint, General.joint, ← lintegral_const_mul' _ _ (hτ _)]
  refine lintegral_congr fun w => ?_
  simp only [clockBridge, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_left_comm, ← sum_clock life τ o hN, mul_sum]
  refine sum_congr rfl fun t _ => by ring

/-- **The ASSA posterior with a clock is SOA's posterior** (for a fixed current moment `h`;
deterministic world-independent lives, world- and observer-independent time code). -/
theorem udassaPost_clock_eq_post {N : ℕ} (μ : Measure W) (b : General.Bridge W O)
    (τ : Fin (N + 1) → ℝ≥0∞) (hτ : ∀ t, τ t ≠ ⊤) (life : O → List α) {h : List α}
    (hN : h.length ≤ N) (hτ0 : τ ⟨h.length, Nat.lt_succ_of_le hN⟩ ≠ 0) (E : Set W) :
    udassaPost μ (clockBridge b τ) (clockContent life) h E =
      General.post μ b (streamKernel life) h E := by
  rw [udassaPost_eq, udassa_clock_eq μ b τ hτ life hN, udassa_clock_eq μ b τ hτ life hN,
    General.post, ENNReal.mul_div_mul_left _ _ hτ0 (hτ _)]

/-! ## Census versus address over moments

These examples fix one bridge per side by hand. The differences they show come from the choice
between a census and an address bridge (over observers or over moments), not from UDASSA versus
SOA: with other bridge choices the numbers move (`longevity_udassa_address`,
`forgetful_udassa_census`, `forgetful_udassa_prefixClock`). -/

omit [DecidableEq α] in
/-- On two worlds with counting measure, a posterior is a ratio of the two worlds' weights. -/
theorem post_count_bool {O' H : Type*} [Fintype O'] (b : General.Bridge Bool O')
    (K : O' → H → ℝ≥0∞) (h : H) :
    General.post Measure.count b K h {true} =
      (∑ o, b.sel true o * K o h) /
        ((∑ o, b.sel true o * K o h) + ∑ o, b.sel false o * K o h) := by
  rw [General.post, General.joint, General.joint, Measure.restrict_univ, lintegral_singleton,
    lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one]

/-- One observer per world: world `w`'s observer is `w`. -/
def own : General.Bridge Bool Bool := ⟨fun w o => if o = w then 1 else 0⟩

/-- A short life `[e]` in world `false`, a long life `[e, f]` in world `true`. -/
def longevityLife (o : Bool) : List Bool := if o then [false, true] else [false]

/-- **SOA: having seen `[e]`, the two worlds stay `1/2 : 1/2`.** Both streams begin with `e`. -/
theorem longevity_soa :
    General.post Measure.count own (streamKernel longevityLife) [false] {true} = 2⁻¹ := by
  rw [post_count_bool]
  simp [own, streamKernel, longevityLife, one_add_one_eq_two]

/-- The census over moments: name the observer, then one of *her* moments uniformly. -/
noncomputable def momentCensus : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w ∧ 1 ≤ x.2.val ∧ x.2.val ≤ (longevityLife x.1).length then
    ((longevityLife x.1).length : ℝ≥0∞)⁻¹ else 0⟩

/-- **UDASSA with a census over moments: `1/3`.** The long life spreads its weight over two
moments, so the current moment `[e]` is half as likely in the long-life world. This is a property
of the census bridge `momentCensus`; with `momentAddress` the value is `1/2`
(`longevity_udassa_address`). -/
theorem longevity_udassa :
    udassaPost Measure.count momentCensus (clockContent longevityLife) [false] {true} =
      3⁻¹ := by
  rw [udassaPost, post_count_bool]
  have key : (2⁻¹ : ℝ≥0∞) / (2⁻¹ + 1) = 3⁻¹ := by ennreal_arith
  simpa [momentCensus, momentKernel, clockContent, longevityLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- Forgetful Sleeping Beauty: heads (`false`), one awakening; tails (`true`), two, the second
after an amnesia drug. Every awakening is experienced as `awake` (`false`). -/
def forgetLife (o : Bool) : List Bool := if o then [false, false] else [false]

/-- **SOA with one tails stream: `1/2`.** One stream per world, and both begin with `awake`.
`SOA.Forgetful` instead gives tails two streams `(T, Mon)`, `(T, Tue)`. -/
theorem forgetful_soa :
    General.post Measure.count own (streamKernel forgetLife) [false] {true} = 2⁻¹ := by
  rw [post_count_bool]
  simp [own, streamKernel, forgetLife, one_add_one_eq_two]

/-- Memoryless moments: a moment's content is only the present experience. -/
def forgetContent (x : Bool × Fin 3) : Option (List Bool) :=
  if 1 ≤ x.2.val ∧ x.2.val ≤ (forgetLife x.1).length then some [false] else none

/-- The address bridge over moments: weight `1` on every moment of the world's observer. -/
def momentAddress : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w then 1 else 0⟩

/-- **UDASSA with memoryless moments and an address over moments: `2/3`.** Tails has two
moments with content `awake`, each of weight `1`. A census over moments gives `1/2`
(`forgetful_udassa_census`). -/
theorem forgetful_udassa :
    udassaPost Measure.count momentAddress forgetContent [false] {true} = 2 / 3 := by
  rw [udassaPost, post_count_bool]
  have key : ((1 : ℝ≥0∞) + 1) / (1 + 1 + 1) = 2 / 3 := by ennreal_arith
  simpa [momentAddress, momentKernel, forgetContent, forgetLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- **UDASSA with memory-carrying moments and a clock: `1/2`, as `forgetful_soa` (the
one-tails-stream model).** -/
theorem forgetful_udassa_memory :
    udassaPost Measure.count (clockBridge (N := 2) own fun _ => 1) (clockContent forgetLife)
      [false] {true} = 2⁻¹ := by
  rw [udassaPost_clock_eq_post _ _ _ (fun _ => ENNReal.one_ne_top) _ (by norm_num) one_ne_zero,
    forgetful_soa]

/-! ### Other bridges on the same contents (Fable audit, 2026-11-30) -/

/-- `momentCensus`'s recipe (name the observer, then one of her moments uniformly) on forgetful
Beauty. -/
noncomputable def forgetCensus : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w ∧ 1 ≤ x.2.val ∧ x.2.val ≤ (forgetLife x.1).length then
    ((forgetLife x.1).length : ℝ≥0∞)⁻¹ else 0⟩

/-- **Memoryless moments with a census over moments: `1/2`**, not `2/3`. -/
theorem forgetful_udassa_census :
    udassaPost Measure.count forgetCensus forgetContent [false] {true} = 2⁻¹ := by
  rw [udassaPost, post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 2⁻¹) / (2⁻¹ + 2⁻¹ + 1) = 2⁻¹ := by ennreal_arith
  simpa [forgetCensus, momentKernel, forgetContent, forgetLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- A prefix code for the time: moment `1` costs one bit, moment `2` two bits. -/
noncomputable def forgetClock : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w then (if x.2.val = 1 then 2⁻¹ else if x.2.val = 2 then 4⁻¹ else 0)
    else 0⟩

/-- **Memoryless moments with a prefix-coded time: `3/5`.** -/
theorem forgetful_udassa_prefixClock :
    udassaPost Measure.count forgetClock forgetContent [false] {true} = 3 / 5 := by
  rw [udassaPost, post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 4⁻¹) / (2⁻¹ + 4⁻¹ + 2⁻¹) = 3 / 5 := by ennreal_arith
  simpa [forgetClock, momentKernel, forgetContent, forgetLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- **Longevity with an address over moments: `1/2`**, no longevity penalty. -/
theorem longevity_udassa_address :
    udassaPost Measure.count momentAddress (clockContent longevityLife) [false] {true} = 2⁻¹ := by
  rw [udassaPost, post_count_bool]
  have key : (1 : ℝ≥0∞) / (1 + 1) = 2⁻¹ := by ennreal_arith
  simpa [momentAddress, momentKernel, clockContent, longevityLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-! ## Finney-style two-part programs as composite machines (prefix kernel) -/

/-- "The content of the moment begins with `m`": the kernel a machine printing the moment's
content contributes to `M`. -/
def prefixKernel (content : O × T → Option (List α)) (x : O × T) (m : List α) : ℝ≥0∞ :=
  match content x with
  | some c => if m <+: c then 1 else 0
  | none => 0

omit [Fintype O] [Fintype T] in
/-- When no moment's content strictly extends `m`, "begins with `m`" is "is `m`". -/
theorem prefixKernel_eq_momentKernel (content : O × T → Option (List α)) {m : List α}
    (hpf : ∀ x c, content x = some c → m <+: c → c = m) (x : O × T) :
    prefixKernel content x m = momentKernel content x m := by
  unfold prefixKernel momentKernel
  rcases hx : content x with _ | c
  · simp
  · by_cases hm : m <+: c
    · simp [hpf x c hx hm]
    · simp only [hm, ite_false, Option.some.injEq]
      split_ifs with h
      · exact absurd (h ▸ List.prefix_rfl) hm
      · rfl

/-- **Clock contents are not prefix-free**, so `prefixKernel_eq_momentKernel` does not apply to
them: a later moment's content strictly extends an earlier one's. -/
theorem clockContent_not_prefix_free :
    clockContent (N := 2) longevityLife (true, 2) = some [false, true] ∧
      [false] <+: [false, true] ∧ [false, true] ≠ [false] :=
  ⟨by simp [clockContent, longevityLife], by simp, by simp⟩

/-- **The prefix kernel on the longevity example gives `1/2`**, not `longevity_udassa`'s `1/3`:
the machine-side measure differs from `udassaJoint` for clock contents. -/
theorem longevity_prefixKernel :
    General.post Measure.count momentCensus (prefixKernel (clockContent longevityLife))
      [false] {true} = 2⁻¹ := by
  rw [post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 2⁻¹) / (2⁻¹ + 2⁻¹ + 1) = 2⁻¹ := by ennreal_arith
  simpa [momentCensus, prefixKernel, clockContent, longevityLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

end SOA.UDASSA

namespace SOA.UDASSA

open SOA.Solomonoff

variable {W O T α : Type} [Primcodable W] [Primcodable O] [Primcodable T] [Primcodable α]
  [Fintype O] [Fintype T] [DecidableEq α]

/-- The life machine of moment `x`: it prints the moment's content (nothing if there is no such
moment). -/
def contentLife (content : O × T → Option (List α)) : ParamMachine (O × T) α where
  run x _ := (content x).getD []
  mono _ _ _ _ := List.prefix_refl _
  comp := ((Primrec.dom_finite fun x : O × T => (content x).getD []).comp Primrec.fst).to_comp

theorem lifeKernel_contentLife (content : O × T → Option (List α)) (x : O × T) {h : List α}
    (hh : h ≠ []) : lifeKernel (contentLife content) x h = prefixKernel content x h := by
  have hP : Produces ((contentLife content).toMono x) h =
      if h <+: (content x).getD [] then Set.univ else ∅ := by
    ext ω
    by_cases hp : h <+: (content x).getD []
    · simp [Produces, ParamMachine.toMono, contentLife, hp]
    · simp [Produces, ParamMachine.toMono, contentLife, hp]
  rw [lifeKernel, M, hP, prefixKernel]
  rcases hx : content x with _ | c
  · have : ¬ h <+: [] := fun hp => hh (List.prefix_nil.1 hp)
    simp [this]
  · simp only [Option.getD_some]
    split_ifs <;> simp

/-- **Finney-style two-part programs as composite machines.** A world sampler, a bridge that
names an observer-moment, and a machine that prints the moment's content: `M` of the composite is
the joint with the "content begins with `h`" kernel (`prefixKernel`). This is not `udassaJoint`
(exact content) in general: they differ for `clockContent` (`longevity_prefixKernel`), and
Finney's UD measures exact output, whereas `M` measures output beginning with `h`. -/
theorem M_composite_eq_udassaPrefix [MeasurableSpace W] [MeasurableSingletonClass W]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option (O × T)))
    (content : O × T → Option (List α)) {h : List α} (hh : h ≠ []) :
    M (composite Wd Bd (contentLife content)) h =
      General.joint (worldMeasure Wd) (bridgeOf Bd) (prefixKernel content) h Set.univ := by
  rw [M_composite Wd Bd _ hh]
  simp only [General.joint, lifeKernel_contentLife content _ hh]

/-- **Every universal machine dominates the prefix-kernel measure of every two-part program
class**, with a constant independent of the moment. (This is the prefix-kernel joint, not
`udassaJoint`; see `M_composite_eq_udassaPrefix`.) -/
theorem Universal.dominates_udassaPrefix [MeasurableSpace W] [MeasurableSingletonClass W]
    {U : MonoMachine α} (hU : Universal U) (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option (O × T))) (content : O × T → Option (List α)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, h ≠ [] →
      C * General.joint (worldMeasure Wd) (bridgeOf Bd) (prefixKernel content) h Set.univ ≤
        M U h := by
  obtain ⟨C, hC, hle⟩ := Universal.dominates_joint hU Wd Bd (contentLife content)
  refine ⟨C, hC, fun h hh => ?_⟩
  have := hle h hh
  simp only [General.joint, lifeKernel_contentLife content _ hh] at this
  exact this

end SOA.UDASSA
