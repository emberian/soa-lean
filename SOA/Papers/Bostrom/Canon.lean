import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Bostrom's canon on the temporal foundations

The canonical problems of N. Bostrom, *Anthropic Bias: Observation Selection Effects in Science
and Philosophy* (Routledge, 2002), chapters 6, 7 and 9 (`source/bostrom/chapter-*.txt`), as
statements about bridges of a `Problems.Experiment`.

## The model

`pop prior N label reveal` is a population experiment. World `w` contains `N w` humans, with
birth ranks `0, …, N w - 1`. The human of rank `r` has two stages: `now r`, at which she
observes `label r`, and `later r`, at which she observes `reveal w`. So her stream is
`[label r, reveal w]`, and the second observation is in her future at the first.

* `label = id` (`rankHistory r`): she knows her birth rank. This is the Doomsday setting.
* `label` constant (`blankHistory`): nothing distinguishes her from any other observer. This is
  the setting of the Presumptuous Philosopher.

Bridges are those of `SOA/Problems/Temporal.lean`: `census` (SSA over the humans of the world),
`address` (weight one per human), `descriptionCensus` (census over a described class),
`Bridge.mix`, and `codeBridge c` (a fixed address code: weight `c r` for the human of rank `r`
in every world). `odds X L b h w₁ w₂` is the ratio of the stream weights of two worlds at the
history `h`; it is the ratio of the credences `cred` (`cred_div_cred`).

## Results

Factor by which each bridge multiplies the prior odds of `w₁` against `w₂`:

| problem | census (SSA) | fixed address (SIA) |
|---|---|---|
| Doomsday, rank `r` known | `N w₂ / N w₁` | `1` |
| Presumptuous Philosopher | `1` | `N w₁ / N w₂` |
| a plan (Adam & Eve) | `(2 + M)/2` | `1` |
| UN++ (`k` bursts) | `m^{-k}` | `1` |

Row by row: `doomsday_census`, `doomsday_address` (any bridge that weighs her the same in both
worlds: `doomsday_of_sel_eq`; any address code: `doomsday_code`); `presumptuous_census`,
`presumptuous_address` (an address code `c` gives `C(N w₁)/C(N w₂)`: `presumptuous_code`);
the plan and UN++ rows are `doomsday_census` and `doomsday_address` at rank `0`
(`unpp_census_odds`).

* **Doomsday** (ch. 6–7). `doomsday_census` is Leslie's calculation; `doomsday_bostrom` and
  `doomsday_bostrom_cred` are Bostrom's numbers (`1 : 19` becomes `1000 : 19`, posterior
  `1000/1019`). `doomsday_address_cred`: under the address bridge the posterior on every event
  is the prior ("SIA and DA exactly cancel each other", ch. 7).
* **Presumptuous Philosopher** (ch. 7). `presumptuous_bostrom`: with weight one per observer
  the odds of `T₁` against `T₂` are multiplied by `10⁻¹²`. `le_odds_code`: for an address code
  that satisfies Kraft's inequality the factor is at least `C(N w₁)`, the code mass of the
  smaller world. That floor does not depend on `N w₂`, and it depends entirely on the code. It
  does **not** exclude the trillion: the fixed-length code `flatCode` (120 bits for each of the
  first `2^120` ranks) satisfies Kraft (`sum_flatCode_le_one`) and gives exactly `10⁻¹²` on
  Bostrom's numbers (`presumptuous_flatCode`); its floor is below `10⁻¹²`
  (`flatCode_floor_lt`). So program weights of one prefix code do not answer the philosopher.
* **Adam and Eve** (ch. 9). `plan p M` has prior `p` for an event, and the couple have `M`
  descendants unless it happens. `predict_eq_cred`: the stream's prediction of the observation
  still to come is the credence in the world event. `plan_census_cred`:
  `p (2 + M) / (p (2 + M) + 2 (1 - p))`, which tends to `1` (`tendsto_plan_census`) and is `p`
  with no plan (`plan_census_zero`); `plan_address_cred`: `p`, whatever the plan. Instances:
  `lazyAdam_census` (the deer, prior `1/10000`), `eveCard_census` (the card, prior `1/52`),
  `eve_census_lt` (the serpent's argument: risk of pregnancy below `10⁻⁹`).
* **UN++** (ch. 9). `unpp_census`: with independent `90%` bursts the census posterior of "no
  burst" is `(m / (m + 9))^n`, tending to `1` as `m → ∞` (`tendsto_unpp_census`);
  `unpp_address`: `(1/10)^n`.

## Relation to the population models of `SOA.Papers.Olum.Population`

The general SIA/SSA statements on populations live in `SOA.Papers.Olum.Population`
(`PopulationModel.sia_birthRank`, `PopulationModel.ssa_birthRank`, `posterior_address`,
`posterior_census`), on `ℝ≥0∞`-valued stream mixtures. The rows above are the same shifts
computed on this file's `ℚ`-valued temporal model (stages with a `now` and a `later`), which is
what the Adam & Eve and UN++ rows need; `SOA.Problems.ofReal_cred_eq_sum_posterior` identifies
its `cred` with a stream posterior.

## Past and future (correction of the earlier module)

Lazy Adam's deer is a **future** event: "Adam can then put his feet up and rationally expect
with near certainty that a wounded deer [...] will soon stroll by." The **past** case is Eve's
Card Trick: "One morning, Adam shuffles a deck of cards. Later that morning, Eve [...] decides
to use her willpower to retroactively choose what card lies top." The earlier module described
the deer as past. In this model both are one experiment, `plan p M`: the world fixes the event,
and what lies in the couple's future is the *observation* of it (`later`). The model has
one-shot worlds, so it does not distinguish an event not yet decided from one decided and not
yet seen; the two thought experiments differ only in the prior (`1/10000`, `1/52`). No theorem
here depends on the timing of the event: the past/future distinction is in this prose only.

## Armstrong's "no Doomsday" is conditional

Armstrong (SOA post, §2.1): "there is no anthropic or post-anthropic uncertainty and hence no
Doomsday argument", because the history pinned him down before he could validate the setup;
§2.5 says the same of Adam & Eve and UN++. Here "the history pins you down" is `rankHistory`:
the birth rank identifies the human.

* A census over all humans keeps the shift on such a history (`doomsday_census`).
* The census over the class the history gives you (the humans with that rank) is the address
  bridge on her, and has no shift (`doomsday_historyClass`).
* For a mixture `x • address + y • census` the factor is `(x + y / N w₁) / (x + y / N w₂)`
  (`doomsday_mix`), and it exceeds `1` **iff `y > 0`** (`one_lt_mixFactor_iff`).

So "no Doomsday under SOA" holds **if** census bridges over all humans carry no weight in `P_L`,
and fails by the stated factor **if** they carry weight `y > 0`. Whether `P_L` contains such
bridges with non-negligible weight is not established here or elsewhere in this project. What
can be said is relative only: given the world and her rank, the census's weight is `1 / N w` of
the address's (`rho_census_eq_rho_address_div`, an unfolding of the two definitions), so the
ratio of the two falls as the population grows. It is not a likelihood ratio between two
semimeasures: `address` is not normalised (its total weight is `Σ_w prior w · N w`). Against
the Kraft code `flatCode` the census is the heavier bridge at both worlds of Bostrom's
Presumptuous Philosopher, by `2^120 / N w` (`rho_census_eq_rho_flatCode_mul`). Whether the
world moves a mixture towards or away from the census is therefore a matter of normalisation.

## Scope

Humans differ by birth rank only; worlds are one-shot; populations are finite. Bostrom's
analysis of whether Adam *causes* anything (ch. 9, "predictions and counterfactuals") is not
formalised: the theorems give the credences, which is what he grants ("All that was shown is
that Adam would have reason to believe that his forming the intentions will have the desired
outcome"). Free copy-index formulations of the Presumptuous Philosopher's factor are
outside the scope of this finite single-world population model.
-/

open Finset

namespace SOA.Papers.Bostrom

open SOA.Problems

variable {W α β : Type*}

/-! ## The population experiment -/

/-- The stages of a human of birth rank `r`: now, and later. -/
inductive Stage
  /-- The human of birth rank `r` at the time of the question. -/
  | now (r : ℕ)
  /-- The same human later, when the outcome is seen. -/
  | later (r : ℕ)
  deriving DecidableEq

/-- The birth rank of the human a stage belongs to. -/
def Stage.birthRank : Stage → ℕ
  | .now r => r
  | .later r => r

/-- Observations: what a human knows now (`label`), and the outcome she sees later. -/
inductive Obs (α β : Type*)
  /-- What the human knows about herself now. -/
  | label (a : α)
  /-- The outcome observed later. -/
  | outcome (x : β)
  deriving DecidableEq

/-- Each human's later stage continues her present one; humans do not continue each other. -/
def lineage : Lineage Stage where
  parent
    | .now _ => none
    | .later r => some (.now r)
  rank
    | .now _ => 0
    | .later _ => 1
  rank_lt := by
    rintro (r | r) p h
    · simp only [reduceCtorEq] at h
    · simp only [Option.some.injEq] at h
      subst h
      simp

/-- The lineage of a population experiment, the same in every world. -/
def lin (W : Type*) : W → Lineage Stage := fun _ => lineage

/-- **The population experiment.** World `w` has `N w` humans. The human of rank `r` observes
`label r` now and `reveal w` later. -/
def pop (prior : W → ℚ) (N : W → ℕ) (label : ℕ → α) (reveal : W → β) :
    Experiment W Stage (Obs α β) where
  prior := prior
  stages w := (range (N w)).image .now ∪ (range (N w)).image .later
  body := lin W
  memory := lin W
  obs w s :=
    match s with
    | .now r => .label (label r)
    | .later _ => .outcome (reveal w)

theorem later_injective : Function.Injective Stage.later := fun _ _ h => Stage.later.inj h

section Pop

variable (prior : W → ℚ) (N : W → ℕ) (label : ℕ → α) (reveal : W → β)

/-- The threads of a world are its humans. -/
theorem threads_pop (w : W) :
    threads (pop prior N label reveal) (lin W) w = (range (N w)).image .later := by
  ext s
  unfold threads Lineage.leaves
  rw [mem_filter]
  simp only [pop, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨hs, hleaf⟩
    rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact absurd rfl (hleaf (.later r) (Or.inr ⟨r, hr, rfl⟩))
    · exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Or.inr ⟨r, hr, rfl⟩, fun s' _ hp => ?_⟩
    cases s' <;> simp [lin, lineage] at hp

/-- A human's stream: what she knows now, then the outcome. -/
theorem stream_later (w : W) (r : ℕ) :
    stream (pop prior N label reveal) (lin W) w (.later r) =
      [.label (label r), .outcome (reveal w)] := rfl

theorem card_threads_pop (w : W) :
    (threads (pop prior N label reveal) (lin W) w).card = N w := by
  rw [threads_pop, card_image_of_injective _ later_injective, card_range]

/-- The census bridge gives each human of world `w` weight `1 / N w`. -/
theorem census_sel (w : W) (s : Stage) :
    (census (pop prior N label reveal) (lin W)).sel w s = 1 / N w := by
  simp only [census, card_threads_pop]

variable [DecidableEq α] [DecidableEq β]

/-- The stream weight of "I observe `a` now": the weight of the humans whose label is `a`. -/
theorem rho_label (b : Bridge W Stage) (E : Finset W) (a : α) :
    rho (pop prior N label reveal) (lin W) b E [.label a] =
      ∑ w ∈ E, prior w * ∑ r ∈ range (N w), if label r = a then b.sel w (.later r) else 0 := by
  unfold rho
  refine sum_congr rfl fun w _ => ?_
  rw [threads_pop, sum_image (fun _ _ _ _ h => later_injective h)]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [stream_later]
  simp [eq_comm]

/-- The stream weight of "I observe `a` now and `x` later" is that of "I observe `a` now" in
the worlds whose outcome is `x`. -/
theorem rho_label_outcome (b : Bridge W Stage) (E : Finset W) (a : α) (x : β) :
    rho (pop prior N label reveal) (lin W) b E [.label a, .outcome x] =
      rho (pop prior N label reveal) (lin W) b (E.filter fun w => reveal w = x) [.label a] := by
  rw [rho_label, sum_filter]
  unfold rho
  refine sum_congr rfl fun w _ => ?_
  rw [threads_pop, sum_image (fun _ _ _ _ h => later_injective h)]
  by_cases hx : reveal w = x
  · rw [ite_eq_left hx]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [stream_later]
    simp [eq_comm, hx]
  · rw [ite_eq_right hx]
    have : ∀ r ∈ range (N w),
        (if ([.label a, .outcome x] : List (Obs α β)) <+:
            stream (pop prior N label reveal) (lin W) w (.later r)
          then b.sel w (.later r) else 0) = 0 := by
      intro r _
      rw [stream_later]
      simp [show ¬ x = reveal w from fun h => hx h.symm]
    rw [sum_eq_zero this]
    simp

/-- **A prediction is a credence about the world.** The stream's conditional probability of
seeing the outcome `x` later, given what she observes now, is her credence that the world is
one with outcome `x`. True by construction: the later observation `reveal w` is a function of
the world. -/
theorem predict_eq_cred [Fintype W] (b : Bridge W Stage) (a : α) (x : β) :
    rho (pop prior N label reveal) (lin W) b univ [.label a, .outcome x] /
        rho (pop prior N label reveal) (lin W) b univ [.label a] =
      cred (pop prior N label reveal) (lin W) b (univ.filter fun w => reveal w = x)
        [.label a] := by
  rw [rho_label_outcome, cred]

end Pop

/-! ## Odds -/

section Odds

variable {S : Type*} [DecidableEq S] [DecidableEq α] (X : Experiment W S α) (L : W → Lineage S)

/-- The odds of world `w₁` against world `w₂` at the history `h`: the ratio of the stream
weights. -/
def odds [DecidableEq W] (b : Bridge W S) (h : List α) (w₁ w₂ : W) : ℚ :=
  rho X L b {w₁} h / rho X L b {w₂} h

/-- The odds are the ratio of the credences, when the history has nonzero weight. -/
theorem cred_div_cred [DecidableEq W] [Fintype W] (b : Bridge W S) {h : List α}
    (hZ : rho X L b univ h ≠ 0) (w₁ w₂ : W) :
    cred X L b {w₁} h / cred X L b {w₂} h = odds X L b h w₁ w₂ := by
  rw [cred, cred, odds, div_div_div_cancel_right₀ hZ]

end Odds

/-- A fixed address code: the human of birth rank `r` has weight `c r` in every world. With
`c r = 2 ^ (-|code r|)` for a prefix code this is a family of programs "output the stream of
human number `r`", and `∑ r, c r ≤ 1` (Kraft). -/
def codeBridge (c : ℕ → ℚ) : Bridge W Stage := ⟨fun _ s => c s.birthRank⟩

/-! ## 1. The Doomsday argument (*Anthropic Bias*, ch. 6–7)

"Suppose we are entertaining two hypotheses about how many humans there will have been in
total [...] All that remains now is to factor in the information about your birth rank" (ch. 6).
The human knows her birth rank: `label = id`. -/

section Doomsday

variable [DecidableEq W] [DecidableEq β] (prior : W → ℚ) (N : W → ℕ) (reveal : W → β)

/-- The history of a human who knows that her birth rank is `r`. -/
abbrev rankHistory (r : ℕ) : List (Obs ℕ β) := [.label r]

omit [DecidableEq W] in
/-- The weight of "my birth rank is `r`" in world `w`: the prior times the bridge's weight on
the human of rank `r`, if she exists. -/
theorem rho_rank (b : Bridge W Stage) (w : W) (r : ℕ) :
    rho (pop prior N id reveal) (lin W) b {w} (rankHistory r) =
      prior w * if r < N w then b.sel w (.later r) else 0 := by
  rw [rho_label, sum_singleton]
  simp only [id, sum_ite_eq', mem_range]

/-- **Doomsday shift (SSA).** A census over all humans, for the human of birth rank `r`,
multiplies the prior odds of world `w₁` against world `w₂` by `N w₂ / N w₁`: Leslie's
calculation, *Anthropic Bias* ch. 6, eq. (#). -/
theorem doomsday_census {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W) (census (pop prior N id reveal) (lin W))
        (rankHistory r) w₁ w₂ = prior w₁ / prior w₂ * (N w₂ / N w₁) := by
  simp only [odds, rho_rank, h₁, h₂, ite_true, census_sel]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **No Doomsday shift for a bridge that weighs her the same in both worlds.** -/
theorem doomsday_of_sel_eq {b : Bridge W Stage} {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁)
    (h₂ : r < N w₂) (hb : b.sel w₁ (.later r) = b.sel w₂ (.later r))
    (h0 : b.sel w₂ (.later r) ≠ 0) :
    odds (pop prior N id reveal) (lin W) b (rankHistory r) w₁ w₂ = prior w₁ / prior w₂ := by
  simp only [odds, rho_rank, h₁, h₂, ite_true, hb]
  rw [mul_div_mul_right _ _ h0]

/-- **No Doomsday shift (SIA).** The address bridge leaves the odds between any two worlds in
which rank `r` exists at their prior value. Bostrom, ch. 7: "That SIA and DA exactly cancel
each other was first showed by Kopf et al. in 1994". -/
theorem doomsday_address {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W) address (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂ :=
  doomsday_of_sel_eq prior N reveal h₁ h₂ rfl one_ne_zero

/-- No Doomsday shift for any fixed address code that can name her. -/
theorem doomsday_code (c : ℕ → ℚ) {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂)
    (hc : c r ≠ 0) :
    odds (pop prior N id reveal) (lin W) (codeBridge c) (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂ :=
  doomsday_of_sel_eq prior N reveal h₁ h₂ rfl hc

omit [DecidableEq W] in
/-- **No Doomsday shift (SIA), on events.** If every world has more than `r` humans, the
address bridge's credence for the human of rank `r` is the prior, on every event. -/
theorem doomsday_address_cred [Fintype W] {r : ℕ} (hr : ∀ w, r < N w) (E : Finset W) :
    cred (pop prior N id reveal) (lin W) address E (rankHistory r) =
      (∑ w ∈ E, prior w) / ∑ w, prior w := by
  have e : ∀ F : Finset W, rho (pop prior N id reveal) (lin W) address F (rankHistory r) =
      ∑ w ∈ F, prior w := fun F => by
    rw [rho_label]
    refine sum_congr rfl fun w _ => ?_
    simp [address, hr w]
  rw [cred, e, e]

omit [DecidableEq W] [DecidableEq β] in
/-- The census over the class her history gives her: the humans with her birth rank. In a
world where she exists it gives her weight one. -/
theorem descriptionCensus_birthRank_sel {r : ℕ} {w : W} (h : r < N w) :
    (descriptionCensus (pop prior N id reveal) (lin W) (fun _ s => s.birthRank) r).sel w
      (.later r) = 1 := by
  have hc : ((threads (pop prior N id reveal) (lin W) w).filter
      fun t' => t'.birthRank = r) = {.later r} := by
    rw [threads_pop]
    ext s
    simp only [mem_filter, mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨⟨r', -, rfl⟩, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨r, h, rfl⟩, rfl⟩
  simp only [descriptionCensus]
  rw [hc, card_singleton]
  simp [Stage.birthRank]

/-- **No Doomsday shift with the reference class the history gives you** (Armstrong, SOA post
§2.6: "the reference class is not something you get to choose: the history `h` will give it to
you"). The census over the humans who share her birth rank is the address bridge on her.
Definitional in this model: humans differ by birth rank only, so that class is a singleton. -/
theorem doomsday_historyClass {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W)
        (descriptionCensus (pop prior N id reveal) (lin W) (fun _ s => s.birthRank) r)
        (rankHistory r) w₁ w₂ = prior w₁ / prior w₂ :=
  doomsday_of_sel_eq prior N reveal h₁ h₂
    (by rw [descriptionCensus_birthRank_sel prior N reveal h₁,
      descriptionCensus_birthRank_sel prior N reveal h₂])
    (by rw [descriptionCensus_birthRank_sel prior N reveal h₂]; exact one_ne_zero)

/-- **The mixture interpolates.** Under `x • address + y • census` the prior odds are
multiplied by `(x + y / N w₁) / (x + y / N w₂)`: the census factor `N w₂ / N w₁` at `x = 0`, no
shift at `y = 0`. -/
theorem doomsday_mix (x y : ℚ) {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W)
        (Bridge.mix x y address (census (pop prior N id reveal) (lin W))) (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂ * ((x + y / N w₁) / (x + y / N w₂)) := by
  simp only [odds, rho_rank, h₁, h₂, ite_true, Bridge.mix, census_sel, address, mul_one]
  rw [mul_div_mul_comm]
  simp only [mul_one_div]

/-- **The Doomsday shift is there iff the census carries weight.** For program weights
`x, y ≥ 0`, not both zero, and a smaller world `w₁`, the mixture's factor exceeds `1` exactly
when `y > 0`. "No Doomsday" is the case `y = 0`. -/
theorem one_lt_mixFactor_iff {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) {n₁ n₂ : ℕ}
    (h₁ : 0 < n₁) (h₁₂ : n₁ < n₂) :
    1 < (x + y / n₁) / (x + y / n₂) ↔ 0 < y := by
  have hn₁ : (0 : ℚ) < n₁ := by exact_mod_cast h₁
  have hn₂ : (0 : ℚ) < n₂ := by exact_mod_cast h₁.trans h₁₂
  have hlt : (1 : ℚ) / n₂ < 1 / n₁ :=
    one_div_lt_one_div_of_lt hn₁ (by exact_mod_cast h₁₂)
  have hden : 0 < x + y / n₂ := by
    rcases hx.lt_or_eq with hx' | rfl
    · have : 0 ≤ y / n₂ := div_nonneg hy hn₂.le
      linarith
    · have hy' : 0 < y := by linarith
      have : 0 < y / n₂ := div_pos hy' hn₂
      linarith
  rw [one_lt_div hden, add_lt_add_iff_left, div_eq_mul_one_div y, div_eq_mul_one_div y]
  constructor
  · intro h
    by_contra hy0
    have : y = 0 := le_antisymm (not_lt.1 hy0) hy
    rw [this] at h
    simp at h
  · intro hy'
    exact mul_lt_mul_of_pos_left hlt hy'

omit [DecidableEq W] in
/-- Given the world and her rank, the census's weight is `1 / N w` of the address's. This
unfolds the two definitions (`1 / N w` against `1`). It is a relative statement: the ratio
falls with the population. It is not a likelihood ratio between semimeasures, since `address`
is not normalised; see `rho_census_eq_rho_flatCode_mul` for a Kraft code, against which the
census is the heavier bridge. -/
theorem rho_census_eq_rho_address_div (w : W) (r : ℕ) :
    rho (pop prior N id reveal) (lin W) (census (pop prior N id reveal) (lin W)) {w}
        (rankHistory r) =
      rho (pop prior N id reveal) (lin W) address {w} (rankHistory r) / N w := by
  simp only [rho_rank, census_sel, address]
  split_ifs <;> ring

end Doomsday

/-! ### Bostrom's numbers

"H1: There will have been a total of 200 billion humans. H2: There will have been a total of 200
trillion humans. [...] P(H1) = 5%, P(H2) = 95% [...] your birth rank, which is in the
neighborhood of 60 billion" (ch. 6). -/

/-- Bostrom's prior: `P(H₁) = 5%` (`true`), `P(H₂) = 95%` (`false`). -/
def bostromPrior (w : Bool) : ℚ := if w then 1 / 20 else 19 / 20

/-- Total humans: `2·10¹¹` under `H₁`, `2·10¹⁴` under `H₂`. -/
def bostromN (w : Bool) : ℕ := if w then 200 * 10 ^ 9 else 200 * 10 ^ 12

/-- The census turns prior odds `1 : 19` into `1000 : 19`. -/
theorem doomsday_bostrom :
    odds (pop bostromPrior bostromN id id) (lin Bool)
      (census (pop bostromPrior bostromN id id) (lin Bool)) (rankHistory (60 * 10 ^ 9))
      true false = 1000 / 19 := by
  rw [doomsday_census bostromPrior bostromN id (by norm_num [bostromN])
    (by norm_num [bostromN])]
  norm_num [bostromPrior, bostromN]

/-- Bostrom's posterior: `P(H₁ | R) = 1000/1019 ≈ 0.98`. -/
theorem doomsday_bostrom_cred :
    cred (pop bostromPrior bostromN id id) (lin Bool)
      (census (pop bostromPrior bostromN id id) (lin Bool)) {true}
      (rankHistory (60 * 10 ^ 9)) = 1000 / 1019 := by
  have hu : (univ : Finset Bool) = {true, false} := by decide
  have e : ∀ F : Finset Bool, rho (pop bostromPrior bostromN id id) (lin Bool)
      (census (pop bostromPrior bostromN id id) (lin Bool)) F (rankHistory (60 * 10 ^ 9)) =
      ∑ w ∈ F, rho (pop bostromPrior bostromN id id) (lin Bool)
        (census (pop bostromPrior bostromN id id) (lin Bool)) {w}
        (rankHistory (60 * 10 ^ 9)) := fun F => by
    simp only [rho, sum_singleton]
  rw [cred, e univ, hu, sum_pair (by decide), rho_rank, rho_rank]
  norm_num [bostromPrior, bostromN, census_sel]

/-- The census and address verdicts differ on Bostrom's numbers: `1000/19` against `1/19`. -/
theorem doomsday_bostrom_census_ne_address :
    odds (pop bostromPrior bostromN id id) (lin Bool)
        (census (pop bostromPrior bostromN id id) (lin Bool)) (rankHistory (60 * 10 ^ 9))
        true false ≠
      odds (pop bostromPrior bostromN id id) (lin Bool) address (rankHistory (60 * 10 ^ 9))
        true false := by
  rw [doomsday_bostrom, doomsday_address bostromPrior bostromN id (by norm_num [bostromN])
    (by norm_num [bostromN])]
  norm_num [bostromPrior]

/-- The mixture's factor on Bostrom's numbers with equal weights is strictly above one. -/
example : (1 : ℚ) < (1 + 1 / (bostromN true : ℚ)) / (1 + 1 / (bostromN false : ℚ)) :=
  (one_lt_mixFactor_iff zero_le_one zero_le_one (by norm_num) (by norm_num [bostromN])
    (by norm_num [bostromN])).2 one_pos

/-! ## 2. The Presumptuous Philosopher (*Anthropic Bias*, ch. 7)

"According to T1 [...] there are a total of a trillion trillion observers in the cosmos.
According to T2 [...] there are a trillion trillion trillion observers. [...] 'I can already
show to you that T2 is about a trillion times more likely to be true than T1!'"

Nothing the observers have seen tells them apart: `label` is constant. -/

section Presumptuous

variable [DecidableEq W] [DecidableEq β] (prior : W → ℚ) (N : W → ℕ) (reveal : W → β)

/-- The history of an observer who knows nothing that distinguishes her from the others. -/
abbrev blankHistory : List (Obs Unit β) := [.label ()]

omit [DecidableEq W] in
/-- The weight of "I am an observer" in world `w`: the bridge's total weight on its humans. -/
theorem rho_blank (b : Bridge W Stage) (w : W) :
    rho (pop prior N (fun _ => ()) reveal) (lin W) b {w} blankHistory =
      prior w * ∑ r ∈ range (N w), b.sel w (.later r) := by
  rw [rho_label, sum_singleton]
  simp

/-- **The Presumptuous Philosopher (SIA).** With weight one per observer the prior odds of `w₁`
against `w₂` are multiplied by `N w₁ / N w₂`. -/
theorem presumptuous_address (w₁ w₂ : W) :
    odds (pop prior N (fun _ => ()) reveal) (lin W) address blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * (N w₁ / N w₂) := by
  simp only [odds, rho_blank, address, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [mul_div_mul_comm]

/-- **SSA is indifferent to population size.** The census returns the prior odds between two
worlds that have observers. -/
theorem presumptuous_census {w₁ w₂ : W} (h₁ : 0 < N w₁) (h₂ : 0 < N w₂) :
    odds (pop prior N (fun _ => ()) reveal) (lin W)
        (census (pop prior N (fun _ => ()) reveal) (lin W)) blankHistory w₁ w₂ =
      prior w₁ / prior w₂ := by
  have e₁ : (N w₁ : ℚ) ≠ 0 := by exact_mod_cast h₁.ne'
  have e₂ : (N w₂ : ℚ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [odds, rho_blank, census_sel, sum_const, card_range, nsmul_eq_mul]
  rw [mul_one_div_cancel e₁, mul_one_div_cancel e₂, mul_one, mul_one]

/-- **The mixture is presumptuous unless the address bridge carries negligible weight.** Under
`x • address + y • census` the prior odds are multiplied by `(x N w₁ + y) / (x N w₂ + y)`: the
factor is `1` at `x = 0` and `N w₁ / N w₂` at `y = 0`. -/
theorem presumptuous_mix (x y : ℚ) {w₁ w₂ : W} (h₁ : 0 < N w₁) (h₂ : 0 < N w₂) :
    odds (pop prior N (fun _ => ()) reveal) (lin W)
        (Bridge.mix x y address (census (pop prior N (fun _ => ()) reveal) (lin W)))
        blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * ((x * N w₁ + y) / (x * N w₂ + y)) := by
  have e₁ : (N w₁ : ℚ) ≠ 0 := by exact_mod_cast h₁.ne'
  have e₂ : (N w₂ : ℚ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [odds, rho_blank, Bridge.mix, census_sel, address, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  rw [mul_div_mul_comm]
  congr 2
  · field_simp
  · field_simp

/-- **A fixed address code.** If the human of rank `r` costs `c r` in every world, the factor
is the ratio of the code masses of the two populations. -/
theorem presumptuous_code (c : ℕ → ℚ) (w₁ w₂ : W) :
    odds (pop prior N (fun _ => ()) reveal) (lin W) (codeBridge c) blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * ((∑ r ∈ range (N w₁), c r) / ∑ r ∈ range (N w₂), c r) := by
  simp only [odds, rho_blank, codeBridge, Stage.birthRank]
  rw [mul_div_mul_comm]

/-- **A code-dependent floor for the philosopher's factor.** If the address code satisfies
Kraft's inequality on the larger world (`∑_{r < N w₂} c r ≤ 1`), the odds of the small world
`w₁` are at least the prior odds times its own code mass `∑_{r < N w₁} c r`, however large `w₂`
is. The floor is only as good as the code: for the fixed-length code `flatCode` it is below
`N w₁ / N w₂` on Bostrom's numbers (`flatCode_floor_lt`), and that code gives the philosopher's
full factor (`presumptuous_flatCode`). So this bound does not exclude the trillion. -/
theorem le_odds_code (c : ℕ → ℚ) (hc : ∀ r, 0 ≤ c r) {w₁ w₂ : W} (hp₁ : 0 ≤ prior w₁)
    (hp₂ : 0 < prior w₂) (hpos : 0 < ∑ r ∈ range (N w₂), c r)
    (hkraft : ∑ r ∈ range (N w₂), c r ≤ 1) :
    prior w₁ / prior w₂ * ∑ r ∈ range (N w₁), c r ≤
      odds (pop prior N (fun _ => ()) reveal) (lin W) (codeBridge c) blankHistory w₁ w₂ := by
  rw [presumptuous_code]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp₁ hp₂.le)
  exact (le_div_iff₀ hpos).2 (mul_le_of_le_one_right (sum_nonneg fun r _ => hc r) hkraft)

end Presumptuous

/-- Bostrom's numbers: with weight one per observer and equal priors, the odds of `T₁`
(`10²⁴` observers) against `T₂` (`10³⁶`) are `10⁻¹²`. -/
theorem presumptuous_bostrom :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
      (fun _ => ()) id) (lin Bool) address blankHistory true false = 1 / 10 ^ 12 := by
  rw [presumptuous_address]
  norm_num

/-- Under the census the same odds are the prior odds, `1`. -/
theorem presumptuous_bostrom_census :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
        (fun _ => ()) id) (lin Bool)
      (census (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
        (fun _ => ()) id) (lin Bool)) blankHistory true false = 1 := by
  rw [presumptuous_census _ _ _ (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuity of `le_odds_code` and a value of `presumptuous_code`: with the code
`c r = 2^{-(r+1)}`, one observer against three, the factor is `(1/2)/(7/8) = 4/7`, not `1/3`. -/
example :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 1 else 3) (fun _ => ()) id)
      (lin Bool) (codeBridge fun r => 1 / 2 ^ (r + 1)) blankHistory true false = 4 / 7 := by
  rw [presumptuous_code]
  norm_num [sum_range_succ]

example :
    (1 / 2 : ℚ) / (1 / 2) * ∑ r ∈ range 1, (1 / 2 ^ (r + 1) : ℚ) ≤
      odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 1 else 3) (fun _ => ()) id)
        (lin Bool) (codeBridge fun r => 1 / 2 ^ (r + 1)) blankHistory true false :=
  le_odds_code (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 1 else 3) id _
    (fun r => by positivity) (by norm_num) (by norm_num) (by norm_num [sum_range_succ])
    (by norm_num [sum_range_succ])

/-! ### A Kraft code that gives the philosopher's trillion -/

/-- A fixed-length address code: 120 bits for each of the first `2^120` ranks. Its total mass
is `1`. -/
def flatCode (r : ℕ) : ℚ := if r < 2 ^ 120 then 1 / 2 ^ 120 else 0

theorem sum_flatCode {n : ℕ} (hn : n ≤ 2 ^ 120) : ∑ r ∈ range n, flatCode r = n / 2 ^ 120 := by
  have : ∀ r ∈ range n, flatCode r = 1 / 2 ^ 120 := fun r hr => by
    simp only [flatCode]; rw [ite_eq_left (lt_of_lt_of_le (mem_range.1 hr) hn)]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]; ring

/-- `flatCode` satisfies Kraft's inequality on Bostrom's larger world (`10³⁶` observers). -/
theorem sum_flatCode_le_one : ∑ r ∈ range (10 ^ 36), flatCode r ≤ 1 := by
  rw [sum_flatCode (by norm_num)]; norm_num

/-- **A Kraft-bounded address code gives the philosopher's full trillion.** On Bostrom's
numbers `flatCode` multiplies the odds of `T₁` against `T₂` by `10⁻¹²`, exactly as weight one
per observer does (`presumptuous_bostrom`). -/
theorem presumptuous_flatCode :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
      (fun _ => ()) id) (lin Bool) (codeBridge flatCode) blankHistory true false =
        1 / 10 ^ 12 := by
  rw [presumptuous_code]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [sum_flatCode (by norm_num), sum_flatCode (by norm_num)]
  norm_num

/-- The floor of `le_odds_code` for `flatCode` on Bostrom's numbers is `10²⁴/2¹²⁰ < 10⁻¹²`: the
bound does not exclude the trillion. -/
theorem flatCode_floor_lt :
    (1 / 2 : ℚ) / (1 / 2) * ∑ r ∈ range (10 ^ 24), flatCode r < 1 / 10 ^ 12 := by
  rw [sum_flatCode (by norm_num)]; norm_num

/-- **Against a Kraft address code the census is the heavier bridge.** For the observer of rank
`0` in either of Bostrom's two worlds, the census's weight is `2^120 / N w ≥ 1` times that of
`flatCode`. Compare `rho_census_eq_rho_address_div`, whose `1 / N w` is relative to the
unnormalised `address`. -/
theorem rho_census_eq_rho_flatCode_mul (prior : Bool → ℚ) (w : Bool) :
    rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (census (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)) {w}
        (rankHistory 0) =
      (2 ^ 120 / ((if w then 10 ^ 24 else 10 ^ 36 : ℕ) : ℚ)) *
      rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (codeBridge flatCode) {w} (rankHistory 0) := by
  rw [rho_rank, rho_rank]
  cases w <;> simp [census_sel, codeBridge, flatCode, Stage.birthRank] <;> ring

/-! ## 3. Adam and Eve (*Anthropic Bias*, ch. 9)

An event has prior probability `p`. The couple "form the firm intention that unless a wounded
deer limps by their cave, they will have a child", and a child brings `M` further humans. So
the population is `2` if the event happens and `2 + M` otherwise. They know their birth ranks
(`0` and `1`), and whether the event happened is what they observe later. -/

/-- The prior of a plan: the event (`true`) has probability `p`. -/
def planPrior (p : ℚ) (w : Bool) : ℚ := if w then p else 1 - p

/-- The population under a plan with `M` descendants unless the event happens. -/
def planN (M : ℕ) (w : Bool) : ℕ := if w then 2 else 2 + M

/-- The experiment of a plan: birth ranks are known, and the event is observed later. -/
abbrev plan (p : ℚ) (M : ℕ) : Experiment Bool Stage (Obs ℕ Bool) :=
  pop (planPrior p) (planN M) id id

theorem rho_plan (p : ℚ) (M : ℕ) (b : Bridge Bool Stage) (F : Finset Bool) (r : ℕ) :
    rho (plan p M) (lin Bool) b F (rankHistory r) =
      ∑ w ∈ F, rho (plan p M) (lin Bool) b {w} (rankHistory r) := by
  simp only [rho, sum_singleton]

theorem univ_bool : (univ : Finset Bool) = {true, false} := by decide

/-- **A plan under SSA.** For Adam or Eve (`r < 2`), the census credence that the event
happens is `p (2 + M) / (p (2 + M) + 2 (1 - p))`. -/
theorem plan_census_cred (p : ℚ) (M : ℕ) {r : ℕ} (hr : r < 2) :
    cred (plan p M) (lin Bool) (census (plan p M) (lin Bool)) {true} (rankHistory r) =
      p * (2 + M) / (p * (2 + M) + 2 * (1 - p)) := by
  have h2 : r < 2 + M := by omega
  rw [cred, rho_plan p M _ univ, univ_bool, sum_pair (by decide), rho_rank, rho_rank]
  simp only [planPrior, planN, ite_true, hr, h2, census_sel, Bool.false_eq_true, ite_false]
  have hM : (2 + M : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The stream's prediction that the event will be observed is that credence: this is Adam's
expectation of the deer. An instance of `predict_eq_cred`, true by construction. -/
theorem plan_predict (p : ℚ) (M : ℕ) (b : Bridge Bool Stage) (r : ℕ) :
    rho (plan p M) (lin Bool) b univ [.label r, .outcome true] /
        rho (plan p M) (lin Bool) b univ (rankHistory r) =
      cred (plan p M) (lin Bool) b {true} (rankHistory r) := by
  rw [predict_eq_cred]
  congr 2

/-- **With no plan the census credence is the prior.** -/
theorem plan_census_zero (p : ℚ) {r : ℕ} (hr : r < 2) :
    cred (plan p 0) (lin Bool) (census (plan p 0) (lin Bool)) {true} (rankHistory r) = p := by
  rw [plan_census_cred p 0 hr]
  have : p * (2 + ((0 : ℕ) : ℚ)) + 2 * (1 - p) = 2 := by push_cast; ring
  rw [this]
  push_cast
  ring

/-- **The plan moves the census credence.** For `0 < p < 1` and `M ≠ 0` the census credence
that the event happens is strictly above its prior `p`. -/
theorem lt_plan_census_cred {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) {M : ℕ} (hM : M ≠ 0) {r : ℕ}
    (hr : r < 2) :
    p < cred (plan p M) (lin Bool) (census (plan p M) (lin Bool)) {true} (rankHistory r) := by
  rw [plan_census_cred p M hr]
  have hM' : (0 : ℚ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hden : 0 < p * (2 + M) + 2 * (1 - p) := by nlinarith
  rw [lt_div_iff₀ hden]
  nlinarith [mul_pos hp0 hM', mul_pos (mul_pos hp0 hM') (sub_pos.2 hp1)]

/-- **A plan under SIA.** Under the address bridge the credence is the prior, whatever the
plan. -/
theorem plan_address_cred (p : ℚ) (M : ℕ) {r : ℕ} (hr : r < 2) :
    cred (plan p M) (lin Bool) address {true} (rankHistory r) = p := by
  rw [doomsday_address_cred (planPrior p) (planN M) id
    (fun w => by cases w <;> simp [planN] <;> omega), univ_bool, sum_pair (by decide)]
  simp [planPrior]

/-- **The census credence tends to one** as the number of intended descendants grows, for any
prior `p > 0`: "Adam can then put his feet up and rationally expect with near certainty that a
wounded deer [...] will soon stroll by." -/
theorem tendsto_plan_census {p : ℚ} (hp : 0 < p) {r : ℕ} (hr : r < 2) :
    Filter.Tendsto (fun M : ℕ => ((cred (plan p M) (lin Bool) (census (plan p M) (lin Bool))
      {true} (rankHistory r) : ℚ) : ℝ)) Filter.atTop (nhds 1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ∀ M : ℕ, ((cred (plan p M) (lin Bool) (census (plan p M) (lin Bool))
      {true} (rankHistory r) : ℚ) : ℝ) = (p : ℝ) / (p + 2 * (1 - p) / (2 + M)) := by
    intro M
    rw [plan_census_cred p M hr]
    have hM : (2 + M : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  simp_rw [e]
  have h1 : Filter.Tendsto (fun M : ℕ => (2 + M : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun M : ℕ => 2 * (1 - (p : ℝ)) / (2 + M)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h1
  have h3 : Filter.Tendsto (fun M : ℕ => (p : ℝ) + 2 * (1 - (p : ℝ)) / (2 + M)) Filter.atTop
      (nhds (p + 0)) := tendsto_const_nhds.add h2
  have h4 := (tendsto_const_nhds (x := (p : ℝ))).div h3 (by rw [add_zero]; exact hp'.ne')
  rwa [add_zero, div_self hp'.ne'] at h4

/-- **Lazy Adam** (second experiment; a *future* event). "The prior probability of a wounded
deer limping by their cave that morning is one in ten thousand, say." With a billion intended
descendants the census credence that the deer comes exceeds `0.9999`. -/
theorem lazyAdam_census :
    9999 / 10000 < cred (plan (1 / 10000) (10 ^ 9)) (lin Bool)
      (census (plan (1 / 10000) (10 ^ 9)) (lin Bool)) {true} (rankHistory 0) := by
  rw [plan_census_cred _ _ (by norm_num)]
  norm_num

/-- Under the address bridge Lazy Adam's credence stays at the prior. -/
theorem lazyAdam_address :
    cred (plan (1 / 10000) (10 ^ 9)) (lin Bool) address {true} (rankHistory 0) = 1 / 10000 :=
  plan_address_cred _ _ (by norm_num)

/-- **Eve's Card Trick** (third experiment; a *past* event, not yet observed). "They form the
firm intention to have a child unless the dame of spades is top. They can then be virtually
certain that when they look at the first card, they will indeed find the dame of spades." The
card is one of `52`; the computation is Lazy Adam's with another prior. -/
theorem eveCard_census :
    9999 / 10000 < cred (plan (1 / 52) (10 ^ 9)) (lin Bool)
      (census (plan (1 / 52) (10 ^ 9)) (lin Bool)) {true} (rankHistory 1) := by
  rw [plan_census_cred _ _ (by norm_num)]
  norm_num

/-- **The serpent's argument** (first experiment). With prior `1/2` for "no child" and more
than `2·10⁹` descendants otherwise, Eve's census credence that she will have a child is below
`10⁻⁹`: "Eve has to conclude that the risk of her getting pregnant is negligible." -/
theorem eve_census_lt {M : ℕ} (hM : 2 * 10 ^ 9 ≤ M) :
    cred (plan (1 / 2) M) (lin Bool) (census (plan (1 / 2) M) (lin Bool)) {false}
      (rankHistory 1) < 1 / 10 ^ 9 := by
  have h2 : 1 < 2 + M := by omega
  have hM' : (2 * 10 ^ 9 : ℚ) ≤ M := by exact_mod_cast hM
  rw [cred, rho_plan (1 / 2) M _ univ, univ_bool, sum_pair (by decide), rho_rank, rho_rank]
  simp only [planPrior, planN, ite_true, h2, census_sel, Bool.false_eq_true, ite_false]
  have h0 : (0 : ℚ) < 2 + M := by positivity
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (1 / 2 : ℚ) * (1 / (2 + M)) * (2 + M) = 1 / 2 := by field_simp
  nlinarith [mul_pos h0 h0, one_div_pos.2 h0]

/-! ## 4. UN++ (*Anthropic Bias*, ch. 9)

"For each hypothetical gamma ray burst in this series, astronomical observations give a 90%
chance of it coming about. UN++ [...] decides that if the burst happens, it will build more
space colonies so as to increase the total number of humans that will ever have lived by a
factor of `m`. [...] UN++ can then be confident that the gamma ray bursts will not happen,
provided `m` is sufficiently great compared to `n`."

Worlds are burst patterns `w : Fin n → Bool`; the population is `N₀ · m ^ (number of bursts)`;
the observer is a present human, of rank `0`; the bursts are observed later. -/

/-- Number of bursts in the pattern `w`. -/
def bursts {n : ℕ} (w : Fin n → Bool) : ℕ := (univ.filter fun i => w i = true).card

/-- Population under UN++'s resolution. -/
def unppN (n N₀ m : ℕ) (w : Fin n → Bool) : ℕ := N₀ * m ^ bursts w

/-- The pattern with no bursts. -/
def noBursts (n : ℕ) : Fin n → Bool := fun _ => false

/-- Independent bursts, each with probability `9/10`. -/
def burstPrior (n : ℕ) (w : Fin n → Bool) : ℚ := ∏ i, if w i then 9 / 10 else 1 / 10

/-- The experiment of UN++. -/
abbrev unpp (n N₀ m : ℕ) : Experiment (Fin n → Bool) Stage (Obs ℕ (Fin n → Bool)) :=
  pop (burstPrior n) (unppN n N₀ m) id id

theorem bursts_noBursts (n : ℕ) : bursts (noBursts n) = 0 := by simp [bursts, noBursts]

theorem unppN_pos {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) (w : Fin n → Bool) :
    0 < unppN n N₀ m w :=
  Nat.mul_pos (Nat.pos_of_ne_zero hN₀) (pow_pos (Nat.pos_of_ne_zero hm) _)

/-- **UN++ under SSA, odds form.** For any prior, the census divides the odds of a pattern
with `k` bursts against no bursts by `m ^ k`. -/
theorem unpp_census_odds {n : ℕ} (prior : (Fin n → Bool) → ℚ) {N₀ m : ℕ} (hN₀ : N₀ ≠ 0)
    (hm : m ≠ 0) (w : Fin n → Bool) :
    odds (pop prior (unppN n N₀ m) id id) (lin _)
        (census (pop prior (unppN n N₀ m) id id) (lin _)) (rankHistory 0) w (noBursts n) =
      prior w / prior (noBursts n) / (m : ℚ) ^ bursts w := by
  rw [doomsday_census prior (unppN n N₀ m) id (unppN_pos hN₀ hm w) (unppN_pos hN₀ hm _)]
  have hN : (N₀ : ℚ) ≠ 0 := by exact_mod_cast hN₀
  have hm' : (m : ℚ) ^ bursts w ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  simp only [unppN, bursts_noBursts, pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
  rw [div_mul_eq_div_div, div_self hN, one_div, ← div_eq_mul_inv]

theorem inv_unppN {n N₀ m : ℕ} (w : Fin n → Bool) :
    (1 : ℚ) / (unppN n N₀ m w : ℕ) = 1 / N₀ * ∏ i, (if w i then 1 / (m : ℚ) else 1) := by
  have hp : ∏ i, (if w i then 1 / (m : ℚ) else 1) = 1 / (m : ℚ) ^ bursts w := by
    rw [bursts, ← prod_filter, prod_const, one_div_pow]
  rw [hp, unppN, Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]

/-- The census weight of the present human in the world `w`. -/
theorem rho_unpp_census {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) (w : Fin n → Bool) :
    rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {w} (rankHistory 0) =
      1 / N₀ * ∏ i, (if w i then 9 / 10 * (1 / (m : ℚ)) else 1 / 10) := by
  rw [rho_rank, ite_eq_left (unppN_pos hN₀ hm w), census_sel, inv_unppN, burstPrior, mul_left_comm,
    ← prod_mul_distrib]
  congr 2
  funext i
  split_ifs <;> ring

/-- **UN++ under SSA, Bostrom's claim.** With independent `90%` bursts, the census credence
that no burst happens is `(m / (m + 9))^n`. The prior probability is `(1/10)^n`. -/
theorem unpp_census {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    cred (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {noBursts n} (rankHistory 0) =
      ((m : ℚ) / (m + 9)) ^ n := by
  have hN : (N₀ : ℚ) ≠ 0 := by exact_mod_cast hN₀
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hm9 : (m : ℚ) + 9 ≠ 0 := by positivity
  have hden : rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) univ (rankHistory 0) =
      1 / N₀ * (9 / 10 * (1 / (m : ℚ)) + 1 / 10) ^ n := by
    have : rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) univ (rankHistory 0) =
        ∑ w, rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {w} (rankHistory 0) := by
      simp only [rho, sum_singleton]
    rw [this]
    simp_rw [rho_unpp_census hN₀ hm]
    rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
      (if b then 9 / 10 * (1 / (m : ℚ)) else 1 / 10))]
    simp
  have hnum : rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {noBursts n}
      (rankHistory 0) = 1 / N₀ * (1 / 10) ^ n := by
    rw [rho_unpp_census hN₀ hm]
    simp [noBursts]
  rw [cred, hnum, hden, mul_div_mul_left _ _ (one_div_ne_zero hN), ← div_pow]
  congr 1
  field_simp
  ring

/-- **UN++ under SIA.** The address bridge returns the prior `(1/10)^n` for "no bursts",
whatever UN++ resolves. -/
theorem unpp_address {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    cred (unpp n N₀ m) (lin _) address {noBursts n} (rankHistory 0) = (1 / 10 : ℚ) ^ n := by
  rw [doomsday_address_cred (burstPrior n) (unppN n N₀ m) id (fun w => unppN_pos hN₀ hm w),
    sum_singleton]
  have hsum : ∑ w, burstPrior n w = 1 := by
    simp only [burstPrior]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => (if b then (9 / 10 : ℚ) else 1 / 10))]
    simp
    norm_num
  rw [hsum, div_one]
  simp [burstPrior, noBursts]

/-- For fixed `n`, the census credence of "no bursts" tends to `1` as `m → ∞`. -/
theorem tendsto_unpp_census (n : ℕ) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) :
    Filter.Tendsto (fun m : ℕ => ((cred (unpp n N₀ (m + 1)) (lin _)
        (census (unpp n N₀ (m + 1)) (lin _)) {noBursts n} (rankHistory 0) : ℚ) : ℝ))
      Filter.atTop (nhds 1) := by
  have e : ∀ m : ℕ, ((cred (unpp n N₀ (m + 1)) (lin _) (census (unpp n N₀ (m + 1)) (lin _))
      {noBursts n} (rankHistory 0) : ℚ) : ℝ) = (1 - 9 / ((m : ℝ) + 10)) ^ n := by
    intro m
    rw [unpp_census hN₀ (Nat.succ_ne_zero m)]
    have h : ((m : ℝ) + 10) ≠ 0 := by positivity
    push_cast
    congr 1
    field_simp
    ring
  simp_rw [e]
  have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 10) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun m : ℕ => 9 / ((m : ℝ) + 10)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h1
  have h3 : Filter.Tendsto (fun m : ℕ => 1 - 9 / ((m : ℝ) + 10)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h2
  have h4 := h3.pow n
  simpa using h4

/-- An instance: two bursts and a factor of a thousand give census credence above `0.98` that
neither burst happens, against a prior of `1/100`. -/
example :
    98 / 100 < cred (unpp 2 1 1000) (lin _) (census (unpp 2 1 1000) (lin _)) {noBursts 2}
      (rankHistory 0) ∧
    cred (unpp 2 1 1000) (lin _) address {noBursts 2} (rankHistory 0) = 1 / 100 := by
  rw [unpp_census one_ne_zero (by norm_num), unpp_address one_ne_zero (by norm_num)]
  norm_num

end SOA.Papers.Bostrom
