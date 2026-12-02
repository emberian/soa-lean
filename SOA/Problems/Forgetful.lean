import SOA.Problems.Basic
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Forgetful Sleeping Beauty: is forgetting death? (Armstrong, SOA post §2.3)

Beauty is briefed on Sunday and woken on Monday. On tails her memory of Monday is erased and
she is woken again on Tuesday. On Wednesday she wakes once more, never having been told the day
or the coin, remembering one awakening.

Rather than writing down three unrelated streams with stipulated weights and stipulating that
the `(T, Mon)` stream stops, this file models one agent with four stages `sun, mon, tue, wed`
and two lineages that differ at exactly one place:

* `bodyLineage`: `sun → mon → tue → wed` on tails. One body, which never dies.
* `memLineage`: Tuesday's Beauty starts from Sunday's memories, so `tue`'s parent is `sun`.
  The memory forest on tails is a fork at `sun` with branches `mon` and `tue → wed`.

`dupElim` is the experiment the post compares this with: Beauty is duplicated on tails and one
copy is eliminated after waking. Its body lineage is `memLineage` (the stages `mon`, `tue` are
then the two copies), and nobody forgets anything.

A bridge is three weights: `hW b` (heads), `tW b` (the tails stream that reaches Wednesday),
`tM b` (the tails stream of Monday's awakening).

## Results, by bridge choice

**Choice M: threads of the memory lineage** (SOA as stated: a stream is what is remembered).
The results stated with `cred` are for bridges that are **sure to wake** (they weigh threads
only). The forward slot bridge, which follows Sunday's Beauty to an awakening slot and halts
if it is empty, is `forwardAddress`: `credAll_forwardAddress` gives it `1/2` on Sunday, `1/3`
at an awakening and `1/2` on Wednesday.

* `ended_wake`: the weight of streams that end at the awakening is `tM / 2`: the `(T, Mon)`
  stream has no continuation; rather than being stipulated, this is computed from the fact
  that no later stage inherits Monday's memories.
* `cred_wake_eq_cred_sun`, `cred_wake_of_calibrated`: waking is certain, so the awakening
  credence is Sunday's, and a bridge that gives the fair coin `1/2` on Sunday is a halfer
  during the experiment. `awakening_cells_of_calibrated`: with equal weight on the two tails
  streams the three awakenings get Armstrong's `1/2, 1/4, 1/4`.
* `half_lt_cred_wed_of_calibrated`, `cred_wed_of_calibrated`: on Wednesday such a bridge gives
  heads more than `1/2`, and `2/3` with equal tails weights: the post's "two-thirder".
* `forgettingIsDeath_memory`: under this choice forgetful Beauty and `dupElim` have the same
  credences at every history, for every bridge. True by `memLineage`, and labelled as such.

**Choice B: threads of the body lineage**, with a rule locating "I remember `h`" on the body's
life (`Centring.exist`: some stage of the body remembers `h`; `Centring.count`: once per such
stage).

* `credC_body_exist`: `P(H) = hW / (hW + tW)` at all three histories. Calibrated on Sunday it is
  `1/2` throughout (`credC_body_exist_of_calibrated`), Wednesday included. This is the
  "merger" reading of the post's footnote.
* `credC_body_count`: calibrated on Sunday, `1/2` on Sunday, `1/3` on waking, `1/2` on
  Wednesday (`credC_body_count_of_calibrated`): the thirder. `not_isSemimeasure_rhoC_count`:
  its weights are not a semimeasure on remembered histories (the awakening weighs more than
  Sunday), the precise sense of "forgetting tends to break the consistency properties".
* `not_forgettingIsDeath_body`: under either body rule, forgetful Beauty and `dupElim` differ.
  `wednesday_body_ne_death`: with both calibrated on Sunday, Wednesday's credence is `1/2` for
  forgetful Beauty and more than `1/2` for the survivor of `dupElim`.

So "forgetting = death" is equivalent to choosing the memory lineage, and it is observable: it
is the difference between `1/2` and `2/3` on Wednesday.

## Modelling choices

* Uniform slot weights `(1/4, 1/4, 1/4)` correspond to the backward slot bridge: sure to wake,
  with credence `1/3` on Sunday. Read forwards, the slot bridge is Sunday-calibrated, a thirder
  during the experiment, and returns to `1/2` on Wednesday (`credAll_forwardAddress`). Thus the
  thirder's `1/3` is available both as a halting bridge on memory threads and as the body
  lineage with the counting rule; the latter is not a semimeasure on remembered histories.
* `half_lt_cred_wed_of_calibrated` (more than `1/2` on Wednesday) is for calibrated bridges
  that are sure to wake.
* `not_forgettingIsDeath_body` is weak: its witness is a Sunday difference between the
  unnormalised address weights in the two experiments, and `ForgettingIsDeath` amounts to "the
  rule does not read `body`". For one and the same bridge the Wednesday credences agree, so
  there is no Wednesday witness; the content is `wednesday_body_ne_death`, which compares
  bridges calibrated separately.

Reference: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`), §2.3 and
footnote `5r2d68xam4e`.
-/

open Finset

namespace SOA.Problems.Forgetful

/-- The stages of forgetful Sleeping Beauty. -/
inductive Stage
  /-- Sunday, briefed. -/
  | sun
  /-- The Monday awakening. -/
  | mon
  /-- The Tuesday awakening (tails only). -/
  | tue
  /-- Wednesday, after the experiment. -/
  | wed
  deriving DecidableEq

instance : Fintype Stage := ⟨{.sun, .mon, .tue, .wed}, by rintro (_ | _ | _ | _) <;> simp⟩

/-- What a stage can observe. She is never told the day or the coin. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening during the experiment. -/
  | wake
  /-- Waking on Wednesday. -/
  | wednesday
  deriving DecidableEq

instance : Fintype Obs := ⟨{.sunday, .wake, .wednesday}, by rintro (_ | _ | _) <;> simp⟩

theorem Obs.sum_eq {M : Type*} [AddCommMonoid M] (f : Obs → M) :
    ∑ a, f a = f .sunday + f .wake + f .wednesday := by
  rw [show (univ : Finset Obs) = {.sunday, .wake, .wednesday} from rfl,
    sum_insert (by decide), sum_pair (by decide), add_assoc]

/-- The last awakening before Wednesday: Monday on heads, Tuesday on tails. -/
def lastAwakening : Coin → Stage
  | .H => .mon
  | .T => .tue

/-- Physical continuity: one body, `sun → mon → (tue →) wed`. -/
def bodyLineage (c : Coin) : Lineage Stage where
  parent
    | .sun => none
    | .mon => some .sun
    | .tue => some .mon
    | .wed => some (lastAwakening c)
  rank
    | .sun => 0
    | .mon => 1
    | .tue => 2
    | .wed => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> cases c <;> simp [lastAwakening]

/-- Psychological continuity: Tuesday's Beauty starts from Sunday's memories, Monday's having
been erased. Wednesday's Beauty remembers her last awakening. -/
def memLineage (c : Coin) : Lineage Stage where
  parent
    | .sun => none
    | .mon => some .sun
    | .tue => some .sun
    | .wed => some (lastAwakening c)
  rank
    | .sun => 0
    | .mon => 1
    | .tue => 2
    | .wed => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> cases c <;> simp [lastAwakening]

/-- The stages of each world. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .mon, .wed}
  | .T => univ

/-- What each stage observes. -/
def obs : Stage → Obs
  | .sun => .sunday
  | .mon => .wake
  | .tue => .wake
  | .wed => .wednesday

/-- Forgetful Sleeping Beauty (Armstrong §2.3). -/
def forgetful : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body := bodyLineage
  memory := memLineage
  obs _ := obs

/-- Duplication with elimination: on tails Sunday's Beauty is duplicated into the copies `mon`
and `tue`; the copy `mon` is eliminated after waking and the copy `tue` lives to Wednesday.
Nobody forgets: the body lineage is the memory lineage. -/
def dupElim : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body := memLineage
  memory := memLineage
  obs _ := obs

/-- Sunday's history. -/
abbrev hSun : List Obs := [.sunday]
/-- The history at an awakening. -/
abbrev hWake : List Obs := [.sunday, .wake]
/-- The history on Wednesday. -/
abbrev hWed : List Obs := [.sunday, .wake, .wednesday]

/-- The weight of the heads thread. -/
abbrev hW (b : Bridge Coin Stage) : ℚ := b.sel .H .wed
/-- The weight of the tails thread that reaches Wednesday. -/
abbrev tW (b : Bridge Coin Stage) : ℚ := b.sel .T .wed
/-- The weight of the tails thread of Monday's awakening (a thread of the memory lineage only). -/
abbrev tM (b : Bridge Coin Stage) : ℚ := b.sel .T .mon

@[simp] theorem prior_eq (c : Coin) : forgetful.prior c = 1 / 2 := rfl

/-! ### The two lineages differ exactly at the erasure -/

/-- Erasure is a disagreement between the lineages, and Tuesday is the only one. -/
theorem parent_ne_iff (c : Coin) (s : Stage) :
    (bodyLineage c).parent s ≠ (memLineage c).parent s ↔ s = .tue := by
  cases s <;> simp [bodyLineage, memLineage]

/-- What Tuesday's Beauty remembers and what her body has lived through. -/
theorem recall_tue : forgetful.recall .T .tue = hWake ∧
    forgetful.lived .T .tue = [.sunday, .wake, .wake] := ⟨rfl, rfl⟩

/-- The body does not die on tails: its one thread runs through both awakenings. -/
theorem lived_wed_tails : forgetful.lived .T .wed = [.sunday, .wake, .wake, .wednesday] := rfl

/-! ### Choice M: threads of the memory lineage -/

theorem threads_memory_heads : threads forgetful forgetful.memory .H = {.wed} := by decide
theorem threads_memory_tails : threads forgetful forgetful.memory .T = {.mon, .wed} := by decide

theorem stream_memory_wed (c : Coin) : stream forgetful forgetful.memory c .wed = hWed := by
  cases c <;> rfl

theorem stream_memory_mon : stream forgetful forgetful.memory .T .mon = hWake := rfl

theorem posOn_memory_iff (b : Bridge Coin Stage) :
    b.PosOn forgetful forgetful.memory ↔ 0 < hW b ∧ 0 < tW b ∧ 0 < tM b := by
  constructor
  · intro h
    exact ⟨h .H _ (by simp [threads_memory_heads]), h .T _ (by simp [threads_memory_tails]),
      h .T _ (by simp [threads_memory_tails])⟩
  · rintro ⟨h1, h2, h3⟩ c t ht
    cases c
    · rw [threads_memory_heads, mem_singleton] at ht; subst ht; exact h1
    · rw [threads_memory_tails, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [h3, h2]

theorem rho_sun (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hSun = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b univ hSun = 1 / 2 * (hW b + tW b + tM b) := by
  constructor
  · simp [rho, threads_memory_heads, stream_memory_wed]
  · simp [rho, Coin.sum_eq, threads_memory_heads, threads_memory_tails, stream_memory_wed,
      stream_memory_mon]
    ring

theorem rho_wake (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hWake = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b univ hWake = 1 / 2 * (hW b + tW b + tM b) := by
  constructor
  · simp [rho, threads_memory_heads, stream_memory_wed]
  · simp [rho, Coin.sum_eq, threads_memory_heads, threads_memory_tails, stream_memory_wed,
      stream_memory_mon]
    ring

theorem rho_wed (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hWed = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b {.T} hWed = 1 / 2 * tW b ∧
      rho forgetful forgetful.memory b univ hWed = 1 / 2 * (hW b + tW b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rho, threads_memory_heads, stream_memory_wed]
  · simp [rho, threads_memory_tails, stream_memory_wed, stream_memory_mon]
  · simp [rho, Coin.sum_eq, threads_memory_heads, threads_memory_tails, stream_memory_wed,
      stream_memory_mon]
    ring

/-- **The `(T, Mon)` stream ends at the awakening**: nobody inherits Monday's memories. -/
theorem ended_wake (b : Bridge Coin Stage) :
    ended forgetful forgetful.memory b {.T} hWake = 1 / 2 * tM b ∧
      ended forgetful forgetful.memory b {.H} hWake = 0 := by
  constructor
  · simp [ended, threads_memory_tails, stream_memory_wed, stream_memory_mon]
  · simp [ended, threads_memory_heads, stream_memory_wed]

/-- Sunday's credence in heads. -/
theorem cred_sun (b : Bridge Coin Stage) :
    cred forgetful forgetful.memory b {.H} hSun = hW b / (hW b + tW b + tM b) := by
  rw [cred, (rho_sun b).1, (rho_sun b).2, mul_div_mul_left _ _ (by norm_num)]

/-- **The awakening credence is Sunday's**, for every bridge on threads (sure to wake) and every
event: waking is then certain. A forward bridge with weight on `sun` breaks this
(`credAll_forwardAddress`). -/
theorem cred_wake_eq_cred_sun (b : Bridge Coin Stage) (E : Finset Coin) :
    cred forgetful forgetful.memory b E hWake = cred forgetful forgetful.memory b E hSun := by
  refine cred_append_singleton_of_certain forgetful forgetful.memory b E (h := hSun)
    (a := .wake) ?_
  intro c t ht _
  cases c
  · rw [threads_memory_heads, mem_singleton] at ht; subst ht; decide
  · rw [threads_memory_tails, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide

/-- Wednesday's credence in heads. -/
theorem cred_wed (b : Bridge Coin Stage) :
    cred forgetful forgetful.memory b {.H} hWed = hW b / (hW b + tW b) := by
  rw [cred, (rho_wed b).1, (rho_wed b).2.2, mul_div_mul_left _ _ (by norm_num)]

/-- The bridge gives the untossed fair coin its chance on Sunday. -/
def Calibrated (b : Bridge Coin Stage) : Prop :=
  cred forgetful forgetful.memory b {.H} hSun = 1 / 2

theorem calibrated_iff {b : Bridge Coin Stage} (hb : b.PosOn forgetful forgetful.memory) :
    Calibrated b ↔ hW b = tW b + tM b := by
  obtain ⟨h1, h2, h3⟩ := (posOn_memory_iff b).1 hb
  rw [Calibrated, cred_sun, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **In the experiment a calibrated bridge is a halfer.** -/
theorem cred_wake_of_calibrated {b : Bridge Coin Stage} (hc : Calibrated b) :
    cred forgetful forgetful.memory b {.H} hWake = 1 / 2 := by
  rw [cred_wake_eq_cred_sun]; exact hc

/-- **Armstrong's three streams**: seen from an awakening, `1/2` on `(H, Mon)` (the heads
stream), `1/4` on `(T, Mon)` (the stream that ends here), `1/4` on `(T, Tue)` (the tails stream
that goes on to Wednesday). -/
theorem awakening_cells_of_calibrated {b : Bridge Coin Stage}
    (hb : b.PosOn forgetful forgetful.memory) (hc : Calibrated b) (hi : tW b = tM b) :
    rho forgetful forgetful.memory b {.H} hWed / rho forgetful forgetful.memory b univ hWake
        = 1 / 2 ∧
      ended forgetful forgetful.memory b {.T} hWake / rho forgetful forgetful.memory b univ hWake
        = 1 / 4 ∧
      rho forgetful forgetful.memory b {.T} hWed / rho forgetful forgetful.memory b univ hWake
        = 1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := (posOn_memory_iff b).1 hb
  have e := (calibrated_iff hb).1 hc
  rw [(rho_wed b).1, (rho_wed b).2.1, (ended_wake b).1, (rho_wake b).2, e, hi]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **On Wednesday a calibrated sure-to-wake bridge gives heads more than `1/2`**: the stream
that ended took tails weight with it. The forward slot bridge is calibrated and gives `1/2`
(`credAll_forwardAddress`). -/
theorem half_lt_cred_wed_of_calibrated {b : Bridge Coin Stage}
    (hb : b.PosOn forgetful forgetful.memory) (hc : Calibrated b) :
    1 / 2 < cred forgetful forgetful.memory b {.H} hWed := by
  obtain ⟨h1, h2, h3⟩ := (posOn_memory_iff b).1 hb
  rw [cred_wed, (calibrated_iff hb).1 hc, lt_div_iff₀ (by positivity)]
  linarith

/-- **The post's two-thirder**: with equal weight on the two tails streams, Wednesday is `2/3`. -/
theorem cred_wed_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn forgetful forgetful.memory)
    (hc : Calibrated b) (hi : tW b = tM b) :
    cred forgetful forgetful.memory b {.H} hWed = 2 / 3 := by
  obtain ⟨h1, h2, h3⟩ := (posOn_memory_iff b).1 hb
  rw [cred_wed, (calibrated_iff hb).1 hc, hi, div_eq_iff (by positivity)]
  ring

/-- The census bridge of the memory lineage meets the hypotheses above. -/
theorem census_memory_calibrated :
    (census forgetful forgetful.memory).PosOn forgetful forgetful.memory ∧
      Calibrated (census forgetful forgetful.memory) ∧
      tW (census forgetful forgetful.memory) = tM (census forgetful forgetful.memory) := by
  have hs : ∀ t, (census forgetful forgetful.memory).sel .H t = 1 ∧
      (census forgetful forgetful.memory).sel .T t = 1 / 2 := fun t => by
    simp [census, threads_memory_heads, threads_memory_tails]
  have hp : (census forgetful forgetful.memory).PosOn forgetful forgetful.memory := by
    rw [posOn_memory_iff]; simp only [hW, tW, tM, (hs _).1, (hs _).2]; norm_num
  refine ⟨hp, (calibrated_iff hp).2 ?_, ?_⟩
  · simp only [hW, tW, tM, (hs _).1, (hs _).2]; norm_num
  · simp only [tW, tM, (hs _).2]

/-! ### Choice B: threads of the body lineage -/

theorem threads_body (c : Coin) : threads forgetful forgetful.body c = {.wed} := by
  cases c <;> decide

theorem occurrences_body_sun (c : Coin) : occurrences forgetful forgetful.body c .wed hSun = 1 := by
  cases c <;> decide

theorem occurrences_body_wake :
    occurrences forgetful forgetful.body .H .wed hWake = 1 ∧
      occurrences forgetful forgetful.body .T .wed hWake = 2 := by
  constructor <;> decide

theorem occurrences_body_wed (c : Coin) : occurrences forgetful forgetful.body c .wed hWed = 1 := by
  cases c <;> decide

theorem rhoC_body_sun (κ : Centring) (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body κ b {.H} hSun = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body κ b univ hSun = 1 / 2 * (hW b + tW b) := by
  constructor <;> cases κ <;>
    simp [rhoC, Coin.sum_eq, threads_body, occurrences_body_sun, Centring.weight] <;> ring

theorem rhoC_body_wed (κ : Centring) (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body κ b {.H} hWed = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body κ b univ hWed = 1 / 2 * (hW b + tW b) := by
  constructor <;> cases κ <;>
    simp [rhoC, Coin.sum_eq, threads_body, occurrences_body_wed, Centring.weight] <;> ring

theorem rhoC_body_wake_exist (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body .exist b {.H} hWake = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body .exist b univ hWake = 1 / 2 * (hW b + tW b) := by
  constructor
  · simp [rhoC, threads_body, occurrences_body_wake, Centring.weight]
  · simp [rhoC, Coin.sum_eq, threads_body, occurrences_body_wake, Centring.weight]
    ring

theorem rhoC_body_wake_count (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body .count b {.H} hWake = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body .count b univ hWake = 1 / 2 * (hW b + 2 * tW b) := by
  constructor
  · simp [rhoC, threads_body, occurrences_body_wake, Centring.weight]
  · simp [rhoC, Coin.sum_eq, threads_body, occurrences_body_wake, Centring.weight]
    ring

/-- Sunday's and Wednesday's credence under either body rule. -/
theorem credC_body_sun_wed (κ : Centring) (b : Bridge Coin Stage) :
    credC forgetful forgetful.body κ b {.H} hSun = hW b / (hW b + tW b) ∧
      credC forgetful forgetful.body κ b {.H} hWed = hW b / (hW b + tW b) := by
  constructor
  · rw [credC, (rhoC_body_sun κ b).1, (rhoC_body_sun κ b).2, mul_div_mul_left _ _ (by norm_num)]
  · rw [credC, (rhoC_body_wed κ b).1, (rhoC_body_wed κ b).2, mul_div_mul_left _ _ (by norm_num)]

/-- The existential rule at an awakening. -/
theorem credC_body_exist (b : Bridge Coin Stage) :
    credC forgetful forgetful.body .exist b {.H} hWake = hW b / (hW b + tW b) := by
  rw [credC, (rhoC_body_wake_exist b).1, (rhoC_body_wake_exist b).2,
    mul_div_mul_left _ _ (by norm_num)]

/-- The counting rule at an awakening: the tails body is counted twice. -/
theorem credC_body_count (b : Bridge Coin Stage) :
    credC forgetful forgetful.body .count b {.H} hWake = hW b / (hW b + 2 * tW b) := by
  rw [credC, (rhoC_body_wake_count b).1, (rhoC_body_wake_count b).2,
    mul_div_mul_left _ _ (by norm_num)]

/-- A body rule gives the untossed fair coin its chance on Sunday. -/
def CalibratedBody (κ : Centring) (b : Bridge Coin Stage) : Prop :=
  credC forgetful forgetful.body κ b {.H} hSun = 1 / 2

theorem calibratedBody_iff (κ : Centring) {b : Bridge Coin Stage} (h1 : 0 < hW b)
    (h2 : 0 < tW b) : CalibratedBody κ b ↔ hW b = tW b := by
  rw [CalibratedBody, (credC_body_sun_wed κ b).1, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **The existential body rule, calibrated on Sunday, is `1/2` at every time**, Wednesday
included: no stream has ended. -/
theorem credC_body_exist_of_calibrated {b : Bridge Coin Stage}
    (hc : CalibratedBody .exist b) :
    credC forgetful forgetful.body .exist b {.H} hWake = 1 / 2 ∧
      credC forgetful forgetful.body .exist b {.H} hWed = 1 / 2 := by
  rw [CalibratedBody, (credC_body_sun_wed _ b).1] at hc
  rw [credC_body_exist, (credC_body_sun_wed _ b).2]
  exact ⟨hc, hc⟩

/-- **The counting body rule, calibrated on Sunday, is the thirder**: `1/3` at an awakening,
back to `1/2` on Wednesday. -/
theorem credC_body_count_of_calibrated {b : Bridge Coin Stage} (h1 : 0 < hW b) (h2 : 0 < tW b)
    (hc : CalibratedBody .count b) :
    credC forgetful forgetful.body .count b {.H} hWake = 1 / 3 ∧
      credC forgetful forgetful.body .count b {.H} hWed = 1 / 2 := by
  have e := (calibratedBody_iff _ h1 h2).1 hc
  rw [credC_body_count, (credC_body_sun_wed _ b).2, e]
  constructor <;> field_simp <;> ring

/-- **The counting rule is not a semimeasure on remembered histories**: the awakening weighs
more than the Sunday it extends. -/
theorem not_isSemimeasure_rhoC_count {b : Bridge Coin Stage} (h2 : 0 < tW b) :
    ¬ IsSemimeasure (rhoC forgetful forgetful.body .count b univ) := by
  intro h
  have h' := h.sum_append_singleton_le hSun
  have z1 : rhoC forgetful forgetful.body .count b univ (hSun ++ [.sunday]) = 0 := by
    have : ∀ c, occurrences forgetful forgetful.body c .wed [.sunday, .sunday] = 0 := by
      intro c; cases c <;> decide
    simp [rhoC, threads_body, this, Centring.weight]
  have z2 : rhoC forgetful forgetful.body .count b univ (hSun ++ [.wednesday]) = 0 := by
    have : ∀ c, occurrences forgetful forgetful.body c .wed [.sunday, .wednesday] = 0 := by
      intro c; cases c <;> decide
    simp [rhoC, threads_body, this, Centring.weight]
  have z3 : hSun ++ [Obs.wake] = hWake := rfl
  rw [Obs.sum_eq, z1, z2, z3, (rhoC_body_wake_count b).2, (rhoC_body_sun _ b).2] at h'
  linarith

/-! ### Is forgetting death? -/

/-- A rule for credences treats forgetting as death if it cannot tell forgetful Beauty from
the duplicate whose other copy is eliminated. -/
def ForgettingIsDeath
    (rule : Experiment Coin Stage Obs → Bridge Coin Stage → Finset Coin → List Obs → ℚ) : Prop :=
  ∀ b E h, rule forgetful b E h = rule dupElim b E h

/-- The memory-lineage credences of `dupElim` are those of forgetful Beauty: the two
experiments have the same stages, observations and memory lineage. -/
theorem cred_dupElim (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    cred dupElim dupElim.memory b E h = cred forgetful forgetful.memory b E h := rfl

/-- **Following memories, forgetting is death.** A definitional characterisation: Tuesday's
memory-parent is Sunday, which is the body-parent of a duplicate. Everything in "Choice M" is
therefore also a theorem about `dupElim`. -/
theorem forgettingIsDeath_memory : ForgettingIsDeath fun X => cred X X.memory :=
  fun b E h => (cred_dupElim b E h).symm

/-- In `dupElim` nobody forgets, so locating evidence on the body is no extra choice. -/
theorem credC_dupElim (κ : Centring) (b : Bridge Coin Stage) (E : Finset Coin) {h : List Obs}
    (hh : h ≠ []) : credC dupElim dupElim.body κ b E h = cred dupElim dupElim.memory b E h := by
  rw [credC, cred, show dupElim.body = dupElim.memory from rfl, rhoC_memory _ κ b E hh,
    rhoC_memory _ κ b univ hh]

/-- Following bodies, forgetting is not death, under either centring rule. The witness is on Sunday:
for every bridge with positive weight on the `(T, Mon)` thread the two experiments' Sunday
credences differ (the address bridge, for instance, gives heads `1/2` for forgetful Beauty and
`1/3` for the duplicate). On Wednesday, for one and the same bridge, they agree; see
`wednesday_body_ne_death` for the separately calibrated comparison. -/
theorem not_forgettingIsDeath_body (κ : Centring) :
    ¬ ForgettingIsDeath fun X => credC X X.body κ := by
  intro h
  have h1 : credC forgetful forgetful.body κ address {.H} hSun = 1 / 2 := by
    rw [(credC_body_sun_wed κ _).1]; norm_num [address]
  have h2 : credC dupElim dupElim.body κ address {.H} hSun = 1 / 3 := by
    rw [credC_dupElim κ _ _ (by simp), cred_dupElim, cred_sun]; norm_num [address]
  have h' := h address {.H} hSun
  beta_reduce at h'
  rw [h1, h2] at h'
  norm_num at h'

/-- **The observable difference.** Calibrate both on Sunday. On Wednesday forgetful Beauty,
following her body, is at `1/2`; the survivor of the duplication is above `1/2`. -/
theorem wednesday_body_ne_death (κ : Centring) {b b' : Bridge Coin Stage}
    (hc : CalibratedBody κ b) (hb' : b'.PosOn dupElim dupElim.memory)
    (hc' : cred dupElim dupElim.memory b' {.H} hSun = 1 / 2) :
    credC forgetful forgetful.body κ b {.H} hWed = 1 / 2 ∧
      1 / 2 < credC dupElim dupElim.body κ b' {.H} hWed := by
  constructor
  · rw [(credC_body_sun_wed κ b).2, ← (credC_body_sun_wed κ b).1]; exact hc
  · rw [credC_dupElim κ _ _ (by simp), cred_dupElim]
    exact half_lt_cred_wed_of_calibrated hb' hc'

/-! ### The forward slot bridge -/

/-- **The forward slot bridge** on the memory lineage: follow Sunday's Beauty to the Monday
slot or to the Tuesday slot; on heads the Tuesday slot is empty and that stream ends after
Sunday. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | .H, .wed => 1
    | .T, .mon => 1
    | .T, .wed => 1
    | _, _ => 0⟩

/-- **The forward slot bridge**: `1/2` on Sunday, `1/3` at an awakening, `1/2` on Wednesday.
A Sunday-calibrated stream theory that is a thirder; it is not sure to wake. -/
theorem credAll_forwardAddress :
    credAll forgetful forgetful.memory forwardAddress {.H} hSun = 1 / 2 ∧
      credAll forgetful forgetful.memory forwardAddress {.H} hWake = 1 / 3 ∧
      credAll forgetful forgetful.memory forwardAddress {.H} hWed = 1 / 2 := by
  have a1 : rhoAll forgetful forgetful.memory forwardAddress {.H} hSun = 1 := by decide +kernel
  have a2 : rhoAll forgetful forgetful.memory forwardAddress univ hSun = 2 := by decide +kernel
  have b1 : rhoAll forgetful forgetful.memory forwardAddress {.H} hWake = 1 / 2 := by
    decide +kernel
  have b2 : rhoAll forgetful forgetful.memory forwardAddress univ hWake = 3 / 2 := by
    decide +kernel
  have c1 : rhoAll forgetful forgetful.memory forwardAddress {.H} hWed = 1 / 2 := by
    decide +kernel
  have c2 : rhoAll forgetful forgetful.memory forwardAddress univ hWed = 1 := by decide +kernel
  simp only [credAll, a1, a2, b1, b2, c1, c2]
  norm_num

/-- The address bridge (weight one on each body) is calibrated on Sunday under either body
rule. -/
theorem address_calibratedBody (κ : Centring) : CalibratedBody κ address := by
  rw [CalibratedBody, (credC_body_sun_wed κ _).1]; norm_num [address]

/-- The hypotheses of `wednesday_body_ne_death` are met: the address bridge on the body, the
census bridge on the duplicate. -/
example (κ : Centring) :
    credC forgetful forgetful.body κ address {.H} hWed = 1 / 2 ∧
      1 / 2 < credC dupElim dupElim.body κ (census forgetful forgetful.memory) {.H} hWed :=
  wednesday_body_ne_death κ (address_calibratedBody κ) census_memory_calibrated.1
    census_memory_calibrated.2.1

/-- The thirder, concretely: the address bridge on the body with the counting rule. -/
example :
    credC forgetful forgetful.body .count address {.H} hWake = 1 / 3 ∧
      credC forgetful forgetful.body .count address {.H} hWed = 1 / 2 :=
  credC_body_count_of_calibrated (by norm_num [address]) (by norm_num [address])
    (address_calibratedBody _)

end SOA.Problems.Forgetful
