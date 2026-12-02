import SOA.Problems.Basic
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Sleeping Beauty with duplication, with a Sunday (Armstrong, SOA post §2.2)

One Beauty exists on Sunday. A fair coin is tossed. On heads she wakes on Monday in room `A`;
on tails she is duplicated and the copies wake in rooms `A` and `B`. On Tuesday each copy is told
her room.

In a one-shot model with only Monday observers and no Sunday stage, nothing ties what a bridge
says before the fork to what it says after. Here the experiment is a `Problems.Experiment`:
the stage `sun` is the parent of both `mon` stages, in body and in memory, so the two tails
streams `[sunday, wake, room A]` and `[sunday, wake, room B]` share the prefix that Sunday's
Beauty has already lived. A bridge is three weights: `hA b`, `tA b`, `tB b`.

## Scope: bridges that are sure to wake

`cred` reads a bridge on the threads only, so the results stated with `cred` are about bridges
that follow Sunday's Beauty and are **sure to wake** (`Bridge.LeafOnly`). The bridge that
follows her to a slot and halts if the slot is empty is `forwardAddress`; it is read with
`credAll`.

## Main results

* `cred_sun`, `cred_tue_A`: for a sure-to-wake bridge, `P(H | Sunday) = hA / (hA + tA + tB)` and
  `P(H | told A) = hA / (hA + tA)`.
* `credAll_mon_eq_credAll_sun`: **for a sure-to-wake bridge Monday's credence is Sunday's**
  (`cred_mon_eq_cred_sun` is the same fact about `cred`). This is the hypothesis doing the
  work, not a constraint on stream theories.
* `calibrated_iff`, `cred_mon_of_calibrated`: a sure-to-wake bridge gives the untossed fair coin
  `1/2` on Sunday iff `hA = tA + tB`, and then it is a halfer on Monday. With `Indifferent`:
  `cell_of_calibrated` gives Armstrong's `1/2, 1/4, 1/4`, and `cred_tue_A_of_calibrated` gives
  `2/3` after being told `A`.
* `calibrated_mix_iff`: among the sure-to-wake mixtures `x • address + y • census` only the pure
  census is calibrated on Sunday; `cred_sun_address`: the backward slot (sure to wake, weight one
  per copy) gives `1/3` on Sunday.
* `credAll_forwardAddress`: **the forward slot bridge gives `1/2` on Sunday, `1/3` on Monday and
  `1/2` after being told `A`**: SIA's numbers, consistently, from weights on streams. Its Sunday
  probability of waking is `3/4` (`wakingProb_forwardAddress`).
* `sia_sun`, `sia_mon`, `exists_bridge_eq_sia`, `not_exists_leafOnly_bridge_eq_sia`: SIA over
  stages is `1/2` then `1/3`; the forward slot bridge reproduces it, and no sure-to-wake bridge
  does.
* `isSemimeasure_rho_census`: the census bridge's stream weight is a semimeasure.

## Comparison with one-shot models

With Sunday in the model, "Sunday-calibrated implies halfer" holds for bridges that are sure to
wake, i.e. that give waking the same probability in both worlds. It does not rule out the slot
bridge: read forwards (halt at the empty slot) it is calibrated and a thirder. What no weights
on streams can do is have SIA's credences *and* be certain on Sunday of waking
(`credAll_mon_eq_credAll_sun` needs only `CertainFor`; see
`credAll_append_singleton_of_certainFor`).

Reference: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`), §2.2, and
*Simplifying the anthropic impossibility result* (`source/armstrong/mi5YYtsdbioHEYxiY.md`).
-/

open Finset

namespace SOA.Problems.Duplication

/-- The stages of Sleeping Beauty with duplication. -/
inductive Stage
  /-- Beauty on Sunday, before the coin and the fork. -/
  | sun
  /-- The copy who wakes on Monday in room `r`, not yet told the room. -/
  | mon (r : Side)
  /-- The same copy on Tuesday, told her room. -/
  | tue (r : Side)
  deriving DecidableEq

instance : Fintype Stage :=
  ⟨{.sun, .mon .A, .mon .B, .tue .A, .tue .B},
    by rintro (_ | r | r) <;> (try cases r) <;> simp⟩

/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- Waking on Monday in an unlabelled room. -/
  | wake
  /-- Being told the room. -/
  | room (r : Side)
  deriving DecidableEq

instance : Fintype Obs :=
  ⟨{.sunday, .wake, .room .A, .room .B}, by rintro (_ | _ | r) <;> (try cases r) <;> simp⟩

/-- Both copies continue Sunday's Beauty, in body and in memory: a fork. -/
def lineage : Lineage Stage where
  parent
    | .sun => none
    | .mon _ => some .sun
    | .tue r => some (.mon r)
  rank
    | .sun => 0
    | .mon _ => 1
    | .tue _ => 2
  rank_lt := by
    rintro (_ | r | r) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp

/-- Heads: only the room-`A` copy. Tails: both. Sunday's Beauty exists either way. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .mon .A, .tue .A}
  | .T => univ

/-- Sleeping Beauty with duplication (Armstrong §2.2). -/
def dup : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body _ := lineage
  memory _ := lineage
  obs _
    | .sun => .sunday
    | .mon _ => .wake
    | .tue r => .room r

/-- Sunday's history. -/
abbrev hSun : List Obs := [.sunday]
/-- Monday's history: awake, room not yet known. -/
abbrev hMon : List Obs := [.sunday, .wake]
/-- Tuesday's history in room `r`. -/
abbrev hTue (r : Side) : List Obs := [.sunday, .wake, .room r]

/-- The weight of the heads stream. -/
abbrev hA (b : Bridge Coin Stage) : ℚ := b.sel .H (.tue .A)
/-- The weight of the tails stream of the room-`A` copy. -/
abbrev tA (b : Bridge Coin Stage) : ℚ := b.sel .T (.tue .A)
/-- The weight of the tails stream of the room-`B` copy. -/
abbrev tB (b : Bridge Coin Stage) : ℚ := b.sel .T (.tue .B)

/-! ### The streams -/

theorem threads_heads : threads dup dup.memory .H = {.tue .A} := by decide
theorem threads_tails : threads dup dup.memory .T = {.tue .A, .tue .B} := by decide

theorem stream_tue (c : Coin) (r : Side) : stream dup dup.memory c (.tue r) = hTue r := rfl

/-- The fork: the Sunday stage is on both tails chains, so the two streams share its history. -/
theorem sun_mem_chain (r : Side) : Stage.sun ∈ (dup.memory .T).chain (.tue r) := by
  cases r <;> decide

@[simp] theorem prior_eq (c : Coin) : dup.prior c = 1 / 2 := rfl

theorem posOn_iff (b : Bridge Coin Stage) :
    b.PosOn dup dup.memory ↔ 0 < hA b ∧ 0 < tA b ∧ 0 < tB b := by
  constructor
  · intro h
    exact ⟨h .H _ (by simp [threads_heads]), h .T _ (by simp [threads_tails]),
      h .T _ (by simp [threads_tails])⟩
  · rintro ⟨h1, h2, h3⟩ c t ht
    cases c
    · rw [threads_heads, mem_singleton] at ht; subst ht; exact h1
    · rw [threads_tails, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [h2, h3]

/-! ### Credences of an arbitrary bridge -/

theorem rho_sun (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} hSun = 1 / 2 * hA b ∧
      rho dup dup.memory b univ hSun = 1 / 2 * (hA b + tA b + tB b) := by
  constructor
  · simp [rho, threads_heads, stream_tue]
  · simp [rho, Coin.sum_eq, threads_heads, threads_tails, stream_tue]
    ring

theorem rho_tue_A (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} (hTue .A) = 1 / 2 * hA b ∧
      rho dup dup.memory b {.T} (hTue .A) = 1 / 2 * tA b ∧
      rho dup dup.memory b univ (hTue .A) = 1 / 2 * (hA b + tA b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rho, threads_heads, stream_tue]
  · simp [rho, threads_tails, stream_tue]
  · simp [rho, Coin.sum_eq, threads_heads, threads_tails, stream_tue]
    ring

theorem rho_tue_B (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} (hTue .B) = 0 ∧
      rho dup dup.memory b {.T} (hTue .B) = 1 / 2 * tB b := by
  constructor
  · simp [rho, threads_heads, stream_tue]
  · simp [rho, threads_tails, stream_tue]

/-- Sunday's credence in heads, for every bridge on threads (leaf weights). -/
theorem cred_sun (b : Bridge Coin Stage) :
    cred dup dup.memory b {.H} hSun = hA b / (hA b + tA b + tB b) := by
  rw [cred, (rho_sun b).1, (rho_sun b).2, mul_div_mul_left _ _ (by norm_num)]

/-- Monday's credence is Sunday's for the thread weights of a bridge (a bridge that is sure to
wake); see `credAll_mon_eq_credAll_sun`. -/
theorem cred_mon_eq_cred_sun (b : Bridge Coin Stage) (E : Finset Coin) :
    cred dup dup.memory b E hMon = cred dup dup.memory b E hSun := by
  refine cred_append_singleton_of_certain dup dup.memory b E (h := hSun) (a := .wake) ?_
  intro c t ht _
  cases c
  · rw [threads_heads, mem_singleton] at ht; subst ht; decide
  · rw [threads_tails, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide

/-- Tuesday's credence in heads after being told room `A`, for every bridge on threads (leaf
weights). -/
theorem cred_tue_A (b : Bridge Coin Stage) :
    cred dup dup.memory b {.H} (hTue .A) = hA b / (hA b + tA b) := by
  rw [cred, (rho_tue_A b).1, (rho_tue_A b).2.2, mul_div_mul_left _ _ (by norm_num)]

/-- Being told room `B` refutes heads. -/
theorem cred_tue_B (b : Bridge Coin Stage) : cred dup dup.memory b {.H} (hTue .B) = 0 := by
  rw [cred, (rho_tue_B b).1, zero_div]

/-! ### Sunday calibration forces the halfer -/

/-- The bridge gives the untossed fair coin its chance on Sunday (the world model, coin
included, was validated on or before Sunday). -/
def Calibrated (b : Bridge Coin Stage) : Prop := cred dup dup.memory b {.H} hSun = 1 / 2

/-- The bridge weighs the two copies equally. -/
def Indifferent (b : Bridge Coin Stage) : Prop := tA b = tB b

theorem calibrated_iff {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory) :
    Calibrated b ↔ hA b = tA b + tB b := by
  obtain ⟨h1, h2, h3⟩ := (posOn_iff b).1 hb
  rw [Calibrated, cred_sun, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **§2.2: a sure-to-wake bridge calibrated on Sunday is a halfer on waking.** -/
theorem cred_mon_of_calibrated {b : Bridge Coin Stage} (hc : Calibrated b) :
    cred dup dup.memory b {.H} hMon = 1 / 2 := by
  rw [cred_mon_eq_cred_sun]; exact hc

/-- Monday's joint credence that the coin is `c` and that she will be told room `r`. -/
def cell (b : Bridge Coin Stage) (c : Coin) (r : Side) : ℚ :=
  rho dup dup.memory b {c} (hTue r) / rho dup dup.memory b univ hMon

theorem rho_mon (b : Bridge Coin Stage) :
    rho dup dup.memory b univ hMon = 1 / 2 * (hA b + tA b + tB b) := by
  simp [rho, Coin.sum_eq, threads_heads, threads_tails, stream_tue]
  ring

/-- **Armstrong's numbers**: `1/2` on `(H, A)`, `1/4` on `(T, A)` and on `(T, B)`. -/
theorem cell_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) (hi : Indifferent b) :
    cell b .H .A = 1 / 2 ∧ cell b .T .A = 1 / 4 ∧ cell b .T .B = 1 / 4 ∧ cell b .H .B = 0 := by
  obtain ⟨h1, h2, h3⟩ := (posOn_iff b).1 hb
  have e := (calibrated_iff hb).1 hc
  rw [Indifferent] at hi
  simp only [cell, (rho_tue_A b).1, (rho_tue_A b).2.1, (rho_tue_B b).1, (rho_tue_B b).2, rho_mon]
  rw [e, ← hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A calibrated bridge is more than `1/2` sure of heads once told `A`: Simple Bayes, which
keeps `1/2`, fails after the fork. -/
theorem half_lt_cred_tue_A_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) : 1 / 2 < cred dup dup.memory b {.H} (hTue .A) := by
  obtain ⟨h1, h2, h3⟩ := (posOn_iff b).1 hb
  rw [cred_tue_A, (calibrated_iff hb).1 hc, lt_div_iff₀ (by positivity)]
  linarith

/-- With equal weight on the copies, the value after being told `A` is `2/3`. -/
theorem cred_tue_A_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) (hi : Indifferent b) : cred dup dup.memory b {.H} (hTue .A) = 2 / 3 := by
  obtain ⟨h1, h2, h3⟩ := (posOn_iff b).1 hb
  rw [Indifferent] at hi
  rw [cred_tue_A, (calibrated_iff hb).1 hc, ← hi, div_eq_iff (by positivity)]
  ring

/-- **For a sure-to-wake bridge Monday's credence is Sunday's.** -/
theorem credAll_mon_eq_credAll_sun {b : Bridge Coin Stage} (hb : b.LeafOnly dup dup.memory)
    (E : Finset Coin) : credAll dup dup.memory b E hMon = credAll dup dup.memory b E hSun := by
  rw [credAll_eq_cred _ _ hb, credAll_eq_cred _ _ hb, cred_mon_eq_cred_sun]

/-! ### Census, address, and their mixtures -/

theorem census_sel (t : Stage) :
    (census dup dup.memory).sel .H t = 1 ∧ (census dup dup.memory).sel .T t = 1 / 2 := by
  simp [census, threads_heads, threads_tails]

theorem posOn_mix {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    (Bridge.mix x y address (census dup dup.memory)).PosOn dup dup.memory := by
  rw [posOn_iff]
  simp only [hA, tA, tB, Bridge.mix, address, (census_sel _).1, (census_sel _).2]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Among the sure-to-wake mixtures only the pure census is calibrated on Sunday.** The
forward slot bridge is calibrated too (`credAll_forwardAddress`). -/
theorem calibrated_mix_iff {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    Calibrated (Bridge.mix x y address (census dup dup.memory)) ↔ x = 0 := by
  rw [calibrated_iff (posOn_mix hx hxy)]
  simp only [hA, tA, tB, Bridge.mix, address, (census_sel _).1, (census_sel _).2]
  constructor <;> intro h <;> linarith

/-- The census bridge meets every hypothesis used above. -/
theorem census_calibrated :
    (census dup dup.memory).PosOn dup dup.memory ∧ Calibrated (census dup dup.memory) ∧
      Indifferent (census dup dup.memory) := by
  have hp : (census dup dup.memory).PosOn dup dup.memory := by
    rw [posOn_iff]; simp only [hA, tA, tB, (census_sel _).1, (census_sel _).2]; norm_num
  refine ⟨hp, (calibrated_iff hp).2 ?_, ?_⟩
  · simp only [hA, tA, tB, (census_sel _).1, (census_sel _).2]; norm_num
  · simp only [Indifferent, tA, tB, (census_sel _).2]

/-- The problem yields a semimeasure on finite streams: the census bridge's stream weight. -/
theorem isSemimeasure_rho_census :
    IsSemimeasure (rho dup dup.memory (census dup dup.memory) univ) := by
  refine isSemimeasure_rho dup dup.memory (fun _ => by norm_num) (census_nonneg dup dup.memory)
    univ (le_of_eq ?_)
  simp only [rho, Coin.sum_eq, threads_heads, threads_tails, List.nil_prefix, ite_true,
    sum_singleton, sum_pair (show Stage.tue .A ≠ .tue .B by decide), (census_sel _).1,
    (census_sel _).2, prior_eq]
  norm_num

/-- The backward slot bridge (sure to wake, weight one per copy) gives the untossed fair coin
`1/3` on Sunday. -/
theorem cred_sun_address : cred dup dup.memory address {.H} hSun = 1 / 3 := by
  rw [cred_sun]; norm_num [address]

/-- The address bridge after being told `A`: `1/2`. -/
theorem cred_tue_A_address : cred dup dup.memory address {.H} (hTue .A) = 1 / 2 := by
  rw [cred_tue_A]; norm_num [address]

/-! ### SIA over stages is not a bridge -/

theorem sia_sun : sia dup {.H} hSun = 1 / 2 := by
  have h1 : stageCount dup .H hSun = 1 := by decide
  have h2 : stageCount dup .T hSun = 1 := by decide
  simp [sia, Coin.sum_eq, h1, h2]
  norm_num

theorem sia_mon : sia dup {.H} hMon = 1 / 3 := by
  have h1 : stageCount dup .H hMon = 1 := by decide
  have h2 : stageCount dup .T hMon = 2 := by decide
  simp [sia, Coin.sum_eq, h1, h2]
  norm_num

/-! ### The forward slot bridge -/

/-- **The forward slot bridge**: follow Sunday's Beauty to room `A` or to room `B`; if the room
is empty the stream ends after Sunday. Weight one on each slot: on heads the slot-`B` program
stops at `sun`. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | _, .tue _ => 1
    | _, _ => 0⟩

theorem rhoAll_forwardAddress :
    (rhoAll dup dup.memory forwardAddress {.H} hSun = 1 ∧
      rhoAll dup dup.memory forwardAddress univ hSun = 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hMon = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress univ hMon = 3 / 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress univ (hTue .A) = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **The forward slot bridge is calibrated on Sunday, a thirder on Monday, and at `1/2` after
being told `A`.** -/
theorem credAll_forwardAddress :
    credAll dup dup.memory forwardAddress {.H} hSun = 1 / 2 ∧
      credAll dup dup.memory forwardAddress {.H} hMon = 1 / 3 ∧
      credAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := rhoAll_forwardAddress
  simp only [credAll, a1, a2, b1, b2, c1, c2]
  norm_num

/-- On Sunday the forward slot bridge gives waking probability `3/4`: it is not certain of
waking, which is how it escapes `credAll_mon_eq_credAll_sun`. -/
theorem wakingProb_forwardAddress :
    rhoAll dup dup.memory forwardAddress univ hMon /
      rhoAll dup dup.memory forwardAddress univ hSun = 3 / 4 := by
  rw [rhoAll_forwardAddress.1.2, rhoAll_forwardAddress.2.1.2]; norm_num

/-- **A bridge that may halt is SIA on both Sunday and Monday.** -/
theorem exists_bridge_eq_sia :
    ∃ b : Bridge Coin Stage, credAll dup dup.memory b {.H} hSun = sia dup {.H} hSun ∧
      credAll dup dup.memory b {.H} hMon = sia dup {.H} hMon :=
  ⟨forwardAddress, by rw [sia_sun, credAll_forwardAddress.1],
    by rw [sia_mon, credAll_forwardAddress.2.1]⟩

/-- **No sure-to-wake bridge is SIA on both Sunday and Monday.** -/
theorem not_exists_leafOnly_bridge_eq_sia :
    ¬ ∃ b : Bridge Coin Stage, b.LeafOnly dup dup.memory ∧
      credAll dup dup.memory b {.H} hSun = sia dup {.H} hSun ∧
      credAll dup dup.memory b {.H} hMon = sia dup {.H} hMon := by
  rintro ⟨b, hb, h1, h2⟩
  rw [credAll_mon_eq_credAll_sun hb, h1, sia_sun, sia_mon] at h2
  norm_num at h2

end SOA.Problems.Duplication
