import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import SOA.Problems.Basic
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Elga (2000) versus Lewis (2001), with the transition from `P₋` to `P`

A. Elga, *Self-locating belief and the Sleeping Beauty problem*, Analysis 60 (2000) 143–147;
D. Lewis, *Sleeping Beauty: reply to Elga*, Analysis 61 (2001) 171–176
(`source/canon/elga2000.txt`, `source/canon/lewis2001.txt`).

Rather than treating Sunday separately and taking Lewis's conclusion `P(HEADS) = 1/2` as a
premise, this file models the three credence functions of Lewis §1 as values of a single rule
at three histories of one experiment:

* `lewisExp θ`: a coin of chance `θ` for heads; stages `sun`, `monWake`, `monTold`, `tueWake`
  (tails only). Monday's memories are erased, so `tueWake` starts from Sunday's memories while
  her body continues `monTold`.
* A **rule** `R : Finset Coin → List Obs → ℚ` gives the credence in a world event at a
  remembered history. `P₋ = R · hSun`, `P = R · hWake`, `P₊ = R · hTold`.

## The principles

* `SundayPP θ R`: (5), `P₋(HEADS) = θ`.
* `CommonGround R P`: (1)–(4). There is a regular credence `P` over the centred possibilities
  `H1, T1, T2` with `P(T1) = P(T2)`, `R` on waking is `P(H1)`, and `R` after "it is Monday" is
  `P` conditioned on `H1 ∨ T1`.
* `L1 θ R`: **Lewis's premise as a principle about updating**: evidence, centred or not, that
  was certain to arrive (`Certain`) changes no credence about the world. Waking is such
  evidence (`certain_wake`, this is (6)); "it is Monday" is not (`not_certain_monday`). Lewis
  asserts irrelevance for the evidence `H1 ∨ T1 ∨ T2` only; the criterion "certain in advance"
  is our reading of why, and it is the one under which his (2), conditioning on "Monday",
  remains consistent with (L1).
* `E1 θ R`: **Elga's premise**, the Principal Principle for the still-future toss with no
  proviso: `P₊(HEADS) = θ`.
* `E1Proviso θ R`: Lewis's version: `P₊(HEADS) = θ` *provided* "it is Monday" is not itself
  relevant to HEADS (`MondayRelevant`).
* `E7 R`: Elga's (E7): the credence in HEADS changed between `P₋` and `P`, although the only
  evidence gained was certain.

## Main results

* `elga_argument`: common ground and (E1) give `P(HEADS) = θ / (2 - θ)` (`1/3` for a fair coin);
  `e7_of_e1`: with (5) that is (E7).
* `lewis_argument`: common ground, (5) and (L1) give `P(HEADS) = θ` and
  `P₊(HEADS) = 2θ / (1 + θ)` (`2/3` for a fair coin).
* `not_l1_of_e7`, `not_e1_of_l1`, `clash`: **(E7) contradicts (L1), and (L1) contradicts (E1)**:
  no rule satisfies common ground, (5), (L1) and (E1), for any `0 < θ < 1`.
* `mondayRelevant`: under common ground alone "it is Monday" is relevant to HEADS, for Elga
  and Lewis alike (their (E6), (L7)). `e1Proviso` is therefore vacuously true on the common
  ground; it records Lewis's reply and carries no further content.
* `elga_jump`, `lewis_jump`, `jump_eq_iff`: the two jumps `P₊ - P` are `θ(1-θ)/(2-θ)` and
  `θ(1-θ)/(1+θ)`. They agree iff `θ = 1/2`.
* **Sure-to-wake bridges** (weights on threads, read by `cred`). `l1_cred`: they satisfy
  (L1); this is `cred_append_singleton_of_certain` again, true because such a bridge is certain
  of waking, and is not a theorem about stream theories in general. `lewis_census`: the census
  bridge satisfies common ground, (5) and (L1) and violates (E1): Lewis's position.
  `not_e7_of_certainFor`: no bridge that is certain on Sunday of waking satisfies (E7).
* **Elga's position is a stream theory**: `elga_forward`. The forward slot bridge
  (`forwardAddress`: follow Sunday's Beauty to the Monday slot or the Tuesday slot, halt if it
  is empty) has `P₋ = θ`, `P = θ / (2 - θ)`, `P₊ = θ` (`forwardRule_values`) and satisfies
  common ground, (5), (E1) and (E7). What it gives up is Elga's own remark that Beauty is
  certain on Sunday that she will be awakened: its Sunday probability of waking is `1 - θ/2`
  (`wakingProb_forward`).
* `elga_count`: SIA over stages (`countRule`; it agrees with `Temporal.sia` at the three
  histories) has the same three values.
* `address_values`: the backward slot bridge (sure to wake, weight one per stream) has Elga's
  `P` and `P₊` and `θ / (2 - θ)` on Sunday.

## Comparison with one-shot models

* In the temporal model, the forward slot bridge satisfies Elga's premises (`elga_forward`),
  while for sure-to-wake mixtures of address and census bridges the violated premise is
  Sunday's Principal Principle (5) rather than (L1) (`sundayPP_mix_iff`).
* For a fair coin both Elga's Monday-to-told jump and Lewis's Sunday-to-told jump equal `1/6`,
  whereas for a general coin bias `θ` the two jumps coincide only at `θ = 1/2` (`jump_eq_iff`).
-/

open Finset

namespace SOA.Problems.ElgaLewis

/-- The stages of Lewis's experiment. -/
inductive Stage
  /-- Sunday, briefed. -/
  | sun
  /-- Monday, just awakened. -/
  | monWake
  /-- Monday, told that it is Monday. -/
  | monTold
  /-- Tuesday, awakened (tails only). -/
  | tueWake
  deriving DecidableEq

instance : Fintype Stage :=
  ⟨{.sun, .monWake, .monTold, .tueWake}, by rintro (_ | _ | _ | _) <;> simp⟩

/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening during the experiment. -/
  | wake
  /-- Being told that it is Monday. -/
  | monday
  deriving DecidableEq

instance : Fintype Obs := ⟨{.sunday, .wake, .monday}, by rintro (_ | _ | _) <;> simp⟩

/-- Physical continuity: `sun → monWake → monTold → tueWake`. -/
def bodyLineage : Lineage Stage where
  parent
    | .sun => none
    | .monWake => some .sun
    | .monTold => some .monWake
    | .tueWake => some .monTold
  rank
    | .sun => 0
    | .monWake => 1
    | .monTold => 2
    | .tueWake => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- Psychological continuity: Tuesday's Beauty starts from Sunday's memories. -/
def memLineage : Lineage Stage where
  parent
    | .sun => none
    | .monWake => some .sun
    | .monTold => some .monWake
    | .tueWake => some .sun
  rank
    | .sun => 0
    | .monWake => 1
    | .monTold => 2
    | .tueWake => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- The stages of each world. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .monWake, .monTold}
  | .T => univ

/-- What each stage observes. -/
def obs : Stage → Obs
  | .sun => .sunday
  | .monWake => .wake
  | .monTold => .monday
  | .tueWake => .wake

/-- Lewis's experiment with a coin of chance `θ` for heads. -/
def lewisExp (θ : ℚ) : Experiment Coin Stage Obs where
  prior
    | .H => θ
    | .T => 1 - θ
  stages := stages
  body _ := bodyLineage
  memory _ := memLineage
  obs _ := obs

/-- Sunday's history: the time of `P₋`. -/
abbrev hSun : List Obs := [.sunday]
/-- Just awakened: the time of `P`. -/
abbrev hWake : List Obs := [.sunday, .wake]
/-- Told that it is Monday: the time of `P₊`. -/
abbrev hTold : List Obs := [.sunday, .wake, .monday]

/-- A rule: the credence in a world event at a remembered history. -/
abbrev Rule := Finset Coin → List Obs → ℚ

/-- The centred possibilities compatible with an awakening. -/
inductive Centre
  /-- Heads and it is Monday. -/
  | H1
  /-- Tails and it is Monday. -/
  | T1
  /-- Tails and it is Tuesday. -/
  | T2
  deriving DecidableEq

variable (θ : ℚ)

@[simp] theorem prior_heads : (lewisExp θ).prior .H = θ := rfl
@[simp] theorem prior_tails : (lewisExp θ).prior .T = 1 - θ := rfl

/-! ### The principles -/

/-- (5): on Sunday the credence in heads is the chance. -/
def SundayPP (R : Rule) : Prop := R {.H} hSun = θ

/-- (1)–(4): on waking the rule is a regular centred credence `P` with `P(T1) = P(T2)`, and
being told "Monday" conditions it on `H1 ∨ T1`. -/
structure CommonGround (R : Rule) (P : Centre → ℚ) : Prop where
  /-- `P` is regular. -/
  pos : ∀ c, 0 < P c
  /-- `P` is a probability. -/
  sum_eq_one : P .H1 + P .T1 + P .T2 = 1
  /-- (1): Elga's restricted indifference. -/
  indifference : P .T1 = P .T2
  /-- (4): `P(HEADS) = P(H1)`. -/
  waking : R {.H} hWake = P .H1
  /-- (2), (3): `P₊(HEADS) = P(H1) / (P(H1) + P(T1))`. -/
  told : R {.H} hTold = P .H1 / (P .H1 + P .T1)

/-- **Lewis's (L1) as a principle**: evidence that was certain to arrive, centred or not,
changes no credence about the world. -/
def L1 (R : Rule) : Prop :=
  ∀ E h a, Certain (lewisExp θ) (lewisExp θ).memory h a → R E (h ++ [a]) = R E h

/-- **Elga's (E1)**: told that it is Monday, with the toss still to come, the credence in
heads is its chance. -/
def E1 (R : Rule) : Prop := R {.H} hTold = θ

/-- "It is Monday" is relevant to HEADS: learning it changes the credence. -/
def MondayRelevant (R : Rule) : Prop := R {.H} hTold ≠ R {.H} hWake

/-- Lewis's Principal Principle with its proviso: (E1) holds unless the evidence that it is
Monday is itself relevant to the outcome. -/
def E1Proviso (R : Rule) : Prop := ¬ MondayRelevant R → E1 θ R

/-- **Elga's (E7)**: the credence in heads changed between Sunday and waking. -/
def E7 (R : Rule) : Prop := R {.H} hWake ≠ R {.H} hSun

/-! ### What is certain -/

theorem threads_memory (c : Coin) :
    threads (lewisExp θ) (lewisExp θ).memory c =
      match c with
      | .H => {.monTold}
      | .T => {.monTold, .tueWake} := by
  change memLineage.leaves (stages c) = _
  cases c <;> decide

theorem stream_memory (c : Coin) :
    stream (lewisExp θ) (lewisExp θ).memory c .monTold = hTold ∧
      stream (lewisExp θ) (lewisExp θ).memory c .tueWake = hWake := ⟨rfl, rfl⟩

/-- (6): waking is certain. Between `P₋` and `P` Beauty gains only evidence she was sure to
gain. -/
theorem certain_wake : Certain (lewisExp θ) (lewisExp θ).memory hSun .wake := by
  intro c t ht _
  cases c
  · rw [threads_memory, mem_singleton] at ht; subst ht
    rw [(stream_memory θ _).1]; decide
  · rw [threads_memory, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [(stream_memory θ _).1]; decide
    · rw [(stream_memory θ _).2]; decide

/-- Being told "Monday" is not certain: Tuesday's stream never gets it. -/
theorem not_certain_monday : ¬ Certain (lewisExp θ) (lewisExp θ).memory hWake .monday := by
  intro h
  have := h .T .tueWake (by rw [threads_memory]; simp)
    (by rw [(stream_memory θ _).2])
  rw [(stream_memory θ _).2] at this
  revert this; decide

/-- (L1) says in particular that waking does not change the credence in heads. -/
theorem L1.waking {R : Rule} (h : L1 θ R) (E : Finset Coin) : R E hWake = R E hSun :=
  h E hSun .wake (certain_wake θ)

/-! ### The two arguments -/

variable {θ} {R : Rule} {P : Centre → ℚ}

/-- **Elga's argument**: (E1) and the common ground give `P(HEADS) = θ / (2 - θ)`. -/
theorem elga_argument (h1 : θ < 1) (cg : CommonGround R P) (e1 : E1 θ R) :
    R {.H} hWake = θ / (2 - θ) := by
  have hx := cg.pos .H1
  have hy := cg.pos .T1
  have e := e1
  rw [E1, cg.told, div_eq_iff (by positivity)] at e
  have s := cg.sum_eq_one
  rw [← cg.indifference] at s
  rw [cg.waking, eq_div_iff (by linarith)]
  linear_combination 2 * e + θ * s

/-- **Lewis's argument**: (L1), (5) and the common ground give `P(HEADS) = θ` and
`P₊(HEADS) = 2θ / (1 + θ)`. -/
theorem lewis_argument (h0 : 0 < θ) (cg : CommonGround R P) (pp : SundayPP θ R) (l1 : L1 θ R) :
    R {.H} hWake = θ ∧ R {.H} hTold = 2 * θ / (1 + θ) := by
  have hw : R {.H} hWake = θ := (l1.waking θ _).trans pp
  refine ⟨hw, ?_⟩
  have hx : P .H1 = θ := cg.waking ▸ hw
  have hy := cg.pos .T1
  have s := cg.sum_eq_one
  rw [← cg.indifference] at s
  rw [cg.told, div_eq_div_iff (by rw [hx]; positivity) (by positivity), hx]
  have hy' : P .T1 = (1 - θ) / 2 := by linarith
  rw [hy']
  ring

/-- With (5), Elga's argument yields (E7): the credence moved without any uncertain
evidence. -/
theorem e7_of_e1 (h0 : 0 < θ) (h1 : θ < 1) (cg : CommonGround R P) (pp : SundayPP θ R)
    (e1 : E1 θ R) : E7 R := by
  rw [E7, elga_argument h1 cg e1, pp]
  intro h
  rw [div_eq_iff (by linarith)] at h
  nlinarith

/-- **"His (E7) contradicts my (L1)."** -/
theorem not_l1_of_e7 (e7 : E7 R) : ¬ L1 θ R := fun l1 => e7 (l1.waking θ _)

/-- **"My (L6) contradicts his (E1)."** -/
theorem not_e1_of_l1 (h0 : 0 < θ) (h1 : θ < 1) (cg : CommonGround R P) (pp : SundayPP θ R)
    (l1 : L1 θ R) : ¬ E1 θ R := by
  intro e1
  rw [E1, (lewis_argument h0 cg pp l1).2, div_eq_iff (by linarith)] at e1
  nlinarith

/-- **The antinomy.** Common ground, (5), (L1) and (E1) have no model, for any coin that is not
a certainty. -/
theorem clash (h0 : 0 < θ) (h1 : θ < 1) :
    ¬ ∃ (R : Rule) (P : Centre → ℚ), CommonGround R P ∧ SundayPP θ R ∧ L1 θ R ∧ E1 θ R :=
  fun ⟨_, _, cg, pp, l1, e1⟩ => not_e1_of_l1 h0 h1 cg pp l1 e1

/-- **Both sides agree that "it is Monday" is relevant to HEADS** ((E6), (L7)): this needs only
the common ground. -/
theorem mondayRelevant (cg : CommonGround R P) : MondayRelevant R := by
  have hx := cg.pos .H1
  have hy := cg.pos .T1
  have hz := cg.pos .T2
  have s := cg.sum_eq_one
  rw [MondayRelevant, cg.told, cg.waking]
  intro h
  rw [div_eq_iff (by positivity)] at h
  nlinarith

/-- The Principal Principle with Lewis's proviso holds vacuously on the common ground. -/
theorem e1Proviso (cg : CommonGround R P) : E1Proviso θ R := fun h => absurd (mondayRelevant cg) h

/-- Elga's jump on being told "Monday". -/
theorem elga_jump (h1 : θ < 1) (cg : CommonGround R P) (e1 : E1 θ R) :
    R {.H} hTold - R {.H} hWake = θ * (1 - θ) / (2 - θ) := by
  rw [elga_argument h1 cg e1, e1]
  have : (2 : ℚ) - θ ≠ 0 := by linarith
  field_simp
  ring

/-- Lewis's jump on being told "Monday". -/
theorem lewis_jump (h0 : 0 < θ) (cg : CommonGround R P) (pp : SundayPP θ R) (l1 : L1 θ R) :
    R {.H} hTold - R {.H} hWake = θ * (1 - θ) / (1 + θ) := by
  rw [(lewis_argument h0 cg pp l1).1, (lewis_argument h0 cg pp l1).2]
  have : (1 : ℚ) + θ ≠ 0 := by linarith
  field_simp
  ring

/-- **The two jumps agree only for a fair coin**, where both are `1/6`. -/
theorem jump_eq_iff (h0 : 0 < θ) (h1 : θ < 1) :
    θ * (1 - θ) / (2 - θ) = θ * (1 - θ) / (1 + θ) ↔ θ = 1 / 2 := by
  have hp : 0 < θ * (1 - θ) := mul_pos h0 (by linarith)
  rw [div_eq_div_iff (by linarith) (by linarith)]
  constructor
  · intro h
    have : θ * (1 - θ) * (2 * θ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · rintro rfl; norm_num

theorem jump_fair : (1 / 2 : ℚ) * (1 - 1 / 2) / (2 - 1 / 2) = 1 / 6 ∧
    (1 / 2 : ℚ) * (1 - 1 / 2) / (1 + 1 / 2) = 1 / 6 := by norm_num

/-! ### Sure-to-wake bridges are on Lewis's side of (L1) -/

variable (θ)

/-- The rule of a bridge on the memory threads. -/
abbrev credRule (b : Bridge Coin Stage) : Rule := cred (lewisExp θ) (lewisExp θ).memory b

/-- Every sure-to-wake bridge satisfies (L1): `cred_append_singleton_of_certain` restated. It
holds because `cred` reads thread weights only; see `elga_forward` for a bridge that may halt. -/
theorem l1_cred (b : Bridge Coin Stage) : L1 θ (credRule θ b) :=
  fun E _ _ hc => cred_append_singleton_of_certain _ _ b E hc

/-- No sure-to-wake bridge satisfies (E7). -/
theorem not_e7_cred (b : Bridge Coin Stage) : ¬ E7 (credRule θ b) :=
  fun e7 => not_l1_of_e7 e7 (l1_cred θ b)

/-- The weight of the heads stream. -/
abbrev hM (b : Bridge Coin Stage) : ℚ := b.sel .H .monTold
/-- The weight of the tails stream through Monday. -/
abbrev tM (b : Bridge Coin Stage) : ℚ := b.sel .T .monTold
/-- The weight of the tails stream of Tuesday's awakening. -/
abbrev tT (b : Bridge Coin Stage) : ℚ := b.sel .T .tueWake

theorem rho_sun (b : Bridge Coin Stage) :
    rho (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ * hM b ∧
      rho (lewisExp θ) (lewisExp θ).memory b univ hSun =
        θ * hM b + (1 - θ) * (tM b + tT b) := by
  constructor
  · simp [rho, threads_memory, stream_memory]
  · simp [rho, Coin.sum_eq, threads_memory, stream_memory]

theorem rho_told (b : Bridge Coin Stage) :
    rho (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ * hM b ∧
      rho (lewisExp θ) (lewisExp θ).memory b univ hTold = θ * hM b + (1 - θ) * tM b := by
  constructor
  · simp [rho, threads_memory, stream_memory]
  · simp [rho, Coin.sum_eq, threads_memory, stream_memory]

/-- `P₋(HEADS)` of a bridge. -/
theorem cred_sun (b : Bridge Coin Stage) :
    credRule θ b {.H} hSun = θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b)) := by
  rw [credRule, cred, (rho_sun θ b).1, (rho_sun θ b).2]

/-- `P(HEADS)` of a bridge: the same. -/
theorem cred_wake (b : Bridge Coin Stage) :
    credRule θ b {.H} hWake = θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b)) := by
  rw [(l1_cred θ b).waking, cred_sun]

/-- `P₊(HEADS)` of a bridge. -/
theorem cred_told (b : Bridge Coin Stage) :
    credRule θ b {.H} hTold = θ * hM b / (θ * hM b + (1 - θ) * tM b) := by
  rw [credRule, cred, (rho_told θ b).1, (rho_told θ b).2]

/-- **A bridge with equal weight on the two tails streams stands on the common ground**: its
centred credence is the normalised weight of the three streams, and (2), (3) are theorems. -/
theorem commonGround_cred {b : Bridge Coin Stage} (h0 : 0 < θ) (h1 : θ < 1) (hH : 0 < hM b)
    (hT : 0 < tM b) (hi : tM b = tT b) :
    CommonGround (credRule θ b) fun c =>
      match c with
      | .H1 => θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b))
      | .T1 => (1 - θ) * tM b / (θ * hM b + (1 - θ) * (tM b + tT b))
      | .T2 => (1 - θ) * tT b / (θ * hM b + (1 - θ) * (tM b + tT b)) := by
  have hT' : 0 < tT b := hi ▸ hT
  have h1' : 0 < 1 - θ := by linarith
  have hZ : 0 < θ * hM b + (1 - θ) * (tM b + tT b) := by positivity
  refine ⟨?_, ?_, ?_, cred_wake θ b, ?_⟩
  · rintro (_ | _ | _) <;> positivity
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hZ.ne']; ring
  · rw [hi]
  · rw [cred_told, ← add_div, div_div_div_cancel_right₀ hZ.ne']

/-- **Lewis's position is the census bridge**: common ground, (5) and (L1) hold and (E1)
fails. -/
theorem lewis_census (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) P) ∧
      SundayPP θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) ∧
      L1 θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) ∧
      ¬ E1 θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) := by
  have hs : ∀ t, (census (lewisExp θ) (lewisExp θ).memory).sel .H t = 1 ∧
      (census (lewisExp θ) (lewisExp θ).memory).sel .T t = 1 / 2 := fun t => by
    simp [census, threads_memory]
  have cg := commonGround_cred θ (b := census (lewisExp θ) (lewisExp θ).memory) h0 h1
    (by rw [hM, (hs _).1]; norm_num) (by rw [tM, (hs _).2]; norm_num)
    (by rw [tM, tT, (hs _).2, (hs _).2])
  have pp : SundayPP θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) := by
    rw [SundayPP, cred_sun, hM, tM, tT, (hs _).1, (hs _).2, (hs _).2]
    rw [div_eq_iff (by norm_num)]
    ring
  exact ⟨⟨_, cg⟩, pp, l1_cred θ _, not_e1_of_l1 h0 h1 cg pp (l1_cred θ _)⟩

/-- The backward slot bridge (sure to wake, weight one per stream): `θ / (2 - θ)` on Sunday
and on waking, `θ` after "Monday". It satisfies (E1) and (L1) and violates (5). The forward
slot bridge keeps (5): `forwardRule_values`. -/
theorem address_values :
    credRule θ address {.H} hSun = θ / (2 - θ) ∧ credRule θ address {.H} hWake = θ / (2 - θ) ∧
      credRule θ address {.H} hTold = θ := by
  have e : θ * 1 + (1 - θ) * (1 + 1) = 2 - θ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cred_sun]; simp only [hM, tM, tT, address]; rw [e, mul_one]
  · rw [cred_wake]; simp only [hM, tM, tT, address]; rw [e, mul_one]
  · rw [cred_told]; simp only [hM, tM, address]; rw [div_eq_iff (by linarith)]; ring

/-- Among the sure-to-wake mixtures `x • address + y • census` exactly the pure census gives the
coin its chance on Sunday. -/
theorem sundayPP_mix_iff (h0 : 0 < θ) (h1 : θ < 1) {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    SundayPP θ (credRule θ (Bridge.mix x y address (census (lewisExp θ) (lewisExp θ).memory)))
      ↔ x = 0 := by
  have hs : ∀ t, (census (lewisExp θ) (lewisExp θ).memory).sel .H t = 1 ∧
      (census (lewisExp θ) (lewisExp θ).memory).sel .T t = 1 / 2 := fun t => by
    simp [census, threads_memory]
  rw [SundayPP, cred_sun]
  simp only [hM, tM, tT, Bridge.mix, address, (hs _).1, (hs _).2]
  have h1' : 0 < 1 - θ := by linarith
  have hd : 0 < θ * (x * 1 + y * 1) + (1 - θ) * (x * 1 + y * (1 / 2) + (x * 1 + y * (1 / 2))) := by
    have : 0 < θ * (x + y) := mul_pos h0 hxy
    have : 0 ≤ (1 - θ) * x := mul_nonneg h1'.le hx
    nlinarith
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have : θ * (1 - θ) * x = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos h0 h1').ne'
    · exact h'
  · rintro rfl; ring

/-! ### Elga's position: SIA over stages, and the forward slot bridge -/

/-- The rule that follows Beauty's body and counts every stage that remembers the evidence,
with weight one on each body. In this experiment it is SIA over stages. -/
abbrev countRule : Rule := credC (lewisExp θ) (lewisExp θ).body .count address

theorem threads_body (c : Coin) :
    threads (lewisExp θ) (lewisExp θ).body c =
      match c with
      | .H => {.monTold}
      | .T => {.tueWake} := by
  change bodyLineage.leaves (stages c) = _
  cases c <;> decide

theorem countRule_values (h1 : θ < 1) :
    countRule θ {.H} hSun = θ ∧ countRule θ {.H} hWake = θ / (2 - θ) ∧
      countRule θ {.H} hTold = θ := by
  -- the recall of a stage does not depend on the chance, so it can be computed at `θ = 0`
  have o1 : ∀ h : List Obs, occurrences (lewisExp θ) (lewisExp θ).body .H .monTold h =
      (bodyLineage.chain .monTold).countP fun s =>
        stream (lewisExp 0) (lewisExp 0).memory .H s = h := fun _ => rfl
  have o2 : ∀ h : List Obs, occurrences (lewisExp θ) (lewisExp θ).body .T .tueWake h =
      (bodyLineage.chain .tueWake).countP fun s =>
        stream (lewisExp 0) (lewisExp 0).memory .T s = h := fun _ => rfl
  have c1 : occurrences (lewisExp θ) (lewisExp θ).body .H .monTold hSun = 1 := by rw [o1]; decide
  have c2 : occurrences (lewisExp θ) (lewisExp θ).body .T .tueWake hSun = 1 := by rw [o2]; decide
  have c3 : occurrences (lewisExp θ) (lewisExp θ).body .H .monTold hWake = 1 := by rw [o1]; decide
  have c4 : occurrences (lewisExp θ) (lewisExp θ).body .T .tueWake hWake = 2 := by rw [o2]; decide
  have c5 : occurrences (lewisExp θ) (lewisExp θ).body .H .monTold hTold = 1 := by rw [o1]; decide
  have c6 : occurrences (lewisExp θ) (lewisExp θ).body .T .tueWake hTold = 1 := by rw [o2]; decide
  refine ⟨?_, ?_, ?_⟩
  · simp [countRule, credC, rhoC, Coin.sum_eq, threads_body, c1, c2, Centring.weight, address]
  · simp only [countRule, credC, rhoC, Coin.sum_eq, threads_body, c3, c4, Centring.weight,
      address, sum_singleton, prior_heads, prior_tails]
    rw [div_eq_div_iff (by norm_num; linarith) (by linarith)]
    push_cast
    ring
  · simp [countRule, credC, rhoC, Coin.sum_eq, threads_body, c5, c6, Centring.weight, address]

/-- Any rule with the values `θ`, `θ / (2 - θ)`, `θ` holds Elga's position: common ground, (5),
(E1) and (E7), and not (L1). -/
theorem elga_of_values (h0 : 0 < θ) (h1 : θ < 1) {R : Rule} (v1 : R {.H} hSun = θ)
    (v2 : R {.H} hWake = θ / (2 - θ)) (v3 : R {.H} hTold = θ) :
    (∃ P, CommonGround R P) ∧ SundayPP θ R ∧ E1 θ R ∧ E7 R ∧ ¬ L1 θ R := by
  have h2 : (0 : ℚ) < 2 - θ := by linarith
  have h1' : 0 < 1 - θ := by linarith
  have cg : CommonGround R fun c =>
      match c with
      | .H1 => θ / (2 - θ)
      | .T1 => (1 - θ) / (2 - θ)
      | .T2 => (1 - θ) / (2 - θ) := by
    refine ⟨?_, ?_, rfl, v2, ?_⟩
    · rintro (_ | _ | _) <;> positivity
    · rw [← add_div, ← add_div, div_eq_one_iff_eq h2.ne']; ring
    · rw [v3, ← add_div, div_div_div_cancel_right₀ h2.ne']
      rw [eq_div_iff (by linarith)]; ring
  have e7 := e7_of_e1 h0 h1 cg v1 v3
  exact ⟨⟨_, cg⟩, v1, v3, e7, not_l1_of_e7 e7⟩

/-- **SIA over stages holds Elga's position.** -/
theorem elga_count (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (countRule θ) P) ∧ SundayPP θ (countRule θ) ∧ E1 θ (countRule θ) ∧
      E7 (countRule θ) ∧ ¬ L1 θ (countRule θ) :=
  elga_of_values θ h0 h1 (countRule_values θ h1).1 (countRule_values θ h1).2.1
    (countRule_values θ h1).2.2

/-- **The forward slot bridge**: follow Sunday's Beauty to the Monday slot or to the Tuesday
slot; on heads the Tuesday slot is empty and that stream ends after Sunday. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | .H, .monTold => 1
    | .T, .monTold => 1
    | .T, .tueWake => 1
    | _, _ => 0⟩

/-- The rule of the forward slot bridge (`credAll`: the bridge may halt). -/
abbrev forwardRule : Rule := credAll (lewisExp θ) (lewisExp θ).memory forwardAddress

/-- The forward slot bridge's weight in world `c` on streams beginning with `h`; it does not
depend on the chance. -/
def forwardInner (c : Coin) (h : List Obs) : ℚ :=
  ∑ s ∈ stages c,
    if h <+: stream (lewisExp 0) (lewisExp 0).memory c s then forwardAddress.sel c s else 0

theorem rhoAll_forwardAddress (E : Finset Coin) (h : List Obs) :
    rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress E h =
      ∑ c ∈ E, (lewisExp θ).prior c * forwardInner c h := rfl

theorem forwardInner_values :
    (forwardInner .H hSun = 2 ∧ forwardInner .T hSun = 2) ∧
      (forwardInner .H hWake = 1 ∧ forwardInner .T hWake = 2) ∧
      (forwardInner .H hTold = 1 ∧ forwardInner .T hTold = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **The forward slot bridge has Elga's three credences**: `θ` on Sunday, `θ / (2 - θ)` on
waking, `θ` after "Monday". -/
theorem forwardRule_values :
    forwardRule θ {.H} hSun = θ ∧ forwardRule θ {.H} hWake = θ / (2 - θ) ∧
      forwardRule θ {.H} hTold = θ := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := forwardInner_values
  refine ⟨?_, ?_, ?_⟩
  · rw [forwardRule, credAll, rhoAll_forwardAddress, rhoAll_forwardAddress, sum_singleton,
      Coin.sum_eq, a1, a2, prior_heads, prior_tails,
      show θ * 2 + (1 - θ) * 2 = 2 by ring]
    ring
  · rw [forwardRule, credAll, rhoAll_forwardAddress, rhoAll_forwardAddress, sum_singleton,
      Coin.sum_eq, b1, b2, prior_heads, prior_tails,
      show θ * 1 + (1 - θ) * 2 = 2 - θ by ring, mul_one]
  · rw [forwardRule, credAll, rhoAll_forwardAddress, rhoAll_forwardAddress, sum_singleton,
      Coin.sum_eq, c1, c2, prior_heads, prior_tails,
      show θ * 1 + (1 - θ) * 1 = 1 by ring]
    ring

/-- **Elga's position is a stream theory**: the forward slot bridge satisfies common ground,
(5), (E1) and (E7). -/
theorem elga_forward (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (forwardRule θ) P) ∧ SundayPP θ (forwardRule θ) ∧ E1 θ (forwardRule θ) ∧
      E7 (forwardRule θ) ∧ ¬ L1 θ (forwardRule θ) :=
  elga_of_values θ h0 h1 (forwardRule_values θ).1 (forwardRule_values θ).2.1
    (forwardRule_values θ).2.2

/-- What the forward slot bridge gives up: on Sunday its probability of waking is `1 - θ / 2`,
not `1`. -/
theorem wakingProb_forward :
    rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress univ hWake /
      rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress univ hSun = 1 - θ / 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩ := forwardInner_values
  rw [rhoAll_forwardAddress, rhoAll_forwardAddress, Coin.sum_eq, Coin.sum_eq, a1, a2, b1, b2,
    prior_heads, prior_tails, show θ * 2 + (1 - θ) * 2 = 2 by ring]
  ring

/-- **No bridge that is certain on Sunday of waking satisfies (E7)**, whether or not it may
halt elsewhere. Elga's credences and Sunday-certainty of waking exclude each other for weights
on streams. -/
theorem not_e7_of_certainFor {b : Bridge Coin Stage}
    (hc : CertainFor (lewisExp θ) (lewisExp θ).memory b hSun .wake) :
    ¬ E7 (credAll (lewisExp θ) (lewisExp θ).memory b) := by
  intro e7
  have h : credAll (lewisExp θ) (lewisExp θ).memory b {.H} (hSun ++ [.wake]) =
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun :=
    credAll_append_singleton_of_certainFor (lewisExp θ) (lewisExp θ).memory {.H} hc
  exact e7 h

end SOA.Problems.ElgaLewis
