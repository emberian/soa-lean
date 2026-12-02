import SOA.Problems.Basic
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Sleeping Beauty and the Sailor's Child: physically different worlds, the same stream weights

In a one-shot four-world model without temporal stages, incubator Sleeping Beauty and the Sailor's
Child share the same four worlds, occupancy relation, and prior. Physically they are distinct:

* **Beauty** (`beauty`): on tails there is *one* world, with two copies made by one process.
  Which room the single heads copy is put in is a physical fact; on tails nothing corresponds to
  it. So there are three worlds, `BWorld = heads A | heads B | tails`, with prior
  `1/4, 1/4, 1/2`.
* **Sailor** (`sailor`): the order of the ports is a physical fact in every world, so there are
  four worlds `World` with prior `1/4` each, and on tails the two differ in which child was
  conceived first (`birthOrder`).

Each observer has two stages. In `beautyLate` (§1.6) she first validates the setup and then
sees her room; in `beautyEarly` (§1.8) and in `sailor` (§1.7) the place comes first.

## Result: the collapse persists

**This file does not separate the problems.** Both children observe `[place r, setup]`, so as
streams `sailor` is `beautyEarly`, and the 3-versus-4-world difference is immaterial:

* `rho_sailor_eq_rho_collapse`: every Sailor bridge `b` gives, on every history and event, the
  weights of the Beauty bridge `collapse b` (average over the port order on tails), and every
  Beauty bridge is `collapse (lift b')`. No history reveals the port order on tails.
* `cred_sailor_descriptionCensus_comp`: a rule that reads the same description in both problems
  gives the same answer in both, at every history.
* `cred_beauty_descriptionCensus`, `cred_sailor_descriptionCensus`: a description census
  answers `1/2` when the description fails to separate the two tails observers and `1/3` when
  it separates them, in either problem. Instances: `cred_census` (`1/2` everywhere),
  `cred_location` (`1/3` everywhere), `cred_content` (stream content: `1/2` for late-label
  Beauty, `1/3` for early-label Beauty and the Sailor's child alike).
* `cred_birthOrder`: the census over "the first-conceived child" is the one rule that exists
  only in the Sailor's problem (`birthOrder_not_comp`); it gives the Amsterdam child `1/2`, and
  by the collapse theorem its stream weights are still those of a Beauty bridge.

Thus no single bridge rule in this two-stage stream model gives Beauty `1/2` and the Sailor's
child `1/3`: any description that separates the children but not the copies is a different rule
in each problem, whatever it is called.

## Separating Beauty and the Sailor's Child

Armstrong's Sailor's children have "very distinct experiences" before either can validate the
setup, and his §1.8 condition 4 depends on the algorithmic complexity of the map between the
two histories. Neither is represented in the abstract two-stage streams of this file.
Coordinate-free causal cones equipped with complexity-priced enriched lightcone records separate
the Sailor's Child from cloned Beauty in `SOA.Embedded.CausalSelfLocation`
(`BeautySailorUnification`).

References: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`),
§1.6–1.9; R. Neal, *Puzzles of anthropic reasoning resolved using full non-indexical
conditioning* (2006) for the Sailor's Child.
-/

open Finset

namespace SOA.Problems.BeautySailor

/-- The two stages of an experimental observer at the place `r`. -/
inductive Stage
  /-- Her first stage. -/
  | early (r : Side)
  /-- Her second stage. -/
  | late (r : Side)
  deriving DecidableEq

instance : Fintype Stage :=
  ⟨{.early .A, .early .B, .late .A, .late .B}, by rintro (r | r) <;> cases r <;> simp⟩

/-- Where a stage is: the room, or the city. -/
def Stage.location : Stage → Side
  | .early r => r
  | .late r => r

/-- What a stage can observe. -/
inductive Obs
  /-- Seeing the room label; growing up in the city. -/
  | place (r : Side)
  /-- The experiences that validate the setup. -/
  | setup
  deriving DecidableEq

instance : Fintype Obs :=
  ⟨{.place .A, .place .B, .setup}, by rintro (r | _) <;> (try cases r) <;> simp⟩

/-- Each observer's second stage continues her first; nobody continues anybody else. -/
def lineage : Lineage Stage where
  parent
    | .early _ => none
    | .late r => some (.early r)
  rank
    | .early _ => 0
    | .late _ => 1
  rank_lt := by
    rintro (r | r) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h; simp

/-- Setup first, place second (§1.6). -/
def obsLate : Stage → Obs
  | .early _ => .setup
  | .late r => .place r

/-- Place first, setup second (§1.7, §1.8). -/
def obsEarly : Stage → Obs
  | .early r => .place r
  | .late _ => .setup

/-! ### Beauty: one tails world -/

/-- The worlds of the incubator: the room of the single heads copy is physical; on tails there
is nothing for an auxiliary variable to be. -/
inductive BWorld
  /-- Heads, the copy made in room `r`. -/
  | heads (r : Side)
  /-- Tails, a copy in each room. -/
  | tails
  deriving DecidableEq

instance : Fintype BWorld :=
  ⟨{.heads .A, .heads .B, .tails}, by rintro (r | _) <;> (try cases r) <;> simp⟩

theorem BWorld.sum_eq {M : Type*} [AddCommMonoid M] (f : BWorld → M) :
    ∑ w, f w = f (.heads .A) + f (.heads .B) + f .tails := by
  rw [show (univ : Finset BWorld) = {.heads .A, .heads .B, .tails} from rfl,
    sum_insert (by decide), sum_pair (by decide), add_assoc]

/-- The stages of a Beauty world. -/
def bStages : BWorld → Finset Stage
  | .heads r => {.early r, .late r}
  | .tails => univ

/-- The incubator Sleeping Beauty whose stages observe `o`. -/
def beauty (o : Stage → Obs) : Experiment BWorld Stage Obs where
  prior
    | .heads _ => 1 / 4
    | .tails => 1 / 2
  stages := bStages
  body _ := lineage
  memory _ := lineage
  obs _ := o

/-- Incubator Sleeping Beauty, room label after validation (§1.6). -/
abbrev beautyLate : Experiment BWorld Stage Obs := beauty obsLate
/-- Incubator Sleeping Beauty, room label before validation (§1.8). -/
abbrev beautyEarly : Experiment BWorld Stage Obs := beauty obsEarly

/-- Heads, as an event of Beauty's worlds. -/
def bHeads : Finset BWorld := {.heads .A, .heads .B}

/-! ### The Sailor's Child: two tails worlds -/

/-- The stages of a Sailor world: `w.aux` is the port visited first. -/
def sStages (w : World) : Finset Stage :=
  match w.coin with
  | .H => {.early w.aux, .late w.aux}
  | .T => univ

/-- The Sailor's Child (§1.7). -/
def sailor : Experiment World Stage Obs where
  prior _ := 1 / 4
  stages := sStages
  body _ := lineage
  memory _ := lineage
  obs _ := obsEarly

/-- Heads, as an event of the Sailor's worlds. -/
def sHeads : Finset World := {⟨.H, .A⟩, ⟨.H, .B⟩}

/-- Forget the port order on tails. -/
def collapseWorld : World → BWorld
  | ⟨.H, x⟩ => .heads x
  | ⟨.T, _⟩ => .tails

/-! ### Physical descriptions -/

/-- Is this the child conceived at the first port? -/
def birthOrder : World → Stage → Bool := fun w s => decide (s.location = w.aux)

/-- Where the observer is: a description available in every one of the problems. -/
def location {W : Type*} : W → Stage → Side := fun _ s => s.location

/-- The stream content of a thread up to time `n`. -/
def content {W : Type*} (X : Experiment W Stage Obs) (n : ℕ) : W → Stage → List Obs :=
  fun w t => (stream X X.memory w t).take n

/-! ### Threads and streams -/

theorem threads_beauty (o : Stage → Obs) :
    (∀ r, threads (beauty o) (beauty o).memory (.heads r) = {.late r}) ∧
      threads (beauty o) (beauty o).memory .tails = {.late .A, .late .B} := by
  refine ⟨fun r => ?_, ?_⟩
  · change lineage.leaves (bStages (.heads r)) = _
    cases r <;> decide
  · change lineage.leaves (bStages .tails) = _
    decide

@[simp] theorem beauty_prior_heads (o : Stage → Obs) (r : Side) :
    (beauty o).prior (.heads r) = 1 / 4 := rfl
@[simp] theorem beauty_prior_tails (o : Stage → Obs) : (beauty o).prior .tails = 1 / 2 := rfl
@[simp] theorem sailor_prior (w : World) : sailor.prior w = 1 / 4 := rfl

theorem threads_sailor (w : World) :
    threads sailor sailor.memory w = threads beautyEarly beautyEarly.memory (collapseWorld w) := by
  obtain ⟨c, x⟩ := w
  cases c <;> cases x <;> decide

theorem stream_beauty (o : Stage → Obs) (w : BWorld) (r : Side) :
    stream (beauty o) (beauty o).memory w (.late r) = [o (.early r), o (.late r)] := rfl

theorem stream_sailor (w : World) (t : Stage) :
    stream sailor sailor.memory w t = stream beautyEarly beautyEarly.memory (collapseWorld w) t :=
  rfl

/-- The full history of the room-`A` Beauty, label late. -/
abbrev hLate : List Obs := [.setup, .place .A]
/-- The full history of the room-`A` Beauty with the label early, and of the Amsterdam child. -/
abbrev hEarly : List Obs := [.place .A, .setup]

/-! ### The problems have the same attainable stream weights -/

/-- The Beauty bridge with the stream weights of a Sailor bridge: average over the port order
on tails. -/
def collapse (b : Bridge World Stage) : Bridge BWorld Stage :=
  ⟨fun w t => match w with
    | .heads x => b.sel ⟨.H, x⟩ t
    | .tails => (b.sel ⟨.T, .A⟩ t + b.sel ⟨.T, .B⟩ t) / 2⟩

/-- A Beauty bridge read as a Sailor bridge that ignores the port order on tails. -/
def lift (b : Bridge BWorld Stage) : Bridge World Stage := ⟨fun w t => b.sel (collapseWorld w) t⟩

theorem collapse_lift (b : Bridge BWorld Stage) : collapse (lift b) = b := by
  cases b with
  | mk sel =>
    simp only [collapse, lift, collapseWorld, Bridge.mk.injEq]
    funext w t
    cases w <;> simp

theorem rho_sailor_singleton (b : Bridge World Stage) (v : BWorld) (h : List Obs) :
    rho sailor sailor.memory b (univ.filter fun w => collapseWorld w = v) h =
      rho beautyEarly beautyEarly.memory (collapse b) {v} h := by
  have hf : ∀ v, (univ.filter fun w : World => collapseWorld w = v) =
      match v with
      | .heads x => {⟨.H, x⟩}
      | .tails => {⟨.T, .A⟩, ⟨.T, .B⟩} := by
    intro v; cases v with
    | heads x => cases x <;> decide
    | tails => decide
  rw [hf]
  cases v with
  | heads x =>
    rw [rho, rho, sum_singleton, sum_singleton]
    rfl
  | tails =>
    rw [rho, rho, sum_singleton, sum_pair (show (⟨.T, .A⟩ : World) ≠ ⟨.T, .B⟩ by decide)]
    change 1 / 4 * (∑ t ∈ threads beautyEarly beautyEarly.memory .tails,
        if h <+: stream beautyEarly beautyEarly.memory .tails t then b.sel ⟨.T, .A⟩ t else 0) +
      1 / 4 * (∑ t ∈ threads beautyEarly beautyEarly.memory .tails,
        if h <+: stream beautyEarly beautyEarly.memory .tails t then b.sel ⟨.T, .B⟩ t else 0) =
      1 / 2 * ∑ t ∈ threads beautyEarly beautyEarly.memory .tails,
        if h <+: stream beautyEarly beautyEarly.memory .tails t then
          (b.sel ⟨.T, .A⟩ t + b.sel ⟨.T, .B⟩ t) / 2 else 0
    rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> ring

/-- **Same attainable stream weights.** On every history and every event, a Sailor bridge has
the weights of its collapse in early-label Beauty. -/
theorem rho_sailor_eq_rho_collapse (b : Bridge World Stage) (E : Finset BWorld) (h : List Obs) :
    rho sailor sailor.memory b (univ.filter fun w => collapseWorld w ∈ E) h =
      rho beautyEarly beautyEarly.memory (collapse b) E h := by
  have h1 : rho beautyEarly beautyEarly.memory (collapse b) E h =
      ∑ v ∈ E, rho beautyEarly beautyEarly.memory (collapse b) {v} h := by
    simp [rho]
  rw [h1]
  simp only [← rho_sailor_singleton]
  unfold rho
  exact (sum_fiberwise_of_maps_to (g := collapseWorld)
    (fun w hw => (mem_filter.1 hw).2) _).symm.trans
    (sum_congr rfl fun v hv => sum_congr (by
      ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h2 ▸ hv, h2⟩⟩) fun _ _ => rfl)

theorem filter_collapseWorld_bHeads :
    (univ.filter fun w : World => collapseWorld w ∈ bHeads) = sHeads := by decide

/-- The coin credences of a Sailor bridge are those of its collapse. -/
theorem cred_sailor_eq_cred_collapse (b : Bridge World Stage) (h : List Obs) :
    cred sailor sailor.memory b sHeads h =
      cred beautyEarly beautyEarly.memory (collapse b) bHeads h := by
  have hu : (univ.filter fun w : World => collapseWorld w ∈ (univ : Finset BWorld)) = univ := by
    simp
  rw [cred, cred, ← rho_sailor_eq_rho_collapse, ← rho_sailor_eq_rho_collapse,
    filter_collapseWorld_bHeads, hu]

/-! ### Credence at the full history, for every bridge -/

theorem cred_beautyLate (b : Bridge BWorld Stage) :
    cred beautyLate beautyLate.memory b bHeads hLate =
      b.sel (.heads .A) (.late .A) /
        (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A)) := by
  have h1 : rho beautyLate beautyLate.memory b bHeads hLate =
      1 / 4 * b.sel (.heads .A) (.late .A) := by
    simp [rho, bHeads, (threads_beauty _).1, stream_beauty, obsLate]
  have h2 : rho beautyLate beautyLate.memory b univ hLate =
      1 / 4 * (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A)) := by
    simp [rho, BWorld.sum_eq, (threads_beauty _).1, (threads_beauty _).2, stream_beauty, obsLate]
    ring
  rw [cred, h1, h2, mul_div_mul_left _ _ (by norm_num)]

theorem cred_beautyEarly (b : Bridge BWorld Stage) :
    cred beautyEarly beautyEarly.memory b bHeads hEarly =
      b.sel (.heads .A) (.late .A) /
        (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A)) := by
  have h1 : rho beautyEarly beautyEarly.memory b bHeads hEarly =
      1 / 4 * b.sel (.heads .A) (.late .A) := by
    simp [rho, bHeads, (threads_beauty _).1, stream_beauty, obsEarly]
  have h2 : rho beautyEarly beautyEarly.memory b univ hEarly =
      1 / 4 * (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A)) := by
    simp [rho, BWorld.sum_eq, (threads_beauty _).1, (threads_beauty _).2, stream_beauty, obsEarly]
    ring
  rw [cred, h1, h2, mul_div_mul_left _ _ (by norm_num)]

theorem cred_sailor (b : Bridge World Stage) :
    cred sailor sailor.memory b sHeads hEarly =
      b.sel ⟨.H, .A⟩ (.late .A) /
        (b.sel ⟨.H, .A⟩ (.late .A) + b.sel ⟨.T, .A⟩ (.late .A) + b.sel ⟨.T, .B⟩ (.late .A)) := by
  rw [cred_sailor_eq_cred_collapse, cred_beautyEarly]
  simp only [collapse]
  congr 1
  ring

/-! ### Description censuses -/

/-- **A description census in Beauty's problem** answers `1/2` if the description does not
separate the two tails copies and `1/3` if it does. (`d` describes the room-`A` copy in the
worlds where she exists.) -/
theorem sel_beauty_descriptionCensus {F : Type*} [DecidableEq F] (o : Stage → Obs)
    (φ : BWorld → Stage → F) (d : F) (hH : φ (.heads .A) (.late .A) = d)
    (hT : φ .tails (.late .A) = d) :
    (descriptionCensus (beauty o) (beauty o).memory φ d).sel (.heads .A) (.late .A) = 1 ∧
      (descriptionCensus (beauty o) (beauty o).memory φ d).sel .tails (.late .A) =
        if φ .tails (.late .B) = d then 1 / 2 else 1 := by
  constructor
  · simp [descriptionCensus, (threads_beauty o).1, hH, filter_singleton]
  · by_cases hB : φ .tails (.late .B) = d
    · simp [descriptionCensus, (threads_beauty o).2, hT, hB, filter_insert, filter_singleton]
    · simp [descriptionCensus, (threads_beauty o).2, hT, hB, filter_insert, filter_singleton]

theorem cred_beauty_descriptionCensus {F : Type*} [DecidableEq F]
    (φ : BWorld → Stage → F) (d : F) (hH : φ (.heads .A) (.late .A) = d)
    (hT : φ .tails (.late .A) = d) :
    cred beautyLate beautyLate.memory (descriptionCensus beautyLate beautyLate.memory φ d)
        bHeads hLate = (if φ .tails (.late .B) = d then 1 / 2 else 1 / 3) ∧
      cred beautyEarly beautyEarly.memory (descriptionCensus beautyEarly beautyEarly.memory φ d)
        bHeads hEarly = if φ .tails (.late .B) = d then 1 / 2 else 1 / 3 := by
  rw [cred_beautyLate, cred_beautyEarly, (sel_beauty_descriptionCensus _ φ d hH hT).1,
    (sel_beauty_descriptionCensus _ φ d hH hT).2, (sel_beauty_descriptionCensus _ φ d hH hT).1,
    (sel_beauty_descriptionCensus _ φ d hH hT).2]
  constructor <;> split_ifs <;> norm_num

/-- **A description census in the Sailor's problem**, for a description that does not read the
port order: `1/2` if it does not separate the two children, `1/3` if it does. -/
theorem cred_sailor_descriptionCensus {F : Type*} [DecidableEq F]
    (φ : Coin → Stage → F) (d : F) (hH : φ .H (.late .A) = d) (hT : φ .T (.late .A) = d) :
    cred sailor sailor.memory (descriptionCensus sailor sailor.memory (fun w => φ w.coin) d)
        sHeads hEarly = if φ .T (.late .B) = d then 1 / 2 else 1 / 3 := by
  have h1 : (descriptionCensus sailor sailor.memory (fun w => φ w.coin) d).sel ⟨.H, .A⟩ (.late .A)
      = 1 := by
    simp [descriptionCensus, threads_sailor, collapseWorld, (threads_beauty _).1, hH,
      filter_singleton]
  have h2 : ∀ x, (descriptionCensus sailor sailor.memory (fun w => φ w.coin) d).sel ⟨.T, x⟩
      (.late .A) = if φ .T (.late .B) = d then 1 / 2 else 1 := by
    intro x
    by_cases hB : φ .T (.late .B) = d
    · simp [descriptionCensus, threads_sailor, collapseWorld, (threads_beauty _).2, hT, hB,
        filter_insert, filter_singleton]
    · simp [descriptionCensus, threads_sailor, collapseWorld, (threads_beauty _).2, hT, hB,
        filter_insert, filter_singleton]
  rw [cred_sailor, h1, h2, h2]
  split_ifs <;> norm_num

/-- **Rules that read the same description cannot split the problems.** If the Sailor's
description is a Beauty description that ignores the port order, the description census gives
the Sailor's child what it gives early-label Beauty, at every history. -/
theorem cred_sailor_descriptionCensus_comp {F : Type*} [DecidableEq F]
    (φ : BWorld → Stage → F) (d : F) (h : List Obs) :
    cred sailor sailor.memory
        (descriptionCensus sailor sailor.memory (fun w => φ (collapseWorld w)) d) sHeads h =
      cred beautyEarly beautyEarly.memory (descriptionCensus beautyEarly beautyEarly.memory φ d)
        bHeads h := by
  rw [cred_sailor_eq_cred_collapse]
  congr 2
  simp only [collapse, descriptionCensus, threads_sailor, collapseWorld, Bridge.mk.injEq]
  funext w t
  cases w <;> simp

/-! ### The table -/

/-- **Census over everyone: `1/2` in all three problems.** -/
theorem cred_census :
    cred beautyLate beautyLate.memory (census beautyLate beautyLate.memory) bHeads hLate = 1 / 2 ∧
      cred beautyEarly beautyEarly.memory (census beautyEarly beautyEarly.memory) bHeads hEarly
        = 1 / 2 ∧
      cred sailor sailor.memory (census sailor sailor.memory) sHeads hEarly = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← descriptionCensus_unit]
    exact ((cred_beauty_descriptionCensus (fun _ _ => ()) () rfl rfl).1).trans (by simp)
  · rw [← descriptionCensus_unit]
    exact ((cred_beauty_descriptionCensus (fun _ _ => ()) () rfl rfl).2).trans (by simp)
  · rw [← descriptionCensus_unit]
    exact (cred_sailor_descriptionCensus (fun _ _ => ()) () rfl rfl).trans (by simp)

/-- **Census over a location: `1/3` in all three problems.** -/
theorem cred_location :
    cred beautyLate beautyLate.memory (descriptionCensus beautyLate beautyLate.memory location .A)
        bHeads hLate = 1 / 3 ∧
      cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory location .A) bHeads hEarly = 1 / 3 ∧
      cred sailor sailor.memory (descriptionCensus sailor sailor.memory location .A) sHeads hEarly
        = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((cred_beauty_descriptionCensus location .A rfl rfl).1).trans (by simp [location,
      Stage.location])
  · exact ((cred_beauty_descriptionCensus location .A rfl rfl).2).trans (by simp [location,
      Stage.location])
  · exact (cred_sailor_descriptionCensus (fun _ s => s.location) .A rfl rfl).trans
      (by simp [Stage.location])

/-- **Census over the observers whose stream starts like mine** (one symbol): `1/2` for
late-label Beauty, whose first symbol is shared, and `1/3` for early-label Beauty and for the
Sailor's child, whose first symbol is the place. Content does not tell §1.8 from §1.7. -/
theorem cred_content :
    cred beautyLate beautyLate.memory
        (descriptionCensus beautyLate beautyLate.memory (content beautyLate 1) [.setup])
        bHeads hLate = 1 / 2 ∧
      cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory (content beautyEarly 1) [.place .A])
        bHeads hEarly = 1 / 3 ∧
      cred sailor sailor.memory
        (descriptionCensus sailor sailor.memory (content sailor 1) [.place .A]) sHeads hEarly
        = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((cred_beauty_descriptionCensus (content beautyLate 1) [.setup] rfl rfl).1).trans
      (by simp [content, stream_beauty, obsLate])
  · exact ((cred_beauty_descriptionCensus (content beautyEarly 1) [.place .A] rfl rfl).2).trans
      (by simp [content, stream_beauty, obsEarly])
  · have e : content sailor 1 = fun w => content beautyEarly 1 (collapseWorld w) := rfl
    rw [e, cred_sailor_descriptionCensus_comp]
    exact ((cred_beauty_descriptionCensus (content beautyEarly 1) [.place .A] rfl rfl).2).trans
      (by simp [content, stream_beauty, obsEarly])

/-- **Census over the first-conceived child**: a rule that exists only where the port order is
physical. It gives the Amsterdam child `1/2`. -/
theorem cred_birthOrder :
    cred sailor sailor.memory (descriptionCensus sailor sailor.memory birthOrder true)
      sHeads hEarly = 1 / 2 := by
  rw [cred_sailor]
  have h1 : (descriptionCensus sailor sailor.memory birthOrder true).sel ⟨.H, .A⟩ (.late .A)
      = 1 := by
    simp [descriptionCensus, threads_sailor, collapseWorld, (threads_beauty _).1, birthOrder,
      Stage.location, filter_singleton]
  have h2 : (descriptionCensus sailor sailor.memory birthOrder true).sel ⟨.T, .A⟩ (.late .A)
      = 1 := by
    simp [descriptionCensus, threads_sailor, collapseWorld, (threads_beauty _).2, birthOrder,
      Stage.location, filter_insert, filter_singleton]
  have h3 : (descriptionCensus sailor sailor.memory birthOrder true).sel ⟨.T, .B⟩ (.late .A)
      = 0 := by
    simp [descriptionCensus, birthOrder, Stage.location]
  rw [h1, h2, h3]
  norm_num

/-- The port order is not a description of Beauty's problem: `birthOrder` separates the two
tails worlds that `collapseWorld` identifies. -/
theorem birthOrder_not_comp :
    ¬ ∃ φ : BWorld → Stage → Bool, birthOrder = fun w => φ (collapseWorld w) := by
  rintro ⟨φ, h⟩
  have h1 := congrFun (congrFun h ⟨.T, .A⟩) (.late .A)
  have h2 := congrFun (congrFun h ⟨.T, .B⟩) (.late .A)
  simp only [birthOrder, Stage.location, collapseWorld] at h1 h2
  rw [← h2] at h1
  exact absurd h1 (by decide)

/-- Equivalence `Obs ≃ Option Side`. -/
def Obs.equivOptionSide : Obs ≃ Option Side where
  toFun
    | .setup => none
    | .place r => some r
  invFun
    | none => .setup
    | some r => .place r
  left_inv o := by cases o <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Obs :=
  Primcodable.ofEquiv (Option Side) Obs.equivOptionSide

end SOA.Problems.BeautySailor
