import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# Temporal agents: stages, lineages, forks, death and forgetting

In a one-shot anthropic model without time, an observer is a single point with a kernel,
duplication has no pre-fork Sunday stage, and equating memory loss with death is a stipulation
rather than a consequence of lineage structure. This file provides the temporal foundation.

## The model

* A **stage** (`S`) is a person-moment: Lewis's centre. A world `w` contains the stages
  `X.stages w`, and each stage makes one new observation `X.obs w s`.
* A **lineage** (`Lineage S`) says which earlier stage a stage continues. An experiment has two
  of them per world, and they are different data:
  * `X.body w`: physical continuity (the same body wakes up);
  * `X.memory w`: psychological continuity (whose memories this stage starts from).
  Memory erasure at a stage is `memory.parent ≠ body.parent`: the body continues, the memories
  restart from an earlier stage. A **fork** (duplication) is a stage with two children; a
  **pre-fork segment** is the shared part of the two chains; **death** is a stage with no child
  in the body lineage.
* `L.chain s` is the list of ancestors of `s`, oldest first, ending in `s`. A **thread** of a
  lineage is a leaf (`threads`), and its **stream** is the observations along its chain
  (`stream`). `X.recall w s`, what stage `s` remembers, is its stream in the memory lineage;
  `X.lived w s`, what its body went through, is its stream in the body lineage.
* A `Bridge` puts a weight on every stage; `rho` reads it on threads only.
  `rho X L b E h` is the weight of the streams of the
  `L`-threads that begin with `h`, in the worlds of `E`: this is SOA's `P_L` restricted to the
  world models of the problem. `cred` is the conditional credence in `E` given `h`.

## Main results

* `sum_rho_append_singleton_add_ended`: `Σ_a ρ(h ++ [a]) + (weight of threads that end at h) =
  ρ(h)`, an identity for every bridge. So `rho` is a semimeasure for nonnegative weights
  (`isSemimeasure_rho`), and its defect at `h` is exactly the weight of the streams that **end**
  at `h`. In the memory lineage a stream ends when nobody inherits the memories, which is what
  death and erasure have in common.
* `rho_eq_sum_threadMass`: `rho` is the mixture of the one-point semimeasures `threadMass` of
  the observer-streams (`isSemimeasure_threadMass`), with weights `prior w * b.sel w t`.
* `cred_append_singleton_of_certain`: an observation that every thread through `h` makes next
  does not move the credence of a bridge **that weighs threads only**. Such a bridge is sure to
  continue, so this is close to definitional. The general statement is
  `credAll_append_singleton_of_certainFor`: `rhoAll`/`credAll` let a bridge stop at any stage
  (weight on a non-leaf), `CertainFor b h a` says none of `b`'s weight ends at `h` or goes
  elsewhere, and only then is the credence unmoved. A bridge that halts at an empty slot is a
  halfer on Sunday and a thirder on waking (see the `forwardAddress` bridges in the problem
  files).
* Stage-centred rules. For an arbitrary lineage a thread's stream is not what its stages
  remember, so evidence "I remember `h`" must be located on the thread: `occurrences` counts the
  stages of a thread whose recall is `h`, and `Centring.exist` / `Centring.count` weigh a thread
  by whether there is one or by how many there are (`rhoC`, `credC`).
  `rhoC_memory`: **in the memory lineage both rules are `rho`**: centring is a choice only
  where bodies outlive memories.
* `census`, `address`, `descriptionCensus`: the bridges used by the problem files. The last one
  addresses observers by a physical description or by stream content, and takes a census among
  those described.

No measure theory is needed: worlds, stages and observations are finite and weights are
rational, so every number in the problem files is computed.

References: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`), §1.2 and
§2.2–2.4; D. Lewis, *Sleeping Beauty: reply to Elga*, Analysis 61 (2001), for centred worlds.
-/

open Finset

namespace SOA.Problems

variable {W S α : Type*}

/-! ## Lineages -/

/-- A lineage on stages: `parent s` is the stage that `s` continues, if any. `rank` is any
height function that witnesses well-foundedness (for instance the time of the stage). -/
structure Lineage (S : Type*) where
  /-- The stage this stage continues. -/
  parent : S → Option S
  /-- A height function: parents have smaller rank. -/
  rank : S → ℕ
  /-- Parents have smaller rank. -/
  rank_lt : ∀ s p, parent s = some p → rank p < rank s

namespace Lineage

/-- Ancestors of `s`, oldest first, following `f` for at most `n` steps. -/
def chainAux (f : S → Option S) : ℕ → S → List S
  | 0, s => [s]
  | n + 1, s =>
    match f s with
    | none => [s]
    | some p => chainAux f n p ++ [s]

/-- The chain of a stage: its ancestors, oldest first, ending in the stage itself. -/
def chain (L : Lineage S) (s : S) : List S := chainAux L.parent (L.rank s) s

theorem parent_eq_none_of_rank_eq_zero (L : Lineage S) {s : S} (h : L.rank s = 0) :
    L.parent s = none := by
  cases hp : L.parent s with
  | none => rfl
  | some p => exact absurd (L.rank_lt s p hp) (by omega)

theorem chainAux_eq (L : Lineage S) : ∀ (n m : ℕ) (s : S), L.rank s ≤ n → L.rank s ≤ m →
    chainAux L.parent n s = chainAux L.parent m s
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, s, hn, _ => by
    simp only [chainAux, L.parent_eq_none_of_rank_eq_zero (Nat.le_zero.1 hn)]
  | n + 1, 0, s, _, hm => by
    simp only [chainAux, L.parent_eq_none_of_rank_eq_zero (Nat.le_zero.1 hm)]
  | n + 1, m + 1, s, hn, hm => by
    cases hp : L.parent s with
    | none => simp only [chainAux, hp]
    | some p =>
      have := L.rank_lt s p hp
      simp only [chainAux, hp]
      rw [chainAux_eq L n m p (by omega) (by omega)]

theorem chain_of_parent_eq_none (L : Lineage S) {s : S} (h : L.parent s = none) :
    L.chain s = [s] := by
  unfold chain
  cases L.rank s <;> simp only [chainAux, h]

/-- The chain of a stage is the chain of its parent followed by the stage. -/
theorem chain_of_parent_eq_some (L : Lineage S) {s p : S} (h : L.parent s = some p) :
    L.chain s = L.chain p ++ [s] := by
  have hlt := L.rank_lt s p h
  unfold chain
  obtain ⟨k, hk⟩ : ∃ k, L.rank s = k + 1 := ⟨L.rank s - 1, by omega⟩
  rw [hk]
  simp only [chainAux, h]
  rw [chainAux_eq L k (L.rank p) p (by omega) le_rfl]

/-- The leaves of a lineage among the stages `X`: the stages nobody in `X` continues. -/
def leaves [DecidableEq S] (L : Lineage S) (X : Finset S) : Finset S :=
  X.filter fun s => ∀ s' ∈ X, L.parent s' ≠ some s

end Lineage

/-! ## Experiments, threads and streams -/

/-- A temporal experiment: worlds with a prior, the stages (person-moments) each world
contains, two lineages on them, and what each stage observes. -/
structure Experiment (W S α : Type*) where
  /-- The prior of the world model on worlds. -/
  prior : W → ℚ
  /-- The stages that exist in a world. -/
  stages : W → Finset S
  /-- Physical continuity: the stage whose body this stage continues. -/
  body : W → Lineage S
  /-- Psychological continuity: the stage whose memories this stage starts from. -/
  memory : W → Lineage S
  /-- The new observation a stage makes. -/
  obs : W → S → α

/-- A bridge: a weight for every thread (leaf stage) of every world. -/
structure Bridge (W S : Type*) where
  /-- `sel w t`: program weight for "in world `w`, output the stream of thread `t`". -/
  sel : W → S → ℚ

variable (X : Experiment W S α) (L : W → Lineage S)

/-- The threads of lineage `L` in world `w`: its leaves. -/
def threads [DecidableEq S] (w : W) : Finset S := (L w).leaves (X.stages w)

/-- The stream of a stage along lineage `L`: the observations of its chain, oldest first. -/
def stream (w : W) (s : S) : List α := ((L w).chain s).map (X.obs w)

/-- What a stage remembers: its stream along the memory lineage. -/
def Experiment.recall (w : W) (s : S) : List α := stream X X.memory w s

/-- What the body of a stage has gone through: its stream along the body lineage. -/
def Experiment.lived (w : W) (s : S) : List α := stream X X.body w s

theorem stream_of_parent_eq_none {w : W} {s : S} (h : (L w).parent s = none) :
    stream X L w s = [X.obs w s] := by
  rw [stream, (L w).chain_of_parent_eq_none h, List.map_singleton]

theorem stream_of_parent_eq_some {w : W} {s p : S} (h : (L w).parent s = some p) :
    stream X L w s = stream X L w p ++ [X.obs w s] := by
  rw [stream, (L w).chain_of_parent_eq_some h, List.map_append, List.map_singleton, stream]

section Semimeasure

variable [DecidableEq α]

/-- The one-point semimeasure of an observer-stream: `1` on its prefixes. -/
def threadMass (w : W) (t : S) (h : List α) : ℚ := if h <+: stream X L w t then 1 else 0

/-- A list is a prefix of `s` iff it is `s` or one more symbol keeps it a prefix; the two cases
exclude each other and the symbol is unique. -/
theorem sum_ite_append_singleton_prefix [Fintype α] (h s : List α) (c : ℚ) :
    (∑ a, if h ++ [a] <+: s then c else 0) + (if s = h then c else 0) =
      if h <+: s then c else 0 := by
  by_cases hp : h <+: s
  · obtain ⟨r, rfl⟩ := hp
    cases r with
    | nil =>
      have h1 : ∀ a, ¬ h ++ [a] <+: h := fun a ha => by simpa using ha.length_le
      simp [h1]
    | cons a₀ r => simp [List.prefix_append_right_inj, eq_comm]
  · have h1 : ∀ a, ¬ h ++ [a] <+: s := fun a ha => hp ((List.prefix_append h [a]).trans ha)
    have h2 : s ≠ h := by rintro rfl; exact hp (List.prefix_refl _)
    simp [h1, h2, hp]

/-- A semimeasure on finite streams, with rational values. -/
structure IsSemimeasure [Fintype α] (ν : List α → ℚ) : Prop where
  /-- Values are nonnegative. -/
  nonneg : ∀ h, 0 ≤ ν h
  /-- The empty history has weight at most one. -/
  nil_le_one : ν [] ≤ 1
  /-- The one-symbol extensions of a history weigh at most what it does. -/
  sum_append_singleton_le : ∀ h, ∑ a, ν (h ++ [a]) ≤ ν h

/-- Every observer-stream is a semimeasure on finite streams. -/
theorem isSemimeasure_threadMass [Fintype α] (w : W) (t : S) :
    IsSemimeasure (threadMass X L w t) where
  nonneg h := by unfold threadMass; split_ifs <;> norm_num
  nil_le_one := by simp [threadMass]
  sum_append_singleton_le h := by
    have := sum_ite_append_singleton_prefix h (stream X L w t) 1
    have h0 : (0 : ℚ) ≤ if stream X L w t = h then 1 else 0 := by split_ifs <;> norm_num
    simp only [threadMass]
    linarith

end Semimeasure

section Bridges

variable [DecidableEq S]

/-- The census bridge of a lineage: each world's weight is split evenly over its threads (SSA
with the threads as reference class). -/
def census : Bridge W S := ⟨fun w _ => 1 / (threads X L w).card⟩

/-- The address bridge: weight one for every thread (a fixed address per thread; SIA). -/
def address : Bridge W S := ⟨fun _ _ => 1⟩

/-- **Census over a description.** A description `φ w t` is what a program can read off the
observer on thread `t` in world `w` (a location, a physical make-up, a property of the stream).
The bridge finds the threads described by `d` and picks one of them uniformly; it is SSA with
reference class "the observers described by `d`". -/
def descriptionCensus {F : Type*} [DecidableEq F] (φ : W → S → F) (d : F) : Bridge W S :=
  ⟨fun w t => if φ w t = d then 1 / ((threads X L w).filter fun t' => φ w t' = d).card else 0⟩

/-- The census bridge is the census over the trivial description. -/
theorem descriptionCensus_unit :
    descriptionCensus X L (fun _ _ => ()) () = census X L := by
  simp [descriptionCensus, census]

/-- The mixture `x • b + y • b'` of two bridges. -/
def Bridge.mix (x y : ℚ) (b b' : Bridge W S) : Bridge W S :=
  ⟨fun w t => x * b.sel w t + y * b'.sel w t⟩

/-- A bridge with nonnegative weights. -/
def Bridge.Nonneg (b : Bridge W S) : Prop := ∀ w t, 0 ≤ b.sel w t

/-- A bridge that gives positive weight to every `L`-thread of the experiment. -/
def Bridge.PosOn (b : Bridge W S) : Prop := ∀ w, ∀ t ∈ threads X L w, 0 < b.sel w t

theorem census_nonneg : (census X L).Nonneg := fun _ _ => by
  simp only [census, one_div, inv_nonneg, Nat.cast_nonneg]

end Bridges

section Rho

variable [DecidableEq S] [DecidableEq α]

/-- `ρ(E, h)`: the weight of the `L`-streams beginning with `h`, in the worlds of `E`. -/
def rho (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, if h <+: stream X L w t then b.sel w t else 0

/-- The weight of the `L`-streams that are exactly `h` (they end there), in the worlds of `E`. -/
def ended (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, if stream X L w t = h then b.sel w t else 0

/-- The credence in the world event `E` given the history `h`. -/
def cred [Fintype W] (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  rho X L b E h / rho X L b univ h

/-- `rho` is the mixture of the observer-streams' one-point semimeasures. -/
theorem rho_eq_sum_threadMass (b : Bridge W S) (E : Finset W) (h : List α) :
    rho X L b E h =
      ∑ w ∈ E, ∑ t ∈ threads X L w, X.prior w * b.sel w t * threadMass X L w t h := by
  simp only [rho, threadMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- **Where the mass goes.** The one-symbol extensions of `h` carry the weight of `h` minus the
weight of the streams that end at `h`. An identity, for every bridge. -/
theorem sum_rho_append_singleton_add_ended [Fintype α] (b : Bridge W S) (E : Finset W)
    (h : List α) :
    ∑ a, rho X L b E (h ++ [a]) + ended X L b E h = rho X L b E h := by
  simp only [rho, ended]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, ← mul_add, Finset.sum_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => sum_ite_append_singleton_prefix h _ _

theorem rho_nonneg (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S} (hb : b.Nonneg) (E : Finset W)
    (h : List α) : 0 ≤ rho X L b E h :=
  Finset.sum_nonneg fun w _ => mul_nonneg (hp w) <| Finset.sum_nonneg fun t _ => by
    split_ifs
    exacts [hb w t, le_rfl]

theorem ended_nonneg (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S} (hb : b.Nonneg) (E : Finset W)
    (h : List α) : 0 ≤ ended X L b E h :=
  Finset.sum_nonneg fun w _ => mul_nonneg (hp w) <| Finset.sum_nonneg fun t _ => by
    split_ifs
    exacts [hb w t, le_rfl]

/-- **The stream weight of a problem is a semimeasure**, for a nonnegative bridge whose total
weight is at most one. -/
theorem isSemimeasure_rho [Fintype α] (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S}
    (hb : b.Nonneg) (E : Finset W) (h1 : rho X L b E [] ≤ 1) :
    IsSemimeasure (rho X L b E) where
  nonneg := rho_nonneg X L hp hb E
  nil_le_one := h1
  sum_append_singleton_le h := by
    have := sum_rho_append_singleton_add_ended X L b E h
    have := ended_nonneg X L hp hb E h
    linarith

/-- The observation `a` is **certain** after `h`: every thread through `h` makes it next. -/
def Certain (h : List α) (a : α) : Prop :=
  ∀ w, ∀ t ∈ threads X L w, h <+: stream X L w t → h ++ [a] <+: stream X L w t

/-- An observation that every thread through `h` makes next carries all the weight of `h`. -/
theorem rho_append_singleton_of_certain (b : Bridge W S) (E : Finset W) {h : List α} {a : α}
    (hc : ∀ w ∈ E, ∀ t ∈ threads X L w, h <+: stream X L w t → h ++ [a] <+: stream X L w t) :
    rho X L b E (h ++ [a]) = rho X L b E h := by
  unfold rho
  refine Finset.sum_congr rfl fun w hw => ?_
  congr 1
  refine Finset.sum_congr rfl fun t ht => if_congr ⟨fun h' => ?_, hc w hw t ht⟩ rfl rfl
  exact (List.prefix_append h [a]).trans h'

/-- **Certain observations move no credence.** If every thread through `h` observes `a` next,
the credence in every world event is the same before and after. -/
theorem cred_append_singleton_of_certain [Fintype W] (b : Bridge W S) (E : Finset W)
    {h : List α} {a : α} (hc : Certain X L h a) :
    cred X L b E (h ++ [a]) = cred X L b E h := by
  unfold cred
  rw [rho_append_singleton_of_certain X L b E fun w _ => hc w,
    rho_append_singleton_of_certain X L b univ fun w _ => hc w]

end Rho

/-! ## Bridges that may halt

`rho` and `cred` read a bridge on the threads (leaves) only: they are the weights of bridges
that are **sure to continue** to the end of a life. A program may also follow a stage and then
stop (Armstrong §2.4, option 1: "follow Sunday's Beauty to a slot, halt if it is empty"). That
is weight on a stage that is not a leaf. `rhoAll` and `credAll` read the bridge on every
stage. -/

section Halting

variable [DecidableEq S] [DecidableEq α]

/-- The weight of the streams beginning with `h` when the bridge may stop at any stage:
`b.sel w s` is the weight of "output the stream of stage `s`, then end". -/
def rhoAll (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ s ∈ X.stages w, if h <+: stream X L w s then b.sel w s else 0

/-- The credence in `E` given `h` of a bridge that may stop at any stage. -/
def credAll [Fintype W] (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  rhoAll X L b E h / rhoAll X L b univ h

/-- The bridge never stops before the end of a life: no weight off the threads. -/
def Bridge.LeafOnly (b : Bridge W S) : Prop :=
  ∀ w, ∀ s ∈ X.stages w, s ∉ threads X L w → b.sel w s = 0

/-- The observation `a` is certain after `h` **for the bridge `b`**: none of its weight ends at
`h` and none goes to another symbol. -/
def CertainFor (b : Bridge W S) (h : List α) (a : α) : Prop :=
  ∀ w, ∀ s ∈ X.stages w, b.sel w s ≠ 0 → h <+: stream X L w s → h ++ [a] <+: stream X L w s

/-- For a leaf-only bridge `rhoAll` is `rho`. -/
theorem rhoAll_eq_rho {b : Bridge W S} (hb : b.LeafOnly X L) (E : Finset W) (h : List α) :
    rhoAll X L b E h = rho X L b E h := by
  unfold rhoAll rho
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine (Finset.sum_subset (by unfold threads Lineage.leaves; exact Finset.filter_subset _ _)
    fun s hs hn => ?_).symm
  simp only [hb w s hs hn, ite_self]

theorem credAll_eq_cred [Fintype W] {b : Bridge W S} (hb : b.LeafOnly X L) (E : Finset W)
    (h : List α) : credAll X L b E h = cred X L b E h := by
  rw [credAll, cred, rhoAll_eq_rho X L hb, rhoAll_eq_rho X L hb]

omit [DecidableEq α] in
/-- What is certain in the experiment is certain for every leaf-only bridge. -/
theorem certainFor_of_leafOnly {b : Bridge W S} (hb : b.LeafOnly X L) {h : List α} {a : α}
    (hc : Certain X L h a) : CertainFor X L b h a :=
  fun w s hs h0 hp => hc w s (by_contra fun hn => h0 (hb w s hs hn)) hp

omit [DecidableEq S] in
theorem rhoAll_append_singleton_of_certainFor {b : Bridge W S} (E : Finset W) {h : List α}
    {a : α} (hc : CertainFor X L b h a) : rhoAll X L b E (h ++ [a]) = rhoAll X L b E h := by
  unfold rhoAll
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases h0 : b.sel w s = 0
  · simp only [h0, ite_self]
  · exact if_congr ⟨fun h' => (List.prefix_append h [a]).trans h', hc w s hs h0⟩ rfl rfl

omit [DecidableEq S] in
/-- **An observation that is certain for the bridge moves none of its credences.** This is the
general form of `cred_append_singleton_of_certain`; the hypothesis is about the bridge, and a
bridge that may halt before the observation does not satisfy it. -/
theorem credAll_append_singleton_of_certainFor [Fintype W] {b : Bridge W S} (E : Finset W)
    {h : List α} {a : α} (hc : CertainFor X L b h a) :
    credAll X L b E (h ++ [a]) = credAll X L b E h := by
  rw [credAll, credAll, rhoAll_append_singleton_of_certainFor X L E hc,
    rhoAll_append_singleton_of_certainFor X L univ hc]

end Halting

/-! ## Stage-centred rules -/

section Centred

variable [DecidableEq α]

/-- The number of stages on the `L`-chain of `t` that remember exactly `h`. -/
def occurrences (w : W) (t : S) (h : List α) : ℕ :=
  ((L w).chain t).countP fun s => X.recall w s = h

/-- How a thread is weighed by the evidence "I remember `h`". -/
inductive Centring
  /-- Weigh the thread fully if some stage of it remembers `h`. -/
  | exist
  /-- Weigh the thread once for every stage of it that remembers `h`. -/
  | count
  deriving DecidableEq

/-- The factor a centring rule gives a thread with `n` stages remembering the evidence. -/
def Centring.weight : Centring → ℕ → ℚ
  | .exist, n => if 0 < n then 1 else 0
  | .count, n => n

/-- The weight of "I remember `h`" in the worlds of `E`: threads of `L`, located by the
centring rule `κ`. -/
def rhoC [DecidableEq S] (κ : Centring) (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, b.sel w t * κ.weight (occurrences X L w t h)

/-- The credence in `E` of a stage that remembers `h`, under the centring rule `κ`. -/
def credC [DecidableEq S] [Fintype W] (κ : Centring) (b : Bridge W S) (E : Finset W)
    (h : List α) : ℚ :=
  rhoC X L κ b E h / rhoC X L κ b univ h

/-- **In the memory lineage a recall occurs at most once on a thread**, and it does exactly
when it is a nonempty prefix of the thread's stream. -/
theorem occurrences_memory (w : W) (t : S) (h : List α) :
    occurrences X X.memory w t h = if h ≠ [] ∧ h <+: stream X X.memory w t then 1 else 0 := by
  induction hn : (X.memory w).rank t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases hp : (X.memory w).parent t with
    | none =>
      have hs : stream X X.memory w t = [X.obs w t] := stream_of_parent_eq_none X _ hp
      rw [occurrences, (X.memory w).chain_of_parent_eq_none hp, hs]
      simp only [List.countP_cons, List.countP_nil, zero_add, Experiment.recall, hs,
        decide_eq_true_eq]
      by_cases he : [X.obs w t] = h
      · subst he; simp
      · have hn : ¬ (h ≠ [] ∧ h <+: [X.obs w t]) := by
          rintro ⟨h0, h1⟩
          cases h with
          | nil => exact h0 rfl
          | cons y ys =>
            obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.1 h1
            exact he (by rw [List.prefix_nil.1 h2])
        simp only [he, hn, ↓reduceIte]
    | some p =>
      have hs : stream X X.memory w t = stream X X.memory w p ++ [X.obs w t] :=
        stream_of_parent_eq_some X _ hp
      have hlt := (X.memory w).rank_lt t p hp
      have ihp := ih _ (hn ▸ hlt) p rfl
      rw [occurrences] at ihp ⊢
      rw [(X.memory w).chain_of_parent_eq_some hp, List.countP_append, ihp, hs]
      simp only [List.countP_cons, List.countP_nil, zero_add, Experiment.recall, hs,
        decide_eq_true_eq]
      by_cases he : stream X X.memory w p ++ [X.obs w t] = h
      · subst he
        have hnp : ¬ stream X X.memory w p ++ [X.obs w t] <+: stream X X.memory w p :=
          fun hpre => by simpa using hpre.length_le
        simp [hnp]
      · simp only [he, ↓reduceIte, add_zero]
        refine if_congr ?_ rfl rfl
        rw [List.prefix_concat_iff]
        constructor
        · exact fun ⟨h0, h1⟩ => ⟨h0, Or.inr h1⟩
        · rintro ⟨h0, h1 | h1⟩
          · exact absurd h1.symm he
          · exact ⟨h0, h1⟩

/-- **In the memory lineage every centring rule is the stream weight.** Locating evidence on a
thread is a choice only for lineages along which memories do not accumulate. -/
theorem rhoC_memory [DecidableEq S] (κ : Centring) (b : Bridge W S) (E : Finset W)
    {h : List α} (hh : h ≠ []) :
    rhoC X X.memory κ b E h = rho X X.memory b E h := by
  unfold rhoC rho
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [occurrences_memory]
  by_cases hp : h <+: stream X X.memory w t <;> cases κ <;> simp [hp, hh, Centring.weight]

/-! ## SIA over stages -/

/-- The number of stages of world `w` that remember exactly `h`. -/
def stageCount [DecidableEq S] (w : W) (h : List α) : ℕ :=
  ((X.stages w).filter fun s => X.recall w s = h).card

/-- SIA applied to stages (Armstrong's reading of SIA in the SOA post, §1.1): the renormalised
expected number of stages that remember `h`. It is a function of the history but is not
obtained from weights on streams. -/
def sia [DecidableEq S] [Fintype W] (E : Finset W) (h : List α) : ℚ :=
  (∑ w ∈ E, X.prior w * stageCount X w h) / ∑ w, X.prior w * stageCount X w h

end Centred

end SOA.Problems
