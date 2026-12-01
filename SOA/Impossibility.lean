import SOA.Duplication

/-!
# Armstrong's anthropic impossibility theorem

S. Armstrong, *Simplifying the anthropic impossibility result* (LessWrong, 2026-08-08,
`source/armstrong/mi5YYtsdbioHEYxiY.md`), with the claims of his series it rests on: *I.
Anthropic reasoning without duplicates is just standard Bayesian updating*
(`wYgZnEQicfCGuEEC7.md`), *II. Anthropic reasoning with duplication is not consistent with the
usual probability properties* (`GR3TqJebMsiLQBqjv.md`), and the SOA post's §2.2.1
(`source/post.md`). Post III (infinite worlds, D-SIA) belongs to the infinite-worlds lane.

## The framework

* `Setup W O α`: deterministic worlds with a positive prior; the agents of each world with
  their complete histories (`life`); and `count w h`, the number of agent-stages with history
  `h`. These differ exactly when there is duplication. `Setup.ofSplit` builds a setup with one
  agent until depth `d` and one agent per life afterwards; `Setup.ofLives` one with no
  duplication.
* `Setup.NonAnthropic h`: every world has at most one agent with history `h` (Armstrong's
  definition). `Setup.bayes`: Simple Bayes, `P(E | h) ∝ ∑_{w ∈ E} P(h | w) p(w)`.
  `Setup.sia`: SIA, weighing by `count`. `Setup.IsPartitionOn E F`: `F` is mutually exclusive and
  exhaustive on the worlds `E`.
* `Theory W α`: Armstrong's `Q`, with `Q E h` the probability that the world is in `E` and that
  I have history `h`; `Q(A | B) := Q(A, B)/Q(B)`.
* The desiderata: `SimpleBayes` (1), `Regular` (2), `TotalProbability` (3); `Desiderata` is all
  three.

## Main results

* `sum_occurs_mul_multiplier_eq_one`: the general obstruction. Simple Bayes and total
  probability force the multipliers `Q(f)/P(f)` of a partition of non-anthropic histories to
  sum to `1` over the members present in each world.
* `DSB.no_desiderata`: **Armstrong's impossibility theorem** for Duplicate Sleeping Beauty.
  `DSB.forced`: Simple Bayes and total probability alone force `Q(h₁) = 1`, `Q(h₂) = 0`.
  `DSB.monday_values`: post II's martingale values. Each pair of desiderata is satisfiable:
  `DSB.outsider_pair`, `DSB.roomA_pair`, and the SOA theories below.
* **SOA**: `DSB.soaTheory b` is SOA's joint for a bridge `b`, equal to `Duplication.cellPost`
  and `Duplication.preLabelPost` (`DSB.soaTheory_life`, `DSB.soaTheory_h₀`). For every admissible
  bridge, including every description-length mixture (`DSB.admissible_mix`), it is regular and
  satisfies total probability, so it violates Simple Bayes (`DSB.not_simpleBayes_soaTheory`).
  Census (SSA) violates it on Tuesday (`DSB.census_tuesday`: `2/3` vs `1/2`) and keeps it on
  Sunday (`DSB.census_sunday`); the slot bridge, which is Armstrong's "SIA over full future
  histories", violates it on Sunday (`DSB.slot_sunday`: `1/3`).
* **SIA**: `Setup.sia_eq_bayes`: SIA is Simple Bayes on non-anthropic histories (post I's
  equivalence). `DSB.no_theory_with_sia_conditionals`: no theory with total probability has
  SIA's conditionals on Sunday and Monday (`1/2` and `1/3`). `chosen_sia_strictAnti`: in
  chosen world-size Sleeping Beauty the Monday SIA credence in heads is `1/(n+2)`.
* **Post I**: `Setup.desiderata_siaStream`: without duplication the SIA stream theory satisfies
  all three desiderata, and `Setup.siaStream_cond`: its conditionals are SIA's.
  `desiderata_birth`: replacing the duplicate by a newly created agent removes the
  impossibility.
* **Duplication as such is not the obstruction**: `Setup.desiderata_census_ofSplit`: when every
  world splits into the same number of agents, the census theory satisfies all three desiderata
  (`desiderata_symmetric` is a genuine duplication, `symmetric_duplicates`).
  `desiderata_inert`: Armstrong's inert-duplicate variant escapes too, but
  `inert_constraint`/`inert_not_three_quarters`: his footnote's `Q(h₁) = 3/4, Q(h₂) = 1/4` is not
  consistent with the desiderata; the census values are `1/2, 1/4` (`inert_census_values`).

## Where the source is wrong or under-specified

* Post II's tl;dr ("no reasonable probability theory can stay consistent across a duplication
  event") is false in general: `desiderata_symmetric`. The impossibility needs world-dependent
  branching (`sum_occurs_mul_multiplier_eq_one`).
* The inert-duplicate footnote's `3/4, 1/4` contradicts its own "Q(h₁) + Q(h₂) < 1" and the
  desiderata (`inert_not_three_quarters`).
* Post II's chosen world-size example says a billion copies make the Monday probability of
  *heads* `10⁹/(10⁹ + 1)`; it is tails (`chosen_sia_billion`).
* "`h₀` is fully exhaustive" and "the problem description imposes `Q(w_H, h₂) = 0`" are not
  separate axioms here: the first is total probability for the partition `{h₀}`, the second
  follows from Simple Bayes once `Q(h₂) ≠ 0`.
-/

namespace SOA.Impossibility

open Finset

/-! ## Setups, theories and the three desiderata -/

/-- A deterministic anthropic setup. Worlds `W` with a positive prior; in world `w` the agents
`present w` live to the end of the experiment, agent `o` with complete history `life w o`; and
`count w h` is the number of agent-stages in `w` whose history (so far) is exactly `h`.

`count` is separate data because duplication makes it so: in the tails world of Duplicate
Sleeping Beauty there are two complete lives, but only one agent on Sunday. -/
structure Setup (W O α : Type*) [Fintype W] where
  /-- The prior over worlds. -/
  prior : W → ℝ
  /-- Every world is possible (Armstrong: otherwise remove it). -/
  prior_pos : ∀ w, 0 < prior w
  /-- The prior is a probability. -/
  sum_prior : ∑ w, prior w = 1
  /-- The agents whose lives make up world `w`. -/
  present : W → Finset O
  /-- The complete history of agent `o` in world `w`. -/
  life : W → O → List α
  /-- The number of agent-stages in `w` with history exactly `h`. -/
  count : W → List α → ℕ

namespace Setup

variable {W O α : Type*} [Fintype W] (S : Setup W O α)

/-- `count` agrees with the lives: some agent-stage has history `h` iff some life passes
through `h`. -/
def Coherent : Prop :=
  ∀ w h, 0 < S.count w h ↔ ∃ o ∈ S.present w, h <+: S.life w o

/-- Armstrong's non-anthropic situation: in every world at most one agent has history `h`. -/
def NonAnthropic (h : List α) : Prop :=
  ∀ w, S.count w h ≤ 1

/-- Some world contains an agent with history `h`. -/
def Possible (h : List α) : Prop :=
  ∃ w, 0 < S.count w h

/-- `P(h | w)` for a deterministic world: `1` if an agent with history `h` exists, else `0`. -/
def occurs (w : W) (h : List α) : ℝ :=
  if 0 < S.count w h then 1 else 0

/-- `∑_w P(h | w) p(w)`, the normaliser of the Bayes update on `h`. -/
def evidence (h : List α) : ℝ :=
  ∑ w, S.prior w * S.occurs w h

/-- The Simple Bayes posterior `P(E | h) = ∑_{w ∈ E} P(h | w) p(w) / ∑_w P(h | w) p(w)`. -/
noncomputable def bayes (E : Finset W) (h : List α) : ℝ :=
  (∑ w ∈ E, S.prior w * S.occurs w h) / S.evidence h

/-- SIA: weight each world by the number of agent-stages with history `h`. -/
noncomputable def sia (E : Finset W) (h : List α) : ℝ :=
  (∑ w ∈ E, S.prior w * S.count w h) / ∑ w, S.prior w * S.count w h

/-- `F` is a family of mutually exclusive histories (none is a prefix of another) that is
exhaustive on the worlds `E`: every complete life in a world of `E` passes through a member.
Armstrong: "every history ends with Sleeping Beauty observing her room" (exhaustive), "every
Sleeping Beauty will only observe her own room" (exclusive). -/
def IsPartitionOn (E : Finset W) (F : Finset (List α)) : Prop :=
  (∀ f ∈ F, ∀ g ∈ F, f <+: g → f = g) ∧ ∀ w ∈ E, ∀ o ∈ S.present w, ∃ f ∈ F, f <+: S.life w o

/-- No duplication: the agent-stages with history `h` are exactly the lives through `h`. -/
def NoDuplication [DecidableEq α] : Prop :=
  ∀ w h, S.count w h = ((S.present w).filter fun o => h <+: S.life w o).card

variable {S}

theorem IsPartitionOn.mono {E E' : Finset W} {F : Finset (List α)} (hF : S.IsPartitionOn E F)
    (hE : E' ⊆ E) : S.IsPartitionOn E' F :=
  ⟨hF.1, fun w hw => hF.2 w (hE hw)⟩

theorem occurs_nonneg (w : W) (h : List α) : 0 ≤ S.occurs w h := by
  unfold occurs; split_ifs <;> norm_num

theorem evidence_pos {h : List α} (hp : S.Possible h) : 0 < S.evidence h := by
  obtain ⟨w, hw⟩ := hp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun w => S.prior w * S.occurs w h)
    (fun w _ => mul_nonneg (S.prior_pos w).le (occurs_nonneg w h)) (Finset.mem_univ w))
  simp [occurs, hw, S.prior_pos w]

/-- On a non-anthropic history the count is the occurrence indicator. -/
theorem count_eq_occurs {h : List α} (hna : S.NonAnthropic h) (w : W) :
    (S.count w h : ℝ) = S.occurs w h := by
  have := hna w
  unfold occurs
  rcases Nat.lt_or_ge 0 (S.count w h) with hc | hc
  · rw [ite_eq_left hc]; exact_mod_cast le_antisymm this hc
  · rw [ite_eq_right (by omega)]; exact_mod_cast Nat.le_zero.mp hc

/-- **Post I, the one-line equivalence: in a non-anthropic situation SIA is Simple Bayes.** -/
theorem sia_eq_bayes {h : List α} (hna : S.NonAnthropic h) (E : Finset W) :
    S.sia E h = S.bayes E h := by
  simp only [sia, bayes, evidence, count_eq_occurs hna]

end Setup

/-- An anthropic probability theory: `Q E h` is the probability that the world lies in `E` and
that *I* have (at some time) the history `h`. `Q h := Q univ h`, `Q E := Q E []`, and
`Q(A | B) := Q(A, B) / Q(B)`, as in Armstrong. -/
abbrev Theory (W α : Type*) := Finset W → List α → ℝ

variable {W O α : Type*} [Fintype W]

/-- **Desideratum 1, Simple Bayes**: on a possible non-anthropic history `h`,
`Q(E | h) = P(E | h)`. Written as `Q(E, h) = P(E | h) · Q(h)`, which is the same statement when
`Q(h) ≠ 0` (`simpleBayesAt_iff`) and avoids reading `0 / 0 = 0` as a constraint when
`Q(h) = 0`; whether `Q(h) = 0` is allowed is desideratum 2's business. -/
def SimpleBayes (S : Setup W O α) (Q : Theory W α) : Prop :=
  ∀ h, S.NonAnthropic h → S.Possible h → ∀ E, Q E h = S.bayes E h * Q univ h

/-- **Desideratum 2, regularity**: `Q(A) = 0` only if `A` is impossible. -/
def Regular (S : Setup W O α) (Q : Theory W α) : Prop :=
  ∀ E h, (∃ w ∈ E, 0 < S.count w h) → Q E h ≠ 0

/-- **Desideratum 3, the law of total probability** for mutually exclusive and exhaustive
alternatives: worlds (`Q(A) + Q(B) = 1` and `Q(A, C) + Q(B, C) = Q(C)` for disjoint world
events) and histories (`∑_{f ∈ F} Q(E, f) = Q(E)` for a family `F` exclusive and exhaustive on
`E`). With `E = univ` the latter gives `∑_{f ∈ F} Q(f) = 1`. -/
def TotalProbability [DecidableEq W] (S : Setup W O α) (Q : Theory W α) : Prop :=
  Q univ [] = 1 ∧ (∀ E F h, Disjoint E F → Q (E ∪ F) h = Q E h + Q F h) ∧
    ∀ E F, S.IsPartitionOn E F → ∑ f ∈ F, Q E f = Q E []

/-- Armstrong's three conditions together. -/
def Desiderata [DecidableEq W] (S : Setup W O α) (Q : Theory W α) : Prop :=
  SimpleBayes S Q ∧ Regular S Q ∧ TotalProbability S Q

theorem simpleBayesAt_iff {S : Setup W O α} {Q : Theory W α} {h : List α} {E : Finset W}
    (hQ : Q univ h ≠ 0) : Q E h = S.bayes E h * Q univ h ↔ Q E h / Q univ h = S.bayes E h := by
  rw [div_eq_iff hQ]

/-! ## The general obstruction -/

section Obstruction

variable {S : Setup W O α} {Q : Theory W α}

theorem bayes_singleton_of_count_eq_one {g : List α} (hg : ∀ w, S.count w g = 1) (w : W) :
    S.bayes {w} g = S.prior w := by
  have hocc : ∀ w, S.occurs w g = 1 := fun w => by simp [Setup.occurs, hg w]
  simp [Setup.bayes, Setup.evidence, hocc, S.sum_prior]

/-- **The obstruction behind the impossibility theorem.** Let `g` be a history every world
has exactly one agent with, through which every life passes (Sunday), and `F` a family of
possible, non-anthropic histories, exclusive and exhaustive (the room labels). If `Q` satisfies
Simple Bayes and the law of total probability, then the *anthropic multipliers*
`x f = Q(f) / P(f)` solve, in every world `w`, the linear equation
`∑_{f ∈ F, f occurs in w} x f = 1`.

Without duplication every world contains exactly one `f`, and `x = 1` solves the system. With
duplication a world containing two of the `f` forces a relation between their multipliers. -/
theorem sum_occurs_mul_multiplier_eq_one [DecidableEq W] (hSB : SimpleBayes S Q)
    (hTP : TotalProbability S Q)
    {g : List α} (hg : ∀ w, S.count w g = 1) (hgF : S.IsPartitionOn univ {g})
    {F : Finset (List α)} (hF : S.IsPartitionOn univ F) (hFna : ∀ f ∈ F, S.NonAnthropic f)
    (hFp : ∀ f ∈ F, S.Possible f) (w : W) :
    ∑ f ∈ F, S.occurs w f * (Q univ f / S.evidence f) = 1 := by
  obtain ⟨hQ1, -, hLTP⟩ := hTP
  have hgna : S.NonAnthropic g := fun w => (hg w).le
  have hgp : S.Possible g := ⟨w, by rw [hg w]; exact one_pos⟩
  -- `Q(g) = 1` and `Q({w}) = Q({w}, g) = p(w)`.
  have hQg : Q univ g = 1 := by
    have := hLTP univ {g} hgF; rwa [sum_singleton, hQ1] at this
  have hQw : Q {w} [] = S.prior w := by
    have := hLTP {w} {g} (hgF.mono (subset_univ _))
    rw [sum_singleton] at this
    rw [← this, hSB g hgna hgp, hQg, mul_one, bayes_singleton_of_count_eq_one hg]
  -- `Q({w}) = ∑_f Q({w}, f) = ∑_f P({w} | f) Q(f)`.
  have hsum := hLTP {w} F (hF.mono (subset_univ _))
  rw [hQw] at hsum
  have key : ∑ f ∈ F, Q {w} f = S.prior w * ∑ f ∈ F, S.occurs w f * (Q univ f / S.evidence f) := by
    rw [mul_sum]
    refine sum_congr rfl fun f hf => ?_
    rw [hSB f (hFna f hf) (hFp f hf), Setup.bayes, sum_singleton]
    ring
  rw [key] at hsum
  have hp := (S.prior_pos w).ne'
  calc _ = S.prior w * (∑ f ∈ F, S.occurs w f * (Q univ f / S.evidence f)) / S.prior w := by
          field_simp
    _ = 1 := by rw [hsum, div_self hp]

end Obstruction

/-! ## Stream theories: a weight on each complete life

SOA is of this kind: its joint `General.joint` weighs (world, observer) pairs and an observer's
stream begins with `h` iff her life passes through `h`. -/

namespace Setup

variable [DecidableEq α] {S : Setup W O α}

/-- The weight `a` puts on the lives of world `w` that pass through `h`. -/
def through (S : Setup W O α) (a : W → O → ℝ) (w : W) (h : List α) : ℝ :=
  ∑ o ∈ S.present w, if h <+: S.life w o then a w o else 0

/-- The theory that weighs each complete life `(w, o)` by `a w o`: `Q(E, h)` is the normalised
weight of the lives in `E`-worlds that pass through `h`. -/
noncomputable def streamTheory (S : Setup W O α) (a : W → O → ℝ) : Theory W α :=
  fun E h => (∑ w ∈ E, S.through a w h) / ∑ w, S.through a w []

theorem through_nil (a : W → O → ℝ) (w : W) : S.through a w [] = ∑ o ∈ S.present w, a w o := by
  simp [through]

/-- A life passes through exactly one member of a partition. -/
theorem sum_ite_prefix_of_isPartitionOn {E : Finset W} {F : Finset (List α)}
    (hF : S.IsPartitionOn E F) {w : W} (hw : w ∈ E) {o : O} (ho : o ∈ S.present w) (x : ℝ) :
    ∑ f ∈ F, (if f <+: S.life w o then x else 0) = x := by
  obtain ⟨f₀, hf₀, hpre⟩ := hF.2 w hw o ho
  rw [sum_eq_single_of_mem f₀ hf₀ fun g hg hne => ?_, ite_eq_left hpre]
  refine ite_eq_right fun hg' => ?_
  rcases List.prefix_or_prefix_of_prefix hg' hpre with h | h
  · exact hne (hF.1 g hg f₀ hf₀ h)
  · exact hne (hF.1 f₀ hf₀ g hg h).symm

theorem sum_through_of_isPartitionOn {E : Finset W} {F : Finset (List α)}
    (hF : S.IsPartitionOn E F) (a : W → O → ℝ) {w : W} (hw : w ∈ E) :
    ∑ f ∈ F, S.through a w f = S.through a w [] := by
  rw [through_nil]
  simp only [through]
  rw [sum_comm]
  exact sum_congr rfl fun o ho => sum_ite_prefix_of_isPartitionOn hF hw ho _

/-- **Every stream theory satisfies the law of total probability.** -/
theorem totalProbability_streamTheory [DecidableEq W] (a : W → O → ℝ)
    (hZ : ∑ w, S.through a w [] ≠ 0) :
    TotalProbability S (S.streamTheory a) := by
  refine ⟨div_self hZ, fun E F h hEF => ?_, fun E F hF => ?_⟩
  · simp only [streamTheory, sum_union hEF, add_div]
  · simp only [streamTheory, ← sum_div]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun w hw => sum_through_of_isPartitionOn hF a hw

theorem through_pos {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o) (hS : S.Coherent)
    {w : W} {h : List α} (hc : 0 < S.count w h) : 0 < S.through a w h := by
  obtain ⟨o, ho, hpre⟩ := (hS w h).1 hc
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun o => if h <+: S.life w o then a w o else 0)
    (fun o' ho' => by split_ifs <;> [exact (ha w o' ho').le; exact le_rfl]) ho)
  simp [hpre, ha w o ho]

theorem through_nonneg {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o) (w : W)
    (h : List α) : 0 ≤ S.through a w h :=
  sum_nonneg fun o ho => by split_ifs <;> [exact (ha w o ho).le; exact le_rfl]

/-- **A stream theory with positive weights is regular.** -/
theorem regular_streamTheory {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hS : S.Coherent) (hne : ∃ w, (S.present w).Nonempty) : Regular S (S.streamTheory a) := by
  rintro E h ⟨w, hw, hc⟩
  obtain ⟨w₀, o₀, ho₀⟩ := hne
  have hZ : 0 < ∑ w, S.through a w [] :=
    lt_of_lt_of_le (through_pos ha hS ((hS w₀ []).2 ⟨o₀, ho₀, List.nil_prefix⟩))
      (single_le_sum (fun w _ => through_nonneg ha w []) (mem_univ w₀))
  refine (div_pos (lt_of_lt_of_le (through_pos ha hS hc)
    (single_le_sum (fun w _ => through_nonneg ha w h) hw)) hZ).ne'

/-- **Simple Bayes for a stream theory**: it suffices that on each possible non-anthropic `h`
the weight through `h` is proportional to `p(w) P(h | w)`, with one constant for all worlds. -/
theorem simpleBayes_streamTheory {a : W → O → ℝ}
    (hprop : ∀ h, S.NonAnthropic h → S.Possible h →
      ∃ κ, ∀ w, S.through a w h = κ * (S.prior w * S.occurs w h)) :
    SimpleBayes S (S.streamTheory a) := by
  intro h hna hp E
  obtain ⟨κ, hκ⟩ := hprop h hna hp
  have hev : ∑ w, S.prior w * S.occurs w h ≠ 0 := (evidence_pos hp).ne'
  simp only [streamTheory, hκ, ← mul_sum, bayes, evidence]
  field_simp

/-- A setup in which there is a single agent until her history has length `d`, after which
every complete life is its own agent: a duplication after `d` observations. -/
def ofSplit (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w) (sum_prior : ∑ w, prior w = 1)
    (present : W → Finset O) (life : W → O → List α) (d : ℕ) : Setup W O α where
  prior := prior
  prior_pos := prior_pos
  sum_prior := sum_prior
  present := present
  life := life
  count w h := if h.length ≤ d then (if ∃ o ∈ present w, h <+: life w o then 1 else 0)
    else ((present w).filter fun o => h <+: life w o).card

theorem coherent_ofSplit (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) (d : ℕ) :
    (ofSplit prior prior_pos sum_prior present life d).Coherent := by
  intro w h
  simp only [ofSplit]
  split_ifs with h₁ h₂
  · simpa using h₂
  · simpa using h₂
  · rw [card_pos, filter_nonempty_iff]

end Setup

/-! ## Duplicate Sleeping Beauty -/

/-- Observations: Sunday, waking, the room label, and (used only in the symmetric variant) a
reveal of the coin. -/
inductive Obs (R : Type) where
  /-- Sunday, before the duplication. -/
  | sunday
  /-- Waking on Monday. -/
  | awake
  /-- Being told the room on Tuesday. -/
  | room (r : R)
  /-- Being shown the coin. -/
  | reveal (c : Coin)
  deriving DecidableEq

namespace DSB

/-- Heads: room `A` only; tails: both rooms (`Duplication.occupants`). -/
abbrev occupants : Coin → Finset Side := Duplication.occupants

/-- The complete history of the copy in room `r`: Sunday, awake, room `r`. -/
def life (r : Side) : List (Obs Side) := [.sunday, .awake, .room r]

/-- Sunday's history `h₀`. -/
def h₀ : List (Obs Side) := [.sunday]

/-- Monday's history, shared by both copies on tails. -/
def monday : List (Obs Side) := [.sunday, .awake]

/-- **Duplicate Sleeping Beauty.** Fair coin; on heads she wakes in room `A`; on tails she is
duplicated after Sunday and a copy wakes in each room; on Tuesday each learns her room. -/
noncomputable def setup : Setup Coin Side (Obs Side) :=
  Setup.ofSplit (W := Coin) (O := Side) (α := Obs Side) (fun _ => 1 / 2) (fun _ => by norm_num)
    (by rw [Coin.sum_eq]; norm_num)
    occupants (fun _ r => life r) 1

theorem coherent : setup.Coherent := Setup.coherent_ofSplit (α := Obs Side) _ _ _ _ _ _

theorem prior_eq (c : Coin) : setup.prior c = 1 / 2 := rfl

@[simp] theorem life_eq (c : Coin) (r : Side) : setup.life c r = life r := rfl

@[simp] theorem present_eq (c : Coin) : setup.present c = occupants c := rfl

@[simp] theorem occupants_H : occupants .H = {.A} := rfl

@[simp] theorem occupants_T : occupants .T = univ := rfl

theorem life_prefix_life {r r' : Side} : life r <+: life r' ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem count_h₀ (c : Coin) : setup.count c h₀ = 1 := by
  cases c <;> decide

theorem count_nil (c : Coin) : setup.count c [] = 1 := by
  cases c <;> decide

theorem count_monday_H : setup.count .H monday = 1 := by decide
theorem count_monday_T : setup.count .T monday = 2 := by decide

theorem count_life (c : Coin) (r : Side) :
    setup.count c (life r) = if r ∈ occupants c then 1 else 0 := by
  cases c <;> cases r <;> decide

/-- The histories Armstrong marks as non-anthropic (green): Sunday and both Tuesday labels. -/
theorem nonAnthropic_h₀ : setup.NonAnthropic h₀ := fun c => (count_h₀ c).le

theorem nonAnthropic_life (r : Side) : setup.NonAnthropic (life r) := fun c => by
  rw [count_life]; split_ifs <;> norm_num

/-- Monday is anthropic: two indistinguishable copies on tails. -/
theorem not_nonAnthropic_monday : ¬ setup.NonAnthropic monday := fun h => by
  have := h .T; rw [count_monday_T] at this; omega

theorem possible_life (r : Side) : setup.Possible (life r) :=
  ⟨.T, by rw [count_life]; simp [occupants]⟩

/-- Every possible history is a prefix of a life. -/
theorem possible_iff {h : List (Obs Side)} :
    setup.Possible h ↔ h = [] ∨ h = h₀ ∨ h = monday ∨ h = life .A ∨ h = life .B := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨r, -, hr⟩ := (coherent c h).1 hc
    rw [← List.mem_inits] at hr
    rw [life_eq] at hr
    cases r <;> simp [life] at hr <;> simp only [h₀, monday, life] <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.H, by rw [count_nil]; omega⟩
    · exact ⟨.H, by rw [count_h₀]; omega⟩
    · exact ⟨.H, by rw [count_monday_H]; omega⟩
    · exact possible_life _
    · exact possible_life _

theorem isPartitionOn_h₀ (E : Finset Coin) : setup.IsPartitionOn E {h₀} := by
  refine ⟨by simp, fun c _ r _ => ⟨h₀, mem_singleton_self _, ?_⟩⟩
  rw [life_eq]; cases r <;> decide

theorem isPartitionOn_monday (E : Finset Coin) : setup.IsPartitionOn E {monday} := by
  refine ⟨by simp, fun c _ r _ => ⟨monday, mem_singleton_self _, ?_⟩⟩
  rw [life_eq]; cases r <;> decide

/-- The two room labels are mutually exclusive and exhaustive. -/
theorem isPartitionOn_rooms (E : Finset Coin) :
    setup.IsPartitionOn E {life .A, life .B} := by
  refine ⟨by decide, fun c _ r _ => ⟨life r, by cases r <;> simp, by rw [life_eq]⟩⟩

theorem occurs_life (c : Coin) (r : Side) :
    setup.occurs c (life r) = if r ∈ occupants c then 1 else 0 := by
  rw [Setup.occurs, count_life]; split_ifs <;> simp_all

theorem evidence_life_A : setup.evidence (life .A) = 1 := by
  simp [Setup.evidence, occurs_life, prior_eq, Coin.sum_eq, occupants]; norm_num

theorem evidence_life_B : setup.evidence (life .B) = 1 / 2 := by
  simp [Setup.evidence, occurs_life, prior_eq, Coin.sum_eq, occupants]

/-! ### The impossibility -/

/-- **What Simple Bayes and total probability force** (no regularity used): all of Tuesday's
probability goes to room `A`. Armstrong's `Q(h₁) + 2 Q(h₂) = 1 = Q(h₁) + Q(h₂)`. -/
theorem forced {Q : Theory Coin (Obs Side)} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) : Q univ (life .A) = 1 ∧ Q univ (life .B) = 0 := by
  have key := sum_occurs_mul_multiplier_eq_one hSB hTP count_h₀ (isPartitionOn_h₀ univ)
    (isPartitionOn_rooms univ) (by simp [nonAnthropic_life])
    (by simp [possible_life])
  have hAB : life .A ≠ life .B := by decide
  have kH := key .H
  have kT := key .T
  simp only [sum_pair hAB, occurs_life, evidence_life_A, evidence_life_B] at kH kT
  simp at kH kT
  constructor
  · linarith
  · linarith

/-- **Armstrong's anthropic impossibility theorem** ("Simplifying the anthropic impossibility
result", 2026): in Duplicate Sleeping Beauty no anthropic probability `Q` satisfies Simple Bayes
in non-anthropic situations, regularity, and the law of total probability. -/
theorem no_desiderata : ¬ ∃ Q : Theory Coin (Obs Side), Desiderata setup Q := by
  rintro ⟨Q, hSB, hReg, hTP⟩
  exact hReg univ (life .B) ⟨.T, mem_univ _, by rw [count_life]; simp [occupants]⟩
    (forced hSB hTP).2

/-- Post II's intermediate values: Monday inherits Sunday's `1/2` (total probability over the
certain observation `awake`), and `Q(room A | awake) = 1`. -/
theorem monday_values {Q : Theory Coin (Obs Side)} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) :
    Q {.H} monday / Q univ monday = 1 / 2 ∧ Q univ (life .A) / Q univ monday = 1 := by
  obtain ⟨hQ1, hdis, hLTP⟩ := hTP
  have hm : ∀ E, Q E monday = Q E h₀ := fun E => by
    have a := hLTP E {monday} (isPartitionOn_monday E)
    have b := hLTP E {h₀} (isPartitionOn_h₀ E)
    rw [sum_singleton] at a b; rw [a, b]
  have hQ0 : Q univ h₀ = 1 := by
    rw [← hm, ← hQ1]; simpa using hLTP univ {monday} (isPartitionOn_monday univ)
  refine ⟨?_, ?_⟩
  · rw [hm, hm, hQ0, hSB h₀ nonAnthropic_h₀ ⟨.H, by rw [count_h₀]; omega⟩, hQ0]
    simp only [Setup.bayes, Setup.evidence, Setup.occurs, count_h₀, prior_eq, Coin.sum_eq,
      sum_singleton]
    norm_num
  · rw [hm, hQ0, (forced hSB ⟨hQ1, hdis, hLTP⟩).1]; simp

theorem card_coin : Fintype.card Coin = 2 := rfl

/-! ### Each pair of desiderata is satisfiable

So the theorem is not vacuous: dropping any one desideratum leaves a satisfiable pair. -/

/-- The outsider's probability (Armstrong's footnote): `P(an agent with history h exists, world
in E)`, unnormalised across histories. -/
def outsider {W O α : Type*} [Fintype W] [DecidableEq α] (S : Setup W O α) : Theory W α :=
  fun E h => ∑ w ∈ E, S.prior w * S.occurs w h

theorem simpleBayes_outsider {W O α : Type*} [Fintype W] [DecidableEq α] (S : Setup W O α) :
    SimpleBayes S (outsider S) := by
  intro h _ hp E
  have := (Setup.evidence_pos hp).ne'
  simp only [outsider, Setup.bayes, Setup.evidence] at this ⊢
  field_simp

theorem regular_outsider {W O α : Type*} [Fintype W] [DecidableEq α] (S : Setup W O α) :
    Regular S (outsider S) := by
  rintro E h ⟨w, hw, hc⟩
  refine (lt_of_lt_of_le ?_ (single_le_sum (f := fun w => S.prior w * S.occurs w h)
    (fun w _ => mul_nonneg (S.prior_pos w).le (Setup.occurs_nonneg w h)) hw)).ne'
  simp [Setup.occurs, hc, S.prior_pos w]

/-- **Simple Bayes + regularity, without total probability**: the outsider's probabilities
`P(h₁) = 1`, `P(h₂) = 1/2` (Armstrong's footnote) sum to `3/2`. -/
theorem outsider_pair :
    SimpleBayes setup (outsider setup) ∧ Regular setup (outsider setup) ∧
      outsider setup univ (life .A) + outsider setup univ (life .B) = 3 / 2 := by
  refine ⟨simpleBayes_outsider _, regular_outsider _, ?_⟩
  have h1 := evidence_life_A; have h2 := evidence_life_B
  simp only [Setup.evidence] at h1 h2
  simp only [outsider, h1, h2]; norm_num

theorem through_eq (a : Coin → Side → ℝ) (c : Coin) (h : List (Obs Side)) :
    setup.through a c h = ∑ r ∈ occupants c, if h <+: life r then a c r else 0 := rfl

/-- The theory that puts tails-Beauty in room `A` for sure. -/
noncomputable def roomA : Theory Coin (Obs Side) :=
  setup.streamTheory fun _ r => if r = .A then 1 / 2 else 0

theorem occurs_eq_one_of {c : Coin} {h : List (Obs Side)} (hc : 0 < setup.count c h) :
    setup.occurs c h = 1 := by simp [Setup.occurs, hc]

/-- **Simple Bayes + total probability, without regularity**: `roomA` satisfies both and gives
`Q(h₂) = 0` to a possible history. -/
theorem roomA_pair :
    SimpleBayes setup roomA ∧ TotalProbability setup roomA ∧ roomA univ (life .B) = 0 := by
  have hZ : ∑ c, setup.through (fun _ r => if r = .A then (1 / 2 : ℝ) else 0) c [] = 1 := by
    simp [through_eq, Coin.sum_eq]; norm_num
  refine ⟨Setup.simpleBayes_streamTheory fun h hna hp => ?_,
    Setup.totalProbability_streamTheory _ (by rw [hZ]; norm_num), ?_⟩
  · rcases possible_iff.1 hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_eq_one_of (by rw [count_nil]; omega), prior_eq]
      cases c <;> simp [through_eq]
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_eq_one_of (by rw [count_h₀]; omega), prior_eq]
      cases c <;> simp [through_eq, h₀, life]
    · exact absurd hna not_nonAnthropic_monday
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_life, prior_eq]
      cases c <;> simp [through_eq, life_prefix_life]
    · refine ⟨0, fun c => ?_⟩
      cases c <;> simp [through_eq, life_prefix_life]
  · simp [roomA, Setup.streamTheory, through_eq, Coin.sum_eq, life_prefix_life]

/-! ### Locating SOA: every bridge rejects Simple Bayes

SOA's joint over (world, observer) — `General.joint`, here before and after the label
`Duplication.cellPost` and `Duplication.preLabelPost` — is a stream theory on Duplicate
Sleeping Beauty: the program weight of the stream of the copy in room `r` in world `c` is
`p(c) · sel c r`. -/

open Duplication (census slot) in
/-- The stream theory of a bridge: life `(c, r)` has weight `p(c) · sel c r`. -/
noncomputable def soaTheory (b : General.Bridge Coin Side) : Theory Coin (Obs Side) :=
  setup.streamTheory fun c r => setup.prior c * (b.sel c r).toReal

/-- A bridge that outputs, with finite nonzero weight, the stream of each copy that exists,
and nobody else's. -/
def Admissible (b : General.Bridge Coin Side) : Prop :=
  (∀ c, ∀ r ∈ occupants c, b.sel c r ≠ 0 ∧ b.sel c r ≠ ⊤) ∧ ∀ c r, r ∉ occupants c → b.sel c r = 0

theorem admissible_census : Admissible Duplication.census := by
  refine ⟨fun c r hr => ?_, fun c r hr => ?_⟩
  · simp [Duplication.census, General.censusBridge, hr, Finset.ne_empty_of_mem hr]
  · simp [Duplication.census, General.censusBridge, hr]

theorem admissible_slot : Admissible Duplication.slot := by
  refine ⟨fun c r hr => ?_, fun c r hr => ?_⟩ <;>
    simp_all [Duplication.slot, General.addressBridge]

/-- A description-length mixture of admissible bridges (as in `P_L`) is admissible. -/
theorem admissible_mix {ι : Type*} [Fintype ι] (a : ι → ENNReal) (b : ι → General.Bridge Coin Side)
    (ha : ∀ i, a i ≠ ⊤) (hpos : ∃ i, a i ≠ 0) (hb : ∀ i, Admissible (b i)) :
    Admissible (General.mix a b) := by
  refine ⟨fun c r hr => ⟨?_, ?_⟩, fun c r hr => ?_⟩
  · obtain ⟨i, hi⟩ := hpos
    simp only [General.mix, ne_eq, sum_eq_zero_iff, mem_univ, true_implies, mul_eq_zero, not_forall,
      not_or]
    exact ⟨i, hi, ((hb i).1 c r hr).1⟩
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ha i) ((hb i).1 c r hr).2
  · simp [General.mix, (hb _).2 c r hr]

theorem soa_through_h₀ (b : General.Bridge Coin Side) (c : Coin) :
    setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c h₀ =
      setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c [] := by
  simp only [through_eq]
  refine sum_congr rfl fun r _ => ?_
  have : h₀ <+: life r := by cases r <;> decide
  simp [this]

/-- Integrals against the fair coin over a finite event are averages. -/
theorem lintegral_coe (g : Coin → ENNReal) (E : Finset Coin) :
    ∫⁻ c in (E : Set Coin), g c ∂Duplication.prior = ∑ c ∈ E, g c * 2⁻¹ := by
  rw [General.lintegral_restrict_fintype]
  simp only [Duplication.prior_singleton, Set.indicator_apply, Finset.mem_coe, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

theorem toReal_lintegral_coe (g : Coin → ENNReal) (hg : ∀ c, g c ≠ ⊤) (E : Finset Coin) :
    (∫⁻ c in (E : Set Coin), g c ∂Duplication.prior).toReal = ∑ c ∈ E, (g c).toReal * 2⁻¹ := by
  rw [lintegral_coe, ENNReal.toReal_sum fun c _ => ENNReal.mul_ne_top (hg c) (by simp)]
  simp [ENNReal.toReal_mul]

section Admissible

variable {b : General.Bridge Coin Side} (hb : Admissible b)
include hb

theorem soaWeight_pos : ∀ c, ∀ r ∈ setup.present c, 0 < setup.prior c * (b.sel c r).toReal :=
  fun c r hr => mul_pos (setup.prior_pos c) (ENNReal.toReal_pos (hb.1 c r hr).1 (hb.1 c r hr).2)

theorem soa_through_life (c : Coin) (r : Side) :
    setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c (life r) =
      setup.prior c * (b.sel c r).toReal := by
  simp only [through_eq, life_prefix_life]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hb.2 c r h]; simp

theorem soa_through_nil (c : Coin) :
    setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c [] =
      ∑ r, setup.prior c * (b.sel c r).toReal := by
  simp only [through_eq, List.nil_prefix, ite_true]
  refine sum_subset (subset_univ _) fun r _ hr => ?_
  rw [hb.2 c r hr]; simp

theorem sel_ne_top (c : Coin) (r : Side) : b.sel c r ≠ ⊤ := by
  by_cases h : r ∈ occupants c
  · exact (hb.1 c r h).2
  · rw [hb.2 c r h]; simp

theorem soaTheory_denominator :
    ∑ c, setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c [] =
      (∫⁻ c, ∑ r, b.sel c r ∂Duplication.prior).toReal := by
  rw [← MeasureTheory.Measure.restrict_univ (μ := Duplication.prior), ← Finset.coe_univ,
    toReal_lintegral_coe _ (fun c => ENNReal.sum_ne_top.2 fun r _ => sel_ne_top hb c r)]
  refine sum_congr rfl fun c _ => ?_
  rw [soa_through_nil hb, ENNReal.toReal_sum fun r _ => sel_ne_top hb c r, prior_eq, ← mul_sum]
  ring

/-- **SOA's joint after the label is the stream theory at Tuesday's histories**:
`Q(E, h_r) = cellPost E r`. -/
theorem soaTheory_life (E : Finset Coin) (r : Side) :
    soaTheory b E (life r) = (General.cellPost Duplication.prior b E r).toReal := by
  rw [soaTheory, Setup.streamTheory, soaTheory_denominator hb, General.cellPost,
    ENNReal.toReal_div, toReal_lintegral_coe _ (fun c => sel_ne_top hb c r)]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [soa_through_life hb, prior_eq]; ring

/-- **SOA's joint before the label is the stream theory at Sunday's history**:
`Q(E, h₀) = preLabelPost E`. -/
theorem soaTheory_h₀ (E : Finset Coin) :
    soaTheory b E h₀ = (General.preLabelPost Duplication.prior b E).toReal := by
  rw [soaTheory, Setup.streamTheory, soaTheory_denominator hb, General.preLabelPost,
    ENNReal.toReal_div,
    toReal_lintegral_coe _ (fun c => ENNReal.sum_ne_top.2 fun r _ => sel_ne_top hb c r)]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [soa_through_h₀, soa_through_nil hb, ENNReal.toReal_sum fun r _ => sel_ne_top hb c r,
    prior_eq, ← mul_sum]
  ring

theorem soaTheory_ne_zero :
    ∑ c, setup.through (fun c r => setup.prior c * (b.sel c r).toReal) c [] ≠ 0 := by
  refine (lt_of_lt_of_le (Setup.through_pos (soaWeight_pos hb) coherent (w := .H) ?_)
    (single_le_sum (fun c _ => Setup.through_nonneg (soaWeight_pos hb) c []) (mem_univ _))).ne'
  rw [count_nil]; omega

/-- **SOA satisfies total probability** (it is a semimeasure, normalised here). -/
theorem totalProbability_soaTheory : TotalProbability setup (soaTheory b) :=
  Setup.totalProbability_streamTheory _ (soaTheory_ne_zero hb)

/-- **SOA satisfies regularity** for any admissible bridge. -/
theorem regular_soaTheory : Regular setup (soaTheory b) :=
  Setup.regular_streamTheory (soaWeight_pos hb) coherent ⟨.H, by simp⟩

/-- **SOA rejects Simple Bayes, whatever the bridge** (Armstrong's SOA post, §2.2.1): every
admissible bridge, including every description-length mixture of bridges (`admissible_mix`),
violates Simple Bayes somewhere in Duplicate Sleeping Beauty. -/
theorem not_simpleBayes_soaTheory : ¬ SimpleBayes setup (soaTheory b) := fun h =>
  no_desiderata ⟨_, h, regular_soaTheory hb, totalProbability_soaTheory hb⟩

end Admissible

/-- **Census (SSA) breaks Simple Bayes on Tuesday**: after seeing room `A` it gives heads
`2/3`, where Simple Bayes gives `1/2`. -/
theorem census_tuesday :
    soaTheory Duplication.census {.H} (life .A) / soaTheory Duplication.census univ (life .A)
      = 2 / 3 ∧ setup.bayes {.H} (life .A) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [soaTheory_life admissible_census, soaTheory_life admissible_census, coe_singleton,
      coe_univ]
    change (General.cellPost _ _ Duplication.heads _).toReal /
      (General.labelProb _ _ _).toReal = _
    rw [Duplication.cellPost_census_heads_A, Duplication.labelProb_census_A]
    norm_num [ENNReal.toReal_div]
  · simp [Setup.bayes, evidence_life_A, occurs_life, prior_eq]

/-- **Census keeps Simple Bayes on Sunday**: `Q(H | h₀) = 1/2`. -/
theorem census_sunday :
    soaTheory Duplication.census {.H} h₀ / soaTheory Duplication.census univ h₀ = 1 / 2 := by
  rw [soaTheory_h₀ admissible_census, soaTheory_h₀ admissible_census, coe_singleton, coe_univ]
  change (General.preLabelPost _ _ Duplication.heads).toReal / _ = _
  rw [Duplication.preLabelPost_census_heads, General.preLabelPost,
    MeasureTheory.Measure.restrict_univ, ENNReal.div_self]
  · norm_num
  · rw [Duplication.lintegral_prior]; simp [Duplication.census, General.censusBridge,
      Side.card_eq]
  · rw [Duplication.lintegral_prior]; simp [Duplication.census, General.censusBridge,
      Side.card_eq, ENNReal.mul_eq_top]

/-- **The slot bridge (SIA over full future histories) breaks Simple Bayes on Sunday**: it
gives the untossed fair coin `1/3` heads. -/
theorem slot_sunday :
    soaTheory Duplication.slot {.H} h₀ / soaTheory Duplication.slot univ h₀ = 1 / 3 := by
  rw [soaTheory_h₀ admissible_slot, soaTheory_h₀ admissible_slot, coe_singleton, coe_univ]
  change (General.preLabelPost _ _ Duplication.heads).toReal / _ = _
  rw [Duplication.preLabelPost_slot_heads, General.preLabelPost,
    MeasureTheory.Measure.restrict_univ, ENNReal.div_self]
  · norm_num
  · rw [Duplication.lintegral_prior]; simp [Duplication.slot, General.addressBridge,
      Side.card_eq]
  · rw [Duplication.lintegral_prior]; simp [Duplication.slot, General.addressBridge,
      Side.card_eq, ENNReal.mul_eq_top]

/-! ### Standard SIA -/

theorem sia_h₀ : setup.sia {.H} h₀ = 1 / 2 := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_h₀, prior_eq]; norm_num

theorem sia_monday : setup.sia {.H} monday = 1 / 3 := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_monday_H, count_monday_T, prior_eq]
  norm_num

/-- **SIA breaks the martingale from Sunday to Monday** (post II; "SIA is inconsistent over
predicted observations", SOA post): waking is certain, so any theory with total probability has
the same conditional on Sunday and on Monday, but SIA's are `1/2` and `1/3`. No regularity is
needed. -/
theorem no_theory_with_sia_conditionals :
    ¬ ∃ Q : Theory Coin (Obs Side), TotalProbability setup Q ∧
      ∀ E, ∀ h ∈ [h₀, monday], Q E h = setup.sia E h * Q univ h := by
  rintro ⟨Q, ⟨hQ1, -, hLTP⟩, hsia⟩
  have hm : ∀ E, Q E monday = Q E h₀ := fun E => by
    have a := hLTP E {monday} (isPartitionOn_monday E)
    have b := hLTP E {h₀} (isPartitionOn_h₀ E)
    rw [sum_singleton] at a b; rw [a, b]
  have hQ0 : Q univ h₀ = 1 := by
    have b := hLTP univ {h₀} (isPartitionOn_h₀ univ); rwa [sum_singleton, hQ1] at b
  have e1 := hsia {.H} h₀ (by simp)
  have e2 := hsia {.H} monday (by simp)
  rw [hm, hm, hQ0, sia_monday] at e2
  rw [hQ0, sia_h₀] at e1
  rw [e1] at e2; norm_num at e2

end DSB

/-! ## Post I: without duplication, Simple Bayes is consistent, and it is SIA -/

namespace Setup

variable {W O α : Type*} [Fintype W] [DecidableEq α] {S : Setup W O α}

/-- A setup without duplication: agent-stages are lives (`count` counts the lives through
`h`). Agents may still be created, die, or never exist. -/
def ofLives (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w) (sum_prior : ∑ w, prior w = 1)
    (present : W → Finset O) (life : W → O → List α) : Setup W O α where
  prior := prior
  prior_pos := prior_pos
  sum_prior := sum_prior
  present := present
  life := life
  count w h := ((present w).filter fun o => h <+: life w o).card

theorem noDuplication_ofLives (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) :
    (ofLives prior prior_pos sum_prior present life).NoDuplication := fun _ _ => rfl

theorem NoDuplication.coherent (hS : S.NoDuplication) : S.Coherent := fun w h => by
  rw [hS, card_pos, filter_nonempty_iff]

/-- The SIA stream theory: every complete life weighs its world's prior. -/
noncomputable def siaStream (S : Setup W O α) : Theory W α :=
  S.streamTheory fun w _ => S.prior w

theorem through_prior_of_noDuplication (hS : S.NoDuplication) (w : W) (h : List α) :
    S.through (fun w _ => S.prior w) w h = S.prior w * S.count w h := by
  rw [through, ← sum_filter, sum_const, nsmul_eq_mul, hS, mul_comm]

/-- **Post I, the consistency half.** Without duplication, the theory that weighs each life by
its world's prior satisfies all three desiderata: Simple Bayes, regularity, total probability.
Creation, death, and non-existence of agents are all allowed. -/
theorem desiderata_siaStream [DecidableEq W] (hS : S.NoDuplication)
    (hne : ∃ w, (S.present w).Nonempty) :
    Desiderata S S.siaStream := by
  have hpos : ∀ w, ∀ o ∈ S.present w, 0 < S.prior w := fun w _ _ => S.prior_pos w
  refine ⟨simpleBayes_streamTheory fun h hna _ => ⟨1, fun w => ?_⟩,
    regular_streamTheory hpos hS.coherent hne, totalProbability_streamTheory _ ?_⟩
  · rw [through_prior_of_noDuplication hS, count_eq_occurs hna, one_mul]
  · obtain ⟨w₀, hw₀⟩ := hne
    exact (lt_of_lt_of_le (through_pos hpos hS.coherent
      ((hS.coherent w₀ []).2 (by obtain ⟨o, ho⟩ := hw₀; exact ⟨o, ho, List.nil_prefix⟩)))
      (single_le_sum (fun w _ => through_nonneg hpos w []) (mem_univ w₀))).ne'

/-- **Post I, the identification half.** Without duplication the conditionals of this theory
are SIA's at every possible history, anthropic or not. -/
theorem siaStream_cond (hS : S.NoDuplication) {h : List α} (hp : S.Possible h) (E : Finset W) :
    S.siaStream E h / S.siaStream univ h = S.sia E h := by
  have hZ : ∑ w, S.prior w * (S.count w h : ℝ) ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hp
    refine (lt_of_lt_of_le (mul_pos (S.prior_pos w₀) (by exact_mod_cast hw₀))
      (single_le_sum (f := fun w => S.prior w * (S.count w h : ℝ))
        (fun w _ => mul_nonneg (S.prior_pos w).le (Nat.cast_nonneg _)) (mem_univ w₀))).ne'
  have hT : ∑ w, S.prior w * (S.count w [] : ℝ) ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hp
    obtain ⟨o, ho, -⟩ := (hS.coherent w₀ h).1 hw₀
    refine (lt_of_lt_of_le (mul_pos (S.prior_pos w₀) ?_)
      (single_le_sum (f := fun w => S.prior w * (S.count w [] : ℝ))
        (fun w _ => mul_nonneg (S.prior_pos w).le (Nat.cast_nonneg _)) (mem_univ w₀))).ne'
    exact_mod_cast (hS.coherent w₀ []).2 ⟨o, ho, List.nil_prefix⟩
  simp only [siaStream, streamTheory, through_prior_of_noDuplication hS, sia]
  rw [div_div_div_cancel_right₀ hT]

end Setup

/-- **Creation instead of duplication.** As Duplicate Sleeping Beauty, except that on tails the
room-`B` occupant is a *new* agent, not a copy: she has no Sunday. -/
noncomputable def birth : Setup Coin Side (Obs Side) :=
  Setup.ofLives (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    DSB.occupants (fun _ r => if r = .A then DSB.life .A else [.awake, .room .B])

/-- **Armstrong: "Giving birth or creating new agents is not a problem."** The same coin, rooms
and labels as Duplicate Sleeping Beauty, with the copy replaced by a new agent, and all three
desiderata hold. -/
theorem desiderata_birth : ∃ Q, Desiderata birth Q :=
  ⟨_, Setup.desiderata_siaStream (Setup.noDuplication_ofLives _ _ _ _ _)
    ⟨.H, .A, by simp [birth, Setup.ofLives]⟩⟩

/-! ## Duplication in itself is not the problem: uniform branching -/

namespace Setup

variable {W O α : Type*} [Fintype W] [DecidableEq α]

/-- **Uniform duplication is harmless.** If every world splits into the same number `k ≥ 1` of
agents, who share their history up to the split, the census theory (each agent of `w` weighs
`p(w)/k`) satisfies all three desiderata. So Armstrong's impossibility needs a duplication whose
branching *differs between worlds*; "no reasonable probability theory can stay consistent
across a duplication event" (post II, tl;dr) is false as a general claim. -/
theorem desiderata_census_ofSplit [DecidableEq W] (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) (d k : ℕ)
    (hk : ∀ w, (present w).card = k) (hk0 : k ≠ 0)
    (hsplit : ∀ w, ∀ o ∈ present w, ∀ o' ∈ present w, (life w o).take d = (life w o').take d) :
    Desiderata (ofSplit prior prior_pos sum_prior present life d)
      ((ofSplit prior prior_pos sum_prior present life d).streamTheory fun w _ => prior w / k) := by
  set S := ofSplit prior prior_pos sum_prior present life d
  have hcoh : S.Coherent := coherent_ofSplit prior prior_pos sum_prior present life d
  have hpr : ∀ w, S.prior w = prior w := fun _ => rfl
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hpos : ∀ w, ∀ o ∈ S.present w, 0 < prior w / k := fun w _ _ => div_pos (prior_pos w) hkpos
  have hne : ∀ w, (present w).Nonempty := fun w => card_pos.1 (by rw [hk w]; omega)
  obtain ⟨w₀⟩ : Nonempty W := by
    by_contra hW; rw [not_nonempty_iff] at hW; simp at sum_prior
  have hthrough : ∀ w h, S.through (fun w _ => prior w / k) w h =
      prior w / k * ((present w).filter fun o => h <+: life w o).card := fun w h => by
    rw [through, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  refine ⟨simpleBayes_streamTheory fun h hna _ => ?_,
    regular_streamTheory hpos hcoh ⟨w₀, hne w₀⟩,
    totalProbability_streamTheory _ (lt_of_lt_of_le (through_pos hpos hcoh
      ((hcoh w₀ []).2 ?_)) (single_le_sum (fun w _ => through_nonneg hpos w [])
        (mem_univ w₀))).ne'⟩
  · by_cases hd : h.length ≤ d
    · refine ⟨1, fun w => ?_⟩
      rw [hthrough, one_mul]
      by_cases hex : ∃ o ∈ present w, h <+: life w o
      · obtain ⟨o, ho, hpre⟩ := hex
        have hall : (present w).filter (fun o => h <+: life w o) = present w := by
          refine filter_true_of_mem fun o' ho' => ?_
          have := List.prefix_take_iff.2 ⟨hpre, hd⟩
          rw [hsplit w o ho o' ho'] at this
          exact (List.prefix_take_iff.1 this).1
        have hocc : S.occurs w h = 1 := ite_eq_left ((hcoh w h).2 ⟨o, ho, hpre⟩)
        rw [hall, hk w, hocc, hpr]; field_simp
      · have hocc : S.occurs w h = 0 := ite_eq_right fun hc => hex ((hcoh w h).1 hc)
        rw [filter_false_of_mem fun o ho hpre => hex ⟨o, ho, hpre⟩, hocc]; simp
    · refine ⟨1 / k, fun w => ?_⟩
      rw [hthrough, ← count_eq_occurs hna]
      have : S.count w h = ((present w).filter fun o => h <+: life w o).card := by
        simp [S, ofSplit, hd]
      rw [this, hpr]; ring
  · obtain ⟨o, ho⟩ := hne w₀; exact ⟨o, ho, List.nil_prefix⟩

end Setup

/-- **Symmetric duplication.** Fair coin; in *both* worlds Beauty is duplicated after Sunday
into rooms `A` and `B`; on Tuesday each copy learns her room and the coin. -/
noncomputable def symmetric : Setup Coin Side (Obs Side) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun _ => univ) (fun c r => [.sunday, .awake, .room r, .reveal c]) 1

/-- It is a genuine duplication: one agent on Sunday, two indistinguishable copies on Monday. -/
theorem symmetric_duplicates (c : Coin) :
    symmetric.count c DSB.h₀ = 1 ∧ symmetric.count c DSB.monday = 2 := by
  cases c <;> decide

/-- **Consistency across a duplication event.** In symmetric duplication the census theory
satisfies Simple Bayes, regularity and total probability. -/
theorem desiderata_symmetric : ∃ Q, Desiderata symmetric Q :=
  ⟨_, Setup.desiderata_census_ofSplit _ _ _ _ _ 1 2 (fun _ => by simp [Side.card_eq])
    (by norm_num) (fun _ _ _ _ _ => rfl)⟩

/-! ### Armstrong's inert duplicates -/

/-- **Inert duplication** (Armstrong's footnote): as Duplicate Sleeping Beauty, but on heads a
duplicate is also made and immediately destroyed; it never sees more than Sunday. Observers:
`some r` for the copy in room `r`, `none` for the inert duplicate. -/
noncomputable def inert : Setup Coin (Option Side) (Obs Side) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun c => match c with | .H => {some .A, none} | .T => {some .A, some .B})
    (fun _ o => match o with | some r => DSB.life r | none => DSB.h₀) 1

/-- Inert duplication escapes the impossibility: the census theory satisfies all three
desiderata (both worlds now branch into two). -/
theorem desiderata_inert :
    Desiderata inert (inert.streamTheory fun c _ => inert.prior c / 2) := by
  refine Setup.desiderata_census_ofSplit (k := 2) _ _ _ _ _ 1 (fun c => ?_) (by norm_num) ?_
  · cases c <;> decide
  · intro c o ho o' ho'
    cases c <;> simp only [mem_insert, mem_singleton] at ho ho' <;>
      rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> rfl

theorem inert_count_life_A (c : Coin) : inert.count c (DSB.life .A) = 1 := by cases c <;> decide

theorem inert_count_life_B_H : inert.count .H (DSB.life .B) = 0 := by decide

theorem inert_count_life_B_T : inert.count .T (DSB.life .B) = 1 := by decide

theorem inert_count_h₀ (c : Coin) : inert.count c DSB.h₀ = 1 := by cases c <;> decide

/-- **What the desiderata force under inert duplication**: `Q(h₁)/2 + Q(h₂) = 1/2`. -/
theorem inert_constraint {Q : Theory Coin (Obs Side)} (hQ : Desiderata inert Q) :
    Q univ (DSB.life .A) / 2 + Q univ (DSB.life .B) = 1 / 2 := by
  obtain ⟨hSB, -, hQ1, -, hLTP⟩ := hQ
  have hpartT : inert.IsPartitionOn {.T} {DSB.life .A, DSB.life .B} := by
    refine ⟨by decide, fun c hc o ho => ?_⟩
    rw [mem_singleton] at hc; subst hc
    simp only [inert, Setup.ofSplit, mem_insert, mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact ⟨DSB.life .A, by simp, List.prefix_rfl⟩
    · exact ⟨DSB.life .B, by simp, List.prefix_rfl⟩
  have hpart0 : inert.IsPartitionOn univ {DSB.h₀} := by
    refine ⟨by simp, fun c _ o ho => ⟨DSB.h₀, mem_singleton_self _, ?_⟩⟩
    cases c <;> simp only [inert, Setup.ofSplit, mem_insert, mem_singleton] at ho <;>
      rcases ho with rfl | rfl <;> decide
  have hna : ∀ r, inert.NonAnthropic (DSB.life r) := fun r c => by
    cases r
    · rw [inert_count_life_A]
    · cases c <;> simp [inert_count_life_B_H, inert_count_life_B_T]
  have hpA : inert.Possible (DSB.life .A) := ⟨.T, by rw [inert_count_life_A]; omega⟩
  have hpB : inert.Possible (DSB.life .B) := ⟨.T, by rw [inert_count_life_B_T]; omega⟩
  have hp0 : inert.Possible DSB.h₀ := ⟨.T, by rw [inert_count_h₀]; omega⟩
  have hna0 : inert.NonAnthropic DSB.h₀ := fun c => (inert_count_h₀ c).le
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  have hQ0 : Q univ DSB.h₀ = 1 := by
    have := hLTP univ _ hpart0; rwa [sum_singleton, hQ1] at this
  have hT0 : Q {.T} [] = 1 / 2 := by
    have := hLTP {.T} _ (hpart0.mono (subset_univ _))
    rw [sum_singleton] at this
    rw [← this, hSB _ hna0 hp0, hQ0]
    simp [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_h₀, hpr, DSB.card_coin]
  have hTA : Q {.T} (DSB.life .A) = 1 / 2 * Q univ (DSB.life .A) := by
    rw [hSB _ (hna _) hpA]
    simp [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_life_A, hpr, DSB.card_coin]
  have hTB : Q {.T} (DSB.life .B) = Q univ (DSB.life .B) := by
    rw [hSB _ (hna _) hpB]
    simp [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_life_B_H,
      inert_count_life_B_T, hpr, Coin.sum_eq]
  have := hLTP {.T} _ hpartT
  rw [sum_pair (by decide), hTA, hTB, hT0] at this
  linarith

/-- **Armstrong's footnote numbers are not consistent.** He says the only reasonable assignment
under inert duplication is `Q(h₁) = 3/4`, `Q(h₂) = 1/4` with `1/4` on the dead duplicate; but
those sum to more than `1 - 1/4`, and no theory satisfying the desiderata has them. -/
theorem inert_not_three_quarters {Q : Theory Coin (Obs Side)} (hQ : Desiderata inert Q) :
    ¬ (Q univ (DSB.life .A) = 3 / 4 ∧ Q univ (DSB.life .B) = 1 / 4) := by
  rintro ⟨hA, hB⟩
  have := inert_constraint hQ
  rw [hA, hB] at this; norm_num at this

/-- The census theory under inert duplication gives `Q(h₁) = 1/2`, `Q(h₂) = 1/4`, leaving `1/4`
for the dead duplicate: Armstrong's `1/4` for the duplicate and for `h₂`, but `1/2` for `h₁`. -/
theorem inert_census_values :
    inert.streamTheory (fun c _ => inert.prior c / 2) univ (DSB.life .A) = 1 / 2 ∧
      inert.streamTheory (fun c _ => inert.prior c / 2) univ (DSB.life .B) = 1 / 4 := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  simp only [Setup.streamTheory, Setup.through, Coin.sum_eq, hpr]
  simp [inert, Setup.ofSplit, DSB.life, DSB.h₀]
  norm_num

/-! ## Post II: SIA lets present choices move the credence in a past coin -/

/-- **Chosen world-size Sleeping Beauty**: on tails there are `n + 1` copies, in rooms
`0, …, n`; on heads one, in room `0`. -/
noncomputable def chosen (n : ℕ) : Setup Coin (Fin (n + 1)) (Obs (Fin (n + 1))) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun c => match c with | .H => {0} | .T => univ) (fun _ r => [.sunday, .awake, .room r]) 1

theorem chosen_count_monday_H (n : ℕ) : (chosen n).count .H [.sunday, .awake] = 1 := by
  simp [chosen, Setup.ofSplit]

theorem chosen_count_monday_T (n : ℕ) : (chosen n).count .T [.sunday, .awake] = n + 1 := by
  simp [chosen, Setup.ofSplit]

theorem chosen_count_sunday (n : ℕ) (c : Coin) : (chosen n).count c [.sunday] = 1 := by
  cases c <;> simp [chosen, Setup.ofSplit]

/-- SIA on Monday: `P(heads) = 1/(n + 2)` with `n + 1` tails copies. -/
theorem chosen_sia_monday (n : ℕ) : (chosen n).sia {.H} [.sunday, .awake] = 1 / (n + 2) := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, chosen_count_monday_H, chosen_count_monday_T]
  have : (chosen n).prior = fun _ => 1 / 2 := rfl
  rw [this]; push_cast; field_simp; ring

/-- SIA on Sunday: `1/2`, whatever is chosen. -/
theorem chosen_sia_sunday (n : ℕ) : (chosen n).sia {.H} [.sunday] = 1 / 2 := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, chosen_count_sunday]
  have : (chosen n).prior = fun _ => 1 / 2 := rfl
  rw [this]; norm_num

/-- **The power to change the past** (post II): by choosing `n` on Sunday, Beauty sets her
Monday SIA credence in the already-tossed coin's heads to `1/(n+2)`, strictly decreasing in
`n`; with one tails copy it stays `1/2`. Armstrong writes that a billion copies make the Monday
probability of *heads* `10⁹/(10⁹ + 1)`; it is tails that gets this value. -/
theorem chosen_sia_strictAnti :
    StrictAnti fun n => (chosen n).sia {.H} [.sunday, .awake] := by
  intro m n hmn
  simp only [chosen_sia_monday]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast Nat.add_lt_add_right hmn 2

theorem chosen_sia_monday_zero : (chosen 0).sia {.H} [.sunday, .awake] = 1 / 2 := by
  rw [chosen_sia_monday]; norm_num

/-- With `n + 1 = 10⁹` copies, heads gets `1/(10⁹ + 1)` and tails `10⁹/(10⁹ + 1)`. -/
theorem chosen_sia_billion :
    (chosen (10 ^ 9 - 1)).sia {.H} [.sunday, .awake] = 1 / (10 ^ 9 + 1) ∧
      (chosen (10 ^ 9 - 1)).sia {.T} [.sunday, .awake] = 10 ^ 9 / (10 ^ 9 + 1) := by
  constructor
  · rw [chosen_sia_monday]; norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, chosen_count_monday_H,
      chosen_count_monday_T]
    have : (chosen (10 ^ 9 - 1)).prior = fun _ => 1 / 2 := rfl
    rw [this]; norm_num

end SOA.Impossibility
