import SOA.Problems.Duplication
import SOA.Problems.StreamMixture

/-!
# Armstrong's anthropic impossibility theorem

S. Armstrong, *Simplifying the anthropic impossibility result* (LessWrong, 2026-08-08,
`source/armstrong/mi5YYtsdbioHEYxiY.md`), with the claims of his series it rests on: *I.
Anthropic reasoning without duplicates is just standard Bayesian updating*
(`wYgZnEQicfCGuEEC7.md`) and *II. Anthropic reasoning with duplication is not consistent with the
usual probability properties* (`GR3TqJebMsiLQBqjv.md`).

> "I'll now show that there is no probability distribution `Q` for Sleeping Beauty that she can
> use to predict her observations and the probabilities of the worlds, that can obey the
> following conditions: 1. Simple Bayes in non-anthropic situations. 2. Doesn't give `Q(A) = 0`
> to a `A` unless `A` is impossible. 3. If `A` and `B` are exhaustive and mutually exclusive,
> then `Q(A) + Q(B) = 1` and `Q(A,C) + Q(B,C) = Q(C)`."

## The framework

* `Setup W O α`: deterministic worlds with a positive prior; the agents of each world with
  their complete histories (`life`); and `count w h`, the number of agent-stages with history
  `h`. These differ exactly when there is duplication. That `count` agrees with the lives
  (`Setup.coherent`) is a field of the structure. `Setup.ofSplit` builds a setup with one agent
  until depth `d` and one agent per life afterwards; `Setup.ofLives` one with no duplication.
* `Setup.NonAnthropic h`: every world has at most one agent with history `h` (Armstrong: "an
  agent who has seen history `h` is in a non-anthropic situation if every world `w` has at most
  one possible agent with history `h`"). `Setup.bayes`: Simple Bayes. `Setup.sia`: SIA, weighing
  by `count`. `Setup.IsPartitionOn E F`: `F` is mutually exclusive and exhaustive on `E`.
* `Theory W α`: Armstrong's `Q`, with `Q E h` the probability that the world is in `E` and that
  I have history `h`; `Q(A | B) := Q(A, B) / Q(B)`.
* The desiderata `SimpleBayes` (1), `Regular` (2), `TotalProbability` (3), and `Desiderata`.
* `Theory.ofWeights g`: the theory with unnormalised weight `g w h` on "world `w`, history
  `h`". `Setup.streamTheory a` (a weight on each complete life) is the special case used for the
  abstract results.

## Main results

* `sum_occurs_mul_multiplier_eq_one`: the general obstruction. Simple Bayes and total
  probability force the multipliers `Q(f)/P(f)` of a partition of non-anthropic histories to
  sum to `1` over the members present in each world.
* `DSB.no_desiderata`: **Armstrong's impossibility theorem** for Duplicate Sleeping Beauty.
  `DSB.forced`: Simple Bayes and total probability alone force `Q(h₁) = 1`, `Q(h₂) = 0`.
  `DSB.monday_values`: post II's values. Each pair of desiderata is satisfiable:
  `DSB.outsider_pair`, `DSB.roomA_pair`, `DSB.census_pair`, and `DSB.forward_pair`.
* `Setup.sia_eq_bayes`: SIA is Simple Bayes on non-anthropic histories (post I's equivalence).
  `Setup.desiderata_siaStream`, `Setup.siaStream_cond`: without duplication the SIA stream
  theory satisfies all three desiderata and its conditionals are SIA's. `desiderata_birth`:
  replacing the duplicate by a newly created agent removes the impossibility.
* `DSB.no_theory_with_sia_conditionals`: no theory with total probability has SIA's
  conditionals on Sunday and Monday. `chosen_sia_strictAnti`: in chosen world-size Sleeping
  Beauty the Monday SIA credence in heads is `1/(n+2)`.

## Where stream theories sit (on `SOA/Problems` and `SOA/Stream`)

Duplicate Sleeping Beauty is the temporal experiment `Problems.Duplication.dup`: a Sunday stage
that forks. `DSB.setup` is that experiment in Armstrong's vocabulary: its counts are the stage
counts (`DSB.count_eq_stageCount`), its lives the thread streams (`DSB.life_eq_stream`), its SIA
is SIA over stages (`DSB.sia_eq`). A bridge of the experiment gives two theories:

* `DSB.sureTheory b`: the bridge read on threads (`rho`): a program that follows Sunday's Beauty
  to the end of a life. It satisfies total probability (`totalProbability_sureTheory`) and,
  with positive weights, regularity, so it **violates Simple Bayes**
  (`not_simpleBayes_sureTheory`). The census breaks it on Tuesday (`census_tuesday`: `2/3`
  against `1/2`) and keeps it on Sunday (`census_sunday`). The backward slot bridge, Armstrong's
  "SIA over full future histories", breaks it on Sunday (`address_sunday`: `1/3`).
* `DSB.haltTheory b`: the bridge read on every stage (`rhoAll`): a program that may stop.
  `totalProbability_haltTheory_iff`: a nonnegative bridge satisfies Armstrong's law of total
  probability iff it never stops before the end of a life. This is the semimeasure-defect
  statement (the room labels exhaust the weight iff none sits on a stage that is not a leaf),
  proved for this experiment only. The forward slot bridge
  (`Problems.Duplication.forwardAddress`: follow Sunday's Beauty to a room, halt if it is empty)
  satisfies Simple Bayes and regularity and violates total probability
  (`forward_pair`): its probability of waking is `3/4` (`haltTheory_forward_monday`). Its
  conditionals in heads are SIA's at every history of the experiment
  (`haltTheory_forward_div_eq_sia`), and the desideratum it drops and the place it drops it
  agree with Armstrong: "SIA breaks the law of total probability and the martingale from Sunday
  to Monday".

  The mechanism is not Armstrong's. This theory **is the census theory of his inert-duplicate
  problem** (`haltTheory_forward_eq_inert_census`): values `1/2`, `1/4`, and `1/4` on a stream
  that ends on Sunday. Of that move he writes that it "works (in as much as redefining the
  problem to be a different problem can be considered to work) because they are not attacking
  the mutual exclusivity of `h₁` and `h₂`, but the exhaustiveness". In Duplicate Sleeping Beauty
  no agent has a history that ends on Sunday, so the forward theory fails total probability by
  denying his key assumption 1 ("every history ends with Sleeping Beauty observing her room"),
  not by failing additivity. A `Theory` cannot express "my history is exactly `h`", so "an
  impossible event gets probability `0`" is not among the desiderata here.
* `ofReal_rhoAll_eq_mixture`: in the vocabulary of `SOA/Stream`, the stream weight of a bridge
  that may stop is the mixture of the streams of all stages, the stopped ones included.

So the three desiderata sort the stream theories of this problem: a sure-to-continue bridge
keeps total probability, and then drops Simple Bayes if its weights are positive on every copy
(`not_simpleBayes_sureTheory`) or regularity if they vanish on one (`roomA_pair` keeps Simple
Bayes that way); a bridge that stops drops total probability, and may or may not keep Simple
Bayes (the forward slot bridge does). Nothing here is a statement about a universal machine's
`M`.

## Where the source has slips

* The inert-duplicate footnote's `Q(h₁) = 3/4`, `Q(h₂) = 1/4` with `1/4` on the dead duplicate
  sums to `5/4` and contradicts the desiderata (`inert_not_three_quarters`); the census values
  are `1/2, 1/4` (`inert_census_values`). Probably a typo for `1/2`.
* Post II's chosen world-size example says a billion copies make the Monday probability of
  *heads* `10⁹/(10⁹ + 1)`; it is tails (`chosen_sia_billion`).

## A sharpening, not a refutation

Post II's tl;dr reads "no reasonable probability theory can stay consistent across a
duplication event". That is a claim about some duplication event (Duplicate Sleeping Beauty),
and it is true. `Setup.desiderata_census_ofSplit` sharpens it: when every world splits into
the same number of agents the census theory satisfies all three desiderata
(`desiderata_symmetric`), so the obstruction needs branching that differs between worlds.
Armstrong has the special case himself: his inert duplicates (`desiderata_inert`) make both
worlds branch into two, and post II says "there are modifications of duplication problems
which SIA handles perfectly fine".

## Not formalised

Assumptions 1–5 of post I (counterfactual death, updating machines, Aumann agreement) are
philosophical arguments for Simple Bayes; only the equivalence and the consistency are proved.
Post III (infinite worlds, D-SIA) is a different module.
-/

open Finset

namespace SOA.Papers.Armstrong.Impossibility

open SOA.Problems

/-! ## Setups, theories and the three desiderata -/

/-- A deterministic anthropic setup. Worlds `W` with a positive prior; in world `w` the agents
`present w` live to the end of the experiment, agent `o` with complete history `life w o`; and
`count w h` is the number of agent-stages in `w` whose history (so far) is exactly `h`.

`count` is separate data because duplication makes it so: in the tails world of Duplicate
Sleeping Beauty there are two complete lives, but only one agent on Sunday. It has to agree with
the lives on which histories occur at all (`coherent`). -/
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
  /-- Some agent-stage has history `h` iff some life passes through `h`. -/
  coherent : ∀ w h, 0 < count w h ↔ ∃ o ∈ present w, h <+: life w o

namespace Setup

variable {W O α : Type*} [Fintype W] (S : Setup W O α)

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

theorem occurs_eq_one {w : W} {h : List α} (hc : 0 < S.count w h) : S.occurs w h = 1 :=
  ite_eq_left hc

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

/-- **Post I, the one-line equivalence: in a non-anthropic situation SIA is Simple Bayes.**
(Armstrong, post I: "in situations without duplicates: SIA and standard Bayesian updating are
the same thing.") -/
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
  have hQg : Q univ g = 1 := by
    have := hLTP univ {g} hgF; rwa [sum_singleton, hQ1] at this
  have hQw : Q {w} [] = S.prior w := by
    have := hLTP {w} {g} (hgF.mono (subset_univ _))
    rw [sum_singleton] at this
    rw [← this, hSB g hgna hgp, hQg, mul_one, bayes_singleton_of_count_eq_one hg]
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

/-! ## Theories from weights

A weight `g w h` for "the world is `w` and my history begins with `h`" gives a theory by
normalisation. Stream theories (a weight on each complete life) and the theories of temporal
bridges below are of this kind. -/

/-- The theory with unnormalised weights `g`: `Q(E, h) = ∑_{w ∈ E} g w h / ∑_w g w []`. -/
noncomputable def Theory.ofWeights (g : W → List α → ℝ) : Theory W α :=
  fun E h => (∑ w ∈ E, g w h) / ∑ w, g w []

section OfWeights

variable {S : Setup W O α} {g : W → List α → ℝ}

/-- **Simple Bayes for a weight theory**: it suffices that on each possible non-anthropic `h`
the weight is proportional to `p(w) P(h | w)`, with one constant for all worlds. -/
theorem simpleBayes_ofWeights
    (hprop : ∀ h, S.NonAnthropic h → S.Possible h →
      ∃ κ, ∀ w, g w h = κ * (S.prior w * S.occurs w h)) :
    SimpleBayes S (Theory.ofWeights g) := by
  intro h hna hp E
  obtain ⟨κ, hκ⟩ := hprop h hna hp
  have hev : ∑ w, S.prior w * S.occurs w h ≠ 0 := (Setup.evidence_pos hp).ne'
  simp only [Theory.ofWeights, hκ, ← mul_sum, Setup.bayes, Setup.evidence]
  field_simp

/-- **A weight theory that is positive on what occurs is regular.** -/
theorem regular_ofWeights (hnn : ∀ w h, 0 ≤ g w h) (hpos : ∀ w h, 0 < S.count w h → 0 < g w h)
    (hne : ∃ w, 0 < S.count w []) : Regular S (Theory.ofWeights g) := by
  rintro E h ⟨w, hw, hc⟩
  obtain ⟨w₀, hw₀⟩ := hne
  have hZ : 0 < ∑ w, g w [] :=
    lt_of_lt_of_le (hpos w₀ [] hw₀) (single_le_sum (fun w _ => hnn w []) (mem_univ w₀))
  exact (div_pos (lt_of_lt_of_le (hpos w h hc) (single_le_sum (fun w _ => hnn w h) hw)) hZ).ne'

/-- **A weight theory that loses nothing across partitions satisfies total probability.** -/
theorem totalProbability_ofWeights [DecidableEq W] (hZ : ∑ w, g w [] ≠ 0)
    (hpart : ∀ E F, S.IsPartitionOn E F → ∀ w ∈ E, ∑ f ∈ F, g w f = g w []) :
    TotalProbability S (Theory.ofWeights g) := by
  refine ⟨div_self hZ, fun E F h hEF => ?_, fun E F hF => ?_⟩
  · simp only [Theory.ofWeights, sum_union hEF, add_div]
  · simp only [Theory.ofWeights, ← sum_div]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun w hw => hpart E F hF w hw

/-- The conditional `Q(E | h)` of a weight theory is the ratio of the weights. -/
theorem ofWeights_div (hZ : ∑ w, g w [] ≠ 0) (E : Finset W) (h : List α) :
    Theory.ofWeights g E h / Theory.ofWeights g univ h = (∑ w ∈ E, g w h) / ∑ w, g w h := by
  simp only [Theory.ofWeights]
  rw [div_div_div_cancel_right₀ hZ]

end OfWeights

/-! ## Stream theories: a weight on each complete life -/

namespace Setup

variable [DecidableEq α] {S : Setup W O α}

/-- The weight `a` puts on the lives of world `w` that pass through `h`. -/
def through (S : Setup W O α) (a : W → O → ℝ) (w : W) (h : List α) : ℝ :=
  ∑ o ∈ S.present w, if h <+: S.life w o then a w o else 0

/-- The theory that weighs each complete life `(w, o)` by `a w o`: `Q(E, h)` is the normalised
weight of the lives in `E`-worlds that pass through `h`. -/
noncomputable def streamTheory (S : Setup W O α) (a : W → O → ℝ) : Theory W α :=
  Theory.ofWeights (S.through a)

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
    TotalProbability S (S.streamTheory a) :=
  totalProbability_ofWeights hZ fun _ _ hF _ hw => sum_through_of_isPartitionOn hF a hw

theorem through_pos {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    {w : W} {h : List α} (hc : 0 < S.count w h) : 0 < S.through a w h := by
  obtain ⟨o, ho, hpre⟩ := (S.coherent w h).1 hc
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun o => if h <+: S.life w o then a w o else 0)
    (fun o' ho' => by split_ifs <;> [exact (ha w o' ho').le; exact le_rfl]) ho)
  simp [hpre, ha w o ho]

theorem through_nonneg {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o) (w : W)
    (h : List α) : 0 ≤ S.through a w h :=
  sum_nonneg fun o ho => by split_ifs <;> [exact (ha w o ho).le; exact le_rfl]

/-- **A stream theory with positive weights is regular.** -/
theorem regular_streamTheory {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hne : ∃ w, (S.present w).Nonempty) : Regular S (S.streamTheory a) := by
  obtain ⟨w₀, o₀, ho₀⟩ := hne
  exact regular_ofWeights (through_nonneg ha) (fun _ _ => through_pos ha)
    ⟨w₀, (S.coherent w₀ []).2 ⟨o₀, ho₀, List.nil_prefix⟩⟩

/-- **Simple Bayes for a stream theory**: it suffices that on each possible non-anthropic `h`
the weight through `h` is proportional to `p(w) P(h | w)`, with one constant for all worlds. -/
theorem simpleBayes_streamTheory {a : W → O → ℝ}
    (hprop : ∀ h, S.NonAnthropic h → S.Possible h →
      ∃ κ, ∀ w, S.through a w h = κ * (S.prior w * S.occurs w h)) :
    SimpleBayes S (S.streamTheory a) :=
  simpleBayes_ofWeights hprop

theorem sum_through_nil_pos {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hne : ∃ w, (S.present w).Nonempty) : 0 < ∑ w, S.through a w [] := by
  obtain ⟨w₀, o₀, ho₀⟩ := hne
  exact lt_of_lt_of_le (through_pos ha ((S.coherent w₀ []).2 ⟨o₀, ho₀, List.nil_prefix⟩))
    (single_le_sum (fun w _ => through_nonneg ha w []) (mem_univ w₀))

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
  coherent w h := by
    split_ifs with h₁ h₂
    · simpa using h₂
    · simpa using h₂
    · rw [card_pos, filter_nonempty_iff]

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
  coherent w h := by rw [card_pos, filter_nonempty_iff]

theorem noDuplication_ofLives (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) :
    (ofLives prior prior_pos sum_prior present life).NoDuplication := fun _ _ => rfl

end Setup

/-- The outsider's probability (Armstrong's footnote: "`P_outsider` is estimating the
probability that the observation exists, while `Q` is Sleeping Beauty trying to estimate the
probability that **she** observes that history"): `P(an agent with history h exists, world in
E)`, unnormalised across histories. -/
def outsider (S : Setup W O α) : Theory W α :=
  fun E h => ∑ w ∈ E, S.prior w * S.occurs w h

theorem simpleBayes_outsider (S : Setup W O α) : SimpleBayes S (outsider S) := by
  intro h _ hp E
  have := (Setup.evidence_pos hp).ne'
  simp only [outsider, Setup.bayes, Setup.evidence] at this ⊢
  field_simp

theorem regular_outsider (S : Setup W O α) : Regular S (outsider S) := by
  rintro E h ⟨w, hw, hc⟩
  refine (lt_of_lt_of_le ?_ (single_le_sum (f := fun w => S.prior w * S.occurs w h)
    (fun w _ => mul_nonneg (S.prior_pos w).le (Setup.occurs_nonneg w h)) hw)).ne'
  simp [Setup.occurs, hc, S.prior_pos w]

/-! ## Duplicate Sleeping Beauty

The experiment is `Problems.Duplication.dup`: stages `sun`, `mon r`, `tue r`, with both Monday
stages continuing Sunday's Beauty. Its observations and histories (`hSun`, `hMon`, `hTue r`)
are used unchanged. Armstrong's rooms 1 and 2 are `Side.A` and `Side.B`. -/

namespace DSB

open SOA.Problems.Duplication

/-- Heads: room `A` only; tails: both rooms. -/
def occupants : Coin → Finset Side
  | .H => {.A}
  | .T => univ

/-- **Duplicate Sleeping Beauty** in Armstrong's vocabulary. Fair coin; on heads she wakes in
room `A`; on tails she is duplicated after Sunday and a copy wakes in each room; on Tuesday
each learns her room. One agent up to Sunday's history, one per life afterwards. -/
noncomputable def setup : Setup Coin Side Obs :=
  Setup.ofSplit (W := Coin) (O := Side) (α := Obs) (fun _ => 1 / 2) (fun _ => by norm_num)
    (by rw [Coin.sum_eq]; norm_num)
    occupants (fun _ r => hTue r) 1

theorem prior_eq (c : Coin) : setup.prior c = 1 / 2 := rfl

@[simp] theorem life_eq (c : Coin) (r : Side) : setup.life c r = hTue r := rfl

@[simp] theorem present_eq (c : Coin) : setup.present c = occupants c := rfl

@[simp] theorem occupants_H : occupants .H = {.A} := rfl

@[simp] theorem occupants_T : occupants .T = univ := rfl

theorem hTue_prefix_hTue {r r' : Side} : hTue r <+: hTue r' ↔ r = r' := by
  cases r <;> cases r' <;> decide

theorem count_hSun (c : Coin) : setup.count c hSun = 1 := by
  cases c <;> decide

theorem count_nil (c : Coin) : setup.count c [] = 1 := by
  cases c <;> decide

theorem count_hMon_H : setup.count .H hMon = 1 := by decide
theorem count_hMon_T : setup.count .T hMon = 2 := by decide

theorem count_hTue (c : Coin) (r : Side) :
    setup.count c (hTue r) = if r ∈ occupants c then 1 else 0 := by
  cases c <;> cases r <;> decide

/-- The histories Armstrong marks as non-anthropic (green): Sunday and both Tuesday labels. -/
theorem nonAnthropic_hSun : setup.NonAnthropic hSun := fun c => (count_hSun c).le

theorem nonAnthropic_hTue (r : Side) : setup.NonAnthropic (hTue r) := fun c => by
  rw [count_hTue]; split_ifs <;> norm_num

/-- Monday is anthropic: two indistinguishable copies on tails. -/
theorem not_nonAnthropic_hMon : ¬ setup.NonAnthropic hMon := fun h => by
  have := h .T; rw [count_hMon_T] at this; omega

theorem possible_hTue (r : Side) : setup.Possible (hTue r) :=
  ⟨.T, by rw [count_hTue]; simp⟩

/-- The prefixes of a Tuesday history. -/
theorem prefix_hTue_iff {h : List Obs} {r : Side} :
    h <+: hTue r ↔ h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue r := by
  rw [← List.mem_inits]
  simp [List.inits]

/-- Where a history occurs. -/
theorem count_pos_iff {c : Coin} {h : List Obs} :
    0 < setup.count c h ↔
      h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue .A ∨ (c = .T ∧ h = hTue .B) := by
  rw [setup.coherent]
  simp only [present_eq, life_eq, prefix_hTue_iff]
  cases c
  · simp only [occupants_H, mem_singleton, exists_eq_left, reduceCtorEq, false_and, or_false]
  · simp only [occupants_T, mem_univ, true_and, true_and]
    constructor
    · rintro ⟨r, h | h | h | h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · cases r
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
    · rintro (h | h | h | h | h)
      · exact ⟨.A, .inl h⟩
      · exact ⟨.A, .inr (.inl h)⟩
      · exact ⟨.A, .inr (.inr (.inl h))⟩
      · exact ⟨.A, .inr (.inr (.inr h))⟩
      · exact ⟨.B, .inr (.inr (.inr h))⟩

/-- Every possible history is a prefix of a life. -/
theorem possible_iff {h : List Obs} :
    setup.Possible h ↔ h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue .A ∨ h = hTue .B := by
  constructor
  · rintro ⟨c, hc⟩
    rcases count_pos_iff.1 hc with h | h | h | h | ⟨-, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))),
      .inr (.inr (.inr (.inr h)))]
  · intro h
    exact ⟨.T, count_pos_iff.2 (by tauto)⟩

theorem isPartitionOn_hSun (E : Finset Coin) : setup.IsPartitionOn E {hSun} := by
  refine ⟨by simp, fun c _ r _ => ⟨hSun, mem_singleton_self _, ?_⟩⟩
  rw [life_eq]; cases r <;> decide

theorem isPartitionOn_hMon (E : Finset Coin) : setup.IsPartitionOn E {hMon} := by
  refine ⟨by simp, fun c _ r _ => ⟨hMon, mem_singleton_self _, ?_⟩⟩
  rw [life_eq]; cases r <;> decide

/-- The two room labels are mutually exclusive and exhaustive. -/
theorem isPartitionOn_rooms (E : Finset Coin) :
    setup.IsPartitionOn E {hTue .A, hTue .B} := by
  refine ⟨by decide, fun c _ r _ => ⟨hTue r, by cases r <;> simp, by rw [life_eq]⟩⟩

theorem occurs_hTue (c : Coin) (r : Side) :
    setup.occurs c (hTue r) = if r ∈ occupants c then 1 else 0 := by
  rw [Setup.occurs, count_hTue]; split_ifs <;> simp_all

theorem evidence_hTue_A : setup.evidence (hTue .A) = 1 := by
  simp [Setup.evidence, occurs_hTue, prior_eq, Coin.sum_eq]; norm_num

theorem evidence_hTue_B : setup.evidence (hTue .B) = 1 / 2 := by
  simp [Setup.evidence, occurs_hTue, prior_eq, Coin.sum_eq]

/-! ### The impossibility -/

/-- **What Simple Bayes and total probability force** (no regularity used): all of Tuesday's
probability goes to room `A`. Armstrong's `Q(h₁) + 2 Q(h₂) = 1 = Q(h₁) + Q(h₂)`. -/
theorem forced {Q : Theory Coin Obs} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) : Q univ (hTue .A) = 1 ∧ Q univ (hTue .B) = 0 := by
  have key := sum_occurs_mul_multiplier_eq_one hSB hTP count_hSun (isPartitionOn_hSun univ)
    (isPartitionOn_rooms univ) (by simp [nonAnthropic_hTue])
    (by simp [possible_hTue])
  have hAB : hTue .A ≠ hTue .B := by decide
  have kH := key .H
  have kT := key .T
  simp only [sum_pair hAB, occurs_hTue, evidence_hTue_A, evidence_hTue_B] at kH kT
  simp at kH kT
  constructor
  · linarith
  · linarith

/-- **Armstrong's anthropic impossibility theorem** ("Simplifying the anthropic impossibility
result", 2026): in Duplicate Sleeping Beauty no anthropic probability `Q` satisfies Simple Bayes
in non-anthropic situations, regularity, and the law of total probability. -/
theorem no_desiderata : ¬ ∃ Q : Theory Coin Obs, Desiderata setup Q := by
  rintro ⟨Q, hSB, hReg, hTP⟩
  exact hReg univ (hTue .B) ⟨.T, mem_univ _, by rw [count_hTue]; simp⟩ (forced hSB hTP).2

/-- Post II's intermediate values: Monday inherits Sunday's `1/2` (total probability over the
certain observation `wake`), and `Q(room A | awake) = 1`. -/
theorem monday_values {Q : Theory Coin Obs} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) :
    Q {.H} hMon / Q univ hMon = 1 / 2 ∧ Q univ (hTue .A) / Q univ hMon = 1 := by
  obtain ⟨hQ1, hdis, hLTP⟩ := hTP
  have hm : ∀ E, Q E hMon = Q E hSun := fun E => by
    have a := hLTP E {hMon} (isPartitionOn_hMon E)
    have b := hLTP E {hSun} (isPartitionOn_hSun E)
    rw [sum_singleton] at a b; rw [a, b]
  have hQ0 : Q univ hSun = 1 := by
    rw [← hm, ← hQ1]; simpa using hLTP univ {hMon} (isPartitionOn_hMon univ)
  refine ⟨?_, ?_⟩
  · rw [hm, hm, hQ0, hSB hSun nonAnthropic_hSun ⟨.H, by rw [count_hSun]; omega⟩, hQ0]
    simp only [Setup.bayes, Setup.evidence, Setup.occurs, count_hSun, prior_eq, Coin.sum_eq,
      sum_singleton]
    norm_num
  · rw [hm, hQ0, (forced hSB ⟨hQ1, hdis, hLTP⟩).1]; simp

/-! ### Each pair of desiderata is satisfiable

So the theorem is not vacuous: dropping any one desideratum leaves a satisfiable pair. -/

/-- **Simple Bayes + regularity, without total probability**: the outsider's probabilities
`P(h₁) = 1`, `P(h₂) = 1/2` (Armstrong's footnote) sum to `3/2`. -/
theorem outsider_pair :
    SimpleBayes setup (outsider setup) ∧ Regular setup (outsider setup) ∧
      outsider setup univ (hTue .A) + outsider setup univ (hTue .B) = 3 / 2 := by
  refine ⟨simpleBayes_outsider _, regular_outsider _, ?_⟩
  have h1 := evidence_hTue_A; have h2 := evidence_hTue_B
  simp only [Setup.evidence] at h1 h2
  simp only [outsider, h1, h2]; norm_num

theorem through_eq (a : Coin → Side → ℝ) (c : Coin) (h : List Obs) :
    setup.through a c h = ∑ r ∈ occupants c, if h <+: hTue r then a c r else 0 := rfl

/-- The theory that puts tails-Beauty in room `A` for sure. -/
noncomputable def roomA : Theory Coin Obs :=
  setup.streamTheory fun _ r => if r = .A then 1 / 2 else 0

/-- **Simple Bayes + total probability, without regularity**: `roomA` satisfies both and gives
`Q(h₂) = 0` to a possible history. -/
theorem roomA_pair :
    SimpleBayes setup roomA ∧ TotalProbability setup roomA ∧ roomA univ (hTue .B) = 0 := by
  have hZ : ∑ c, setup.through (fun _ r => if r = .A then (1 / 2 : ℝ) else 0) c [] = 1 := by
    simp [through_eq, Coin.sum_eq]; norm_num
  refine ⟨Setup.simpleBayes_streamTheory fun h hna hp => ?_,
    Setup.totalProbability_streamTheory _ (by rw [hZ]; norm_num), ?_⟩
  · rcases possible_iff.1 hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_nil]; omega), prior_eq]
      cases c <;> simp [through_eq]
    · refine ⟨1, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_hSun]; omega), prior_eq]
      cases c <;> simp [through_eq]
    · exact absurd hna not_nonAnthropic_hMon
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_hTue, prior_eq]
      cases c <;> simp [through_eq]
    · refine ⟨0, fun c => ?_⟩
      cases c <;> simp [through_eq]
  · simp [roomA, Setup.streamTheory, Theory.ofWeights, through_eq, Coin.sum_eq]

/-! ### Standard SIA -/

theorem sia_hSun : setup.sia {.H} hSun = 1 / 2 := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hSun, prior_eq]; norm_num

theorem sia_hMon : setup.sia {.H} hMon = 1 / 3 := by
  simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hMon_H, count_hMon_T, prior_eq]
  norm_num

/-- **SIA breaks the martingale from Sunday to Monday** (Armstrong: "SIA breaks the law of
total probability and the martingale from Sunday to Monday"): waking is certain, so any theory
with total probability has the same conditional on Sunday and on Monday, but SIA's are `1/2`
and `1/3`. No regularity is needed. -/
theorem no_theory_with_sia_conditionals :
    ¬ ∃ Q : Theory Coin Obs, TotalProbability setup Q ∧
      ∀ E, ∀ h ∈ [hSun, hMon], Q E h = setup.sia E h * Q univ h := by
  rintro ⟨Q, ⟨hQ1, -, hLTP⟩, hsia⟩
  have hm : ∀ E, Q E hMon = Q E hSun := fun E => by
    have a := hLTP E {hMon} (isPartitionOn_hMon E)
    have b := hLTP E {hSun} (isPartitionOn_hSun E)
    rw [sum_singleton] at a b; rw [a, b]
  have hQ0 : Q univ hSun = 1 := by
    have b := hLTP univ {hSun} (isPartitionOn_hSun univ); rwa [sum_singleton, hQ1] at b
  have e1 := hsia {.H} hSun (by simp)
  have e2 := hsia {.H} hMon (by simp)
  rw [hm, hm, hQ0, sia_hMon] at e2
  rw [hQ0, sia_hSun] at e1
  rw [e1] at e2; norm_num at e2

/-! ### The setup is the temporal experiment

`setup` was built with `Setup.ofSplit`. Its data are those of `Problems.Duplication.dup`. -/

/-- The history of a stage of `dup`. -/
def hist : Stage → List Obs
  | .sun => hSun
  | .mon _ => hMon
  | .tue r => hTue r

theorem stream_eq (c : Coin) (s : Stage) : stream dup dup.memory c s = hist s := by
  cases s <;> rfl

theorem recall_eq (c : Coin) (s : Stage) : dup.recall c s = hist s := stream_eq c s

/-- The lives of the setup are the streams of the threads. -/
theorem life_eq_stream (c : Coin) (r : Side) :
    setup.life c r = stream dup dup.memory c (.tue r) := rfl

/-- The agents of the setup are the threads of the experiment. -/
theorem threads_eq (c : Coin) : threads dup dup.memory c = (occupants c).image Stage.tue := by
  cases c <;> decide

/-- **Armstrong's count is the number of stages that remember the history.** -/
theorem count_eq_stageCount (c : Coin) {h : List Obs} (hh : h ≠ []) :
    setup.count c h = stageCount dup c h := by
  by_cases h1 : h = hSun
  · subst h1; cases c <;> decide
  by_cases h2 : h = hMon
  · subst h2; cases c <;> decide
  by_cases h3 : h = hTue .A
  · subst h3; cases c <;> decide
  by_cases h4 : h = hTue .B
  · subst h4; cases c <;> decide
  have hl : ¬ 0 < setup.count c h := fun hc => by
    rcases count_pos_iff.1 hc with h | h | h | h | ⟨-, h⟩ <;> contradiction
  have hr : ∀ s, dup.recall c s ≠ h := fun s => by
    rw [recall_eq]
    rintro rfl
    rcases s with _ | r | r
    · exact h1 rfl
    · exact h2 rfl
    · cases r
      · exact h3 rfl
      · exact h4 rfl
  rw [stageCount, Finset.filter_false_of_mem (fun s _ => hr s), card_empty]
  omega

/-- **The setup's SIA is SIA over stages** (`Problems.sia`), at every nonempty history. -/
theorem sia_eq (E : Finset Coin) {h : List Obs} (hh : h ≠ []) :
    setup.sia E h = ((Problems.sia dup E h : ℚ) : ℝ) := by
  simp only [Setup.sia, Problems.sia, count_eq_stageCount _ hh, prior_eq, Duplication.prior_eq]
  push_cast
  rfl

/-! ### Where stream theories sit: bridges that are sure to continue

`sureTheory b` reads the bridge `b` on the threads, as `rho` and `cred` do: the weight of the
program "follow Sunday's Beauty into room `r` and output her whole life" is `b.sel c (tue r)`. -/

/-- The theory of a bridge read on threads: `Q(E, h) ∝ rho E h`. -/
noncomputable def sureTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rho dup dup.memory b {c} h : ℚ) : ℝ)

/-- The stream weight of a single world is the weight through the lives of the setup. -/
theorem rho_singleton (b : Bridge Coin Stage) (c : Coin) (h : List Obs) :
    ((rho dup dup.memory b {c} h : ℚ) : ℝ) =
      setup.through (fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ)) c h := by
  rw [rho, sum_singleton, threads_eq, sum_image (fun _ _ _ _ h => Stage.tue.inj h), through_eq]
  simp only [stream_eq, hist, Duplication.prior_eq, prior_eq]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

/-- **A sure-to-continue bridge is a stream theory of the setup**, with weight
`p(c) · b.sel c (tue r)` on the life of the copy in room `r`. -/
theorem sureTheory_eq_streamTheory (b : Bridge Coin Stage) :
    sureTheory b = setup.streamTheory fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ) := by
  unfold sureTheory Setup.streamTheory
  congr 1
  funext c h
  exact rho_singleton b c h

theorem sum_rho_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rho dup dup.memory b {c} h : ℚ) : ℝ) = ((rho dup dup.memory b E h : ℚ) : ℝ) := by
  simp only [rho, sum_singleton]
  push_cast
  rfl

section Sure

variable {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
include hb

theorem sureWeight_pos :
    ∀ c, ∀ r ∈ setup.present c, 0 < setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ) := by
  intro c r hr
  refine mul_pos (setup.prior_pos c) ?_
  have : Stage.tue r ∈ threads dup dup.memory c := by
    rw [threads_eq]; exact mem_image_of_mem _ hr
  exact_mod_cast hb c _ this

theorem sum_rho_nil_ne_zero : ∑ c, ((rho dup dup.memory b {c} [] : ℚ) : ℝ) ≠ 0 := by
  simp only [rho_singleton]
  exact (Setup.sum_through_nil_pos (sureWeight_pos hb) ⟨.H, by simp⟩).ne'

/-- **A sure-to-continue bridge satisfies total probability**: its weights are on complete
lives, and a life passes through exactly one member of a partition. -/
theorem totalProbability_sureTheory : TotalProbability setup (sureTheory b) := by
  rw [sureTheory_eq_streamTheory]
  refine Setup.totalProbability_streamTheory _ ?_
  have := sum_rho_nil_ne_zero hb
  simpa only [rho_singleton] using this

/-- **A sure-to-continue bridge with positive weights is regular.** -/
theorem regular_sureTheory : Regular setup (sureTheory b) := by
  rw [sureTheory_eq_streamTheory]
  exact Setup.regular_streamTheory (sureWeight_pos hb) ⟨.H, by simp⟩

/-- **Every sure-to-continue bridge violates Simple Bayes** somewhere in Duplicate Sleeping
Beauty, whatever its (positive) weights; in particular every mixture of such bridges does
(`posOn_mix`). -/
theorem not_simpleBayes_sureTheory : ¬ SimpleBayes setup (sureTheory b) := fun h =>
  no_desiderata ⟨_, h, regular_sureTheory hb, totalProbability_sureTheory hb⟩

/-- The conditionals of `sureTheory` are the credences `cred` of `SOA/Problems`. -/
theorem sureTheory_div (E : Finset Coin) (h : List Obs) :
    sureTheory b E h / sureTheory b univ h = ((cred dup dup.memory b E h : ℚ) : ℝ) := by
  rw [sureTheory, ofWeights_div (sum_rho_nil_ne_zero hb), sum_rho_singleton, sum_rho_singleton,
    cred]
  push_cast
  rfl

end Sure

/-- A mixture of bridges with positive thread weights has positive thread weights. -/
theorem posOn_mix {b b' : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hb' : b'.PosOn dup dup.memory) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    (Bridge.mix x y b b').PosOn dup dup.memory := by
  intro c t ht
  have h1 := hb c t ht
  have h2 := hb' c t ht
  simp only [Bridge.mix]
  rcases hx.lt_or_eq with hx' | rfl
  · have := mul_pos hx' h1
    have := mul_nonneg hy h2.le
    linarith
  · have hy' : 0 < y := by linarith
    have := mul_pos hy' h2
    linarith

theorem census_posOn : (census dup dup.memory).PosOn dup dup.memory := census_calibrated.1

theorem address_posOn : (address : Bridge Coin Stage).PosOn dup dup.memory :=
  fun _ _ _ => one_pos

theorem bayes_H_hTue_A : setup.bayes {.H} (hTue .A) = 1 / 2 := by
  simp [Setup.bayes, evidence_hTue_A, occurs_hTue, prior_eq]

theorem bayes_H_hSun : setup.bayes {.H} hSun = 1 / 2 := by
  simp only [Setup.bayes, Setup.evidence, Setup.occurs, count_hSun, prior_eq, Coin.sum_eq,
    sum_singleton]
  norm_num

/-- **The census (SSA) breaks Simple Bayes on Tuesday**: after seeing room `A` it gives heads
`2/3`, where Simple Bayes gives `1/2`. (Armstrong: "SSA typically [...] breaks simple Bayes on
Tuesday (it is fully martingale consistent).") -/
theorem census_tuesday :
    sureTheory (census dup dup.memory) {.H} (hTue .A) /
        sureTheory (census dup dup.memory) univ (hTue .A) = 2 / 3 ∧
      setup.bayes {.H} (hTue .A) = 1 / 2 := by
  refine ⟨?_, bayes_H_hTue_A⟩
  rw [sureTheory_div census_posOn,
    cred_tue_A_of_calibrated census_calibrated.1 census_calibrated.2.1 census_calibrated.2.2]
  norm_num

/-- **The census keeps Simple Bayes on Sunday**: `Q(H | h₀) = 1/2`. -/
theorem census_sunday :
    sureTheory (census dup dup.memory) {.H} hSun / sureTheory (census dup dup.memory) univ hSun
      = 1 / 2 := by
  rw [sureTheory_div census_posOn]
  have := census_calibrated.2.1
  rw [Calibrated] at this
  rw [this]; norm_num

/-- **Regularity + total probability, without Simple Bayes**: the census. -/
theorem census_pair :
    Regular setup (sureTheory (census dup dup.memory)) ∧
      TotalProbability setup (sureTheory (census dup dup.memory)) ∧
      ¬ SimpleBayes setup (sureTheory (census dup dup.memory)) :=
  ⟨regular_sureTheory census_posOn, totalProbability_sureTheory census_posOn,
    not_simpleBayes_sureTheory census_posOn⟩

/-- **The backward slot bridge breaks Simple Bayes on Sunday**: weight one on each complete
life gives the untossed fair coin `1/3`. (Armstrong: "SIA over full future histories breaks
simple Bayes on Sunday, giving `1/3` probability to Heads for a fair coin that is not yet
tossed".) After the label it agrees with Simple Bayes. -/
theorem address_sunday :
    sureTheory address {.H} hSun / sureTheory address univ hSun = 1 / 3 ∧
      setup.bayes {.H} hSun = 1 / 2 ∧
      sureTheory address {.H} (hTue .A) / sureTheory address univ (hTue .A) = 1 / 2 := by
  refine ⟨?_, bayes_H_hSun, ?_⟩
  · rw [sureTheory_div address_posOn, cred_sun_address]; norm_num
  · rw [sureTheory_div address_posOn, cred_tue_A_address]; norm_num

/-! ### Where stream theories sit: bridges that may stop

`haltTheory b` reads the bridge on every stage, as `rhoAll` and `credAll` do: `b.sel c s` is the
weight of the program that outputs the stream of stage `s` and then ends. -/

/-- The theory of a bridge that may stop at any stage: `Q(E, h) ∝ rhoAll E h`. -/
noncomputable def haltTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ)

theorem sum_rhoAll_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ) =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ) := by
  simp only [rhoAll, sum_singleton]
  push_cast
  rfl

/-- The value of `haltTheory`. -/
theorem haltTheory_apply (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    haltTheory b E h =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ) / ((rhoAll dup dup.memory b univ [] : ℚ) : ℝ) := by
  rw [haltTheory, Theory.ofWeights, sum_rhoAll_singleton, sum_rhoAll_singleton]

/-- For a bridge that never stops the two readings agree. -/
theorem haltTheory_eq_sureTheory {b : Bridge Coin Stage} (hb : b.LeafOnly dup dup.memory) :
    haltTheory b = sureTheory b := by
  unfold haltTheory sureTheory
  congr 1
  funext c h
  rw [rhoAll_eq_rho dup dup.memory hb]

theorem sum_stages_H (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .H, f s = f .sun + f (.mon .A) + f (.tue .A) := by
  change ∑ s ∈ ({.sun, .mon .A, .tue .A} : Finset Stage), f s = _
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

theorem sum_stages_T (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .T, f s =
      f .sun + f (.mon .A) + f (.mon .B) + f (.tue .A) + f (.tue .B) := by
  change ∑ s ∈ ({.sun, .mon .A, .mon .B, .tue .A, .tue .B} : Finset Stage), f s = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide)]
  ring

/-- The total weight of a bridge that may stop. -/
theorem rhoAll_univ_nil (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ [] =
      1 / 2 * (b.sel .H .sun + b.sel .H (.mon .A) + b.sel .H (.tue .A)) +
      1 / 2 * (b.sel .T .sun + b.sel .T (.mon .A) + b.sel .T (.mon .B) + b.sel .T (.tue .A) +
        b.sel .T (.tue .B)) := by
  simp only [rhoAll, Coin.sum_eq, sum_stages_H, sum_stages_T, List.nil_prefix, ite_true,
    Duplication.prior_eq]

/-- The weight that reaches Tuesday. -/
theorem rhoAll_univ_hTue (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ (hTue .A) + rhoAll dup dup.memory b univ (hTue .B) =
      1 / 2 * b.sel .H (.tue .A) + 1 / 2 * (b.sel .T (.tue .A) + b.sel .T (.tue .B)) := by
  have e : ∀ (r : Side) (s : Stage), (hTue r <+: hist s) = (s = .tue r) := by
    intro r s
    cases r <;> rcases s with _ | r' | r' <;> (try cases r') <;> simp [hist]
  simp only [rhoAll, Coin.sum_eq, sum_stages_H, sum_stages_T, stream_eq, e,
    Duplication.prior_eq, reduceCtorEq, ite_false, ite_true, Stage.tue.injEq]
  ring

/-- **A bridge satisfies Armstrong's law of total probability iff it never stops.** For a
nonnegative bridge of Duplicate Sleeping Beauty with nonzero total weight: total probability
holds exactly when no weight is on a stage that is not the end of a life (Sunday's Beauty, or a
copy on Monday). The weight on such stages is the semimeasure defect of the stream weight, and
it is what `h₁`, `h₂` fail to exhaust.

This is the defect statement and close to definitional: weights on the nodes of a tree sum
over the leaves to the total iff no nonnegative weight sits on an inner node. The forward
direction uses the partition by the room labels only. It is proved for this experiment, not for
a general `Experiment`. -/
theorem totalProbability_haltTheory_iff {b : Bridge Coin Stage} (hn : b.Nonneg)
    (hZ : rhoAll dup dup.memory b univ [] ≠ 0) :
    TotalProbability setup (haltTheory b) ↔ b.LeafOnly dup dup.memory := by
  constructor
  · rintro ⟨-, -, hLTP⟩
    have h := hLTP univ _ (isPartitionOn_rooms univ)
    rw [sum_pair (by decide), haltTheory_apply, haltTheory_apply, haltTheory_apply, ← add_div,
      div_left_inj₀ (by exact_mod_cast hZ)] at h
    have h' : rhoAll dup dup.memory b univ (hTue .A) + rhoAll dup dup.memory b univ (hTue .B) =
        rhoAll dup dup.memory b univ [] := by exact_mod_cast h
    rw [rhoAll_univ_hTue, rhoAll_univ_nil] at h'
    have n1 := hn .H .sun
    have n2 := hn .H (.mon .A)
    have n3 := hn .T .sun
    have n4 := hn .T (.mon .A)
    have n5 := hn .T (.mon .B)
    intro c s hs hnt
    cases c
    · rcases s with _ | r | r
      · linarith
      · cases r
        · linarith
        · exact absurd hs (by decide)
      · cases r
        · exact absurd (show Stage.tue .A ∈ threads dup dup.memory .H by decide) hnt
        · exact absurd hs (by decide)
    · rcases s with _ | r | r
      · linarith
      · cases r <;> linarith
      · cases r
        · exact absurd (show Stage.tue .A ∈ threads dup dup.memory .T by decide) hnt
        · exact absurd (show Stage.tue .B ∈ threads dup dup.memory .T by decide) hnt
  · intro hb
    rw [haltTheory_eq_sureTheory hb, sureTheory_eq_streamTheory]
    refine Setup.totalProbability_streamTheory _ ?_
    have hZ' : ∑ c, ((rhoAll dup dup.memory b {c} [] : ℚ) : ℝ) ≠ 0 := by
      rw [sum_rhoAll_singleton]; exact_mod_cast hZ
    simpa only [rhoAll_eq_rho dup dup.memory hb, rho_singleton] using hZ'

/-! ### The forward slot bridge -/

/-- The forward slot bridge's weight on each world and history. -/
theorem rhoAll_forward :
    (rhoAll dup dup.memory forwardAddress {.H} [] = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} [] = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hSun = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} hSun = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hMon = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} hMon = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .A) = 1 / 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .B) = 0 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .B) = 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

theorem rhoAll_nonneg {b : Bridge Coin Stage} (hb : b.Nonneg) (E : Finset Coin)
    (h : List Obs) : 0 ≤ rhoAll dup dup.memory b E h :=
  Finset.sum_nonneg fun c _ => mul_nonneg (by norm_num) <| Finset.sum_nonneg fun s _ => by
    split_ifs
    exacts [hb c s, le_rfl]

theorem forward_nonneg : (forwardAddress : Bridge Coin Stage).Nonneg := by
  intro c s
  cases c <;> rcases s with _ | r | r <;> simp [forwardAddress]

theorem rhoAll_forward_univ_nil : rhoAll dup dup.memory forwardAddress univ [] = 2 := by
  decide +kernel

/-- The forward slot bridge stops: on heads, the program for room `B` ends after Sunday. -/
theorem not_leafOnly_forward : ¬ (forwardAddress : Bridge Coin Stage).LeafOnly dup dup.memory :=
  fun h => absurd (h .H .sun (by decide) (by decide)) (by simp [forwardAddress])

/-- **The forward slot bridge's probability of waking is `3/4`**, and its Tuesday histories
get `1/2` and `1/4`: a quarter of the weight ends on Sunday. -/
theorem haltTheory_forward_monday :
    haltTheory forwardAddress univ hSun = 1 ∧ haltTheory forwardAddress univ hMon = 3 / 4 ∧
      haltTheory forwardAddress univ (hTue .A) = 1 / 2 ∧
      haltTheory forwardAddress univ (hTue .B) = 1 / 4 := by
  obtain ⟨-, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  simp only [haltTheory_apply, rhoAll_forward_univ_nil]
  simp only [rhoAll, Coin.sum_eq, sum_singleton] at a1 a2 b1 b2 c1 c2 d1 d2 ⊢
  rw [a1, a2, b1, b2, c1, c2, d1, d2]
  norm_num

/-- **Simple Bayes + regularity, without total probability, as a stream theory**: the forward
slot bridge (follow Sunday's Beauty to a room; halt if the room is empty). It reproduces Simple
Bayes at every non-anthropic history and gives every possible event positive probability. It
is not certain of waking, and that is the failure of total probability.

It is the census theory of Armstrong's inert-duplicate problem
(`haltTheory_forward_eq_inert_census`), which he describes as "redefining the problem to be a
different problem": the theory attacks "not [...] the mutual exclusivity of `h₁` and `h₂`, but
the exhaustiveness". Here the quarter of the weight that ends on Sunday is on a stream no agent
of Duplicate Sleeping Beauty has. -/
theorem forward_pair :
    SimpleBayes setup (haltTheory forwardAddress) ∧ Regular setup (haltTheory forwardAddress) ∧
      ¬ TotalProbability setup (haltTheory forwardAddress) := by
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  refine ⟨simpleBayes_ofWeights fun h hna hp => ?_, regular_ofWeights (fun c h => ?_)
    (fun c h hc => ?_) ⟨.H, by rw [count_nil]; omega⟩, fun h => not_leafOnly_forward
      ((totalProbability_haltTheory_iff forward_nonneg
        (by rw [rhoAll_forward_univ_nil]; norm_num)).1 h)⟩
  · rcases possible_iff.1 hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_nil]; omega), prior_eq]
      cases c <;> simp [z1, z2]
    · refine ⟨2, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_hSun]; omega), prior_eq]
      cases c <;> simp [a1, a2]
    · exact absurd hna not_nonAnthropic_hMon
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_hTue, prior_eq]
      cases c <;> simp [c1, c2]
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_hTue, prior_eq]
      cases c <;> simp [d1, d2]
  · exact_mod_cast rhoAll_nonneg forward_nonneg {c} h
  · rcases count_pos_iff.1 hc with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
    · cases c <;> simp [z1, z2]
    · cases c <;> simp [a1, a2]
    · cases c <;> simp [b1, b2]
    · cases c <;> simp [c1, c2]
    · simp [d2]

/-- **The forward slot bridge's conditionals in heads are SIA's at every history of the
experiment**: Sunday, Monday, and both Tuesday labels (`1/2`, `1/3`, `1/2`, `0`). -/
theorem haltTheory_forward_div_eq_sia :
    ∀ h ∈ ([hSun, hMon, hTue .A, hTue .B] : List (List Obs)),
      haltTheory forwardAddress {.H} h / haltTheory forwardAddress univ h =
        setup.sia {.H} h := by
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  have hZ : ∑ c, ((rhoAll dup dup.memory forwardAddress {c} [] : ℚ) : ℝ) ≠ 0 := by
    rw [Coin.sum_eq, z1, z2]; norm_num
  intro h hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
  rw [haltTheory, ofWeights_div hZ]
  rcases hh with rfl | rfl | rfl | rfl
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hSun, DSB.prior_eq, a1, a2]; norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hMon_H, count_hMon_T, DSB.prior_eq,
      b1, b2]
    norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, c1, c2]; simp
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, d1, d2]; simp

/-- The backward slot bridge with no weight off the threads: one for each complete life. -/
def backwardAddress : Bridge Coin Stage :=
  ⟨fun _ s => match s with
    | .tue _ => 1
    | _ => 0⟩

theorem leafOnly_backwardAddress : backwardAddress.LeafOnly dup dup.memory := by
  intro c s hs hn
  rcases s with _ | r | r
  · rfl
  · rfl
  · exfalso
    cases c <;> cases r <;> revert hs hn <;> decide

/-- Non-vacuity of the "never stops" side of `totalProbability_haltTheory_iff`. -/
example : TotalProbability setup (haltTheory backwardAddress) :=
  (totalProbability_haltTheory_iff
    (fun c s => by rcases s with _ | r | r <;> simp [backwardAddress])
    (by rw [rhoAll_univ_nil]; norm_num [backwardAddress])).2 leafOnly_backwardAddress

/-- Every theory of a bridge of Duplicate Sleeping Beauty, stopping or not, fails one of the
three desiderata. -/
theorem not_desiderata_haltTheory (b : Bridge Coin Stage) : ¬ Desiderata setup (haltTheory b) :=
  fun h => no_desiderata ⟨_, h⟩

end DSB

/-! ## Bridges that may stop are mixtures of stage streams (`SOA/Stream`)

`Problems.ofReal_rho_eq_mixture` writes the stream weight of a sure-to-continue bridge as a
`Stream.mixture` of the threads' streams. The same holds for a bridge that may stop, with the
streams of all stages: the stream of a stage that is not a leaf is a hypothesis under which the
observations end early. -/

section StreamMixture

open scoped ENNReal

variable {W' S' α' : Type*} [DecidableEq S'] [DecidableEq α'] (X : Experiment W' S' α')
  (L : W' → Lineage S')

/-- The prior weight of the stream of a stage under a bridge that may stop there. -/
noncomputable def stageWeight (b : Bridge W' S') (i : W' × S') : ℝ≥0∞ :=
  if i.2 ∈ X.stages i.1 then ENNReal.ofReal (X.prior i.1 * b.sel i.1 i.2 : ℚ) else 0

/-- **The stream weight of a bridge that may stop is a stream mixture** of the streams of the
stages, in the sense of `SOA/Stream/Mixture.lean`. -/
theorem ofReal_rhoAll_eq_mixture [Fintype W'] [Fintype S'] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W' S'} (hb : b.Nonneg) (h : List α') :
    ENNReal.ofReal (rhoAll X L b univ h : ℚ) =
      SOA.Stream.mixture (stageWeight X b) (threadHypothesis X L) h := by
  rw [SOA.Stream.mixture, tsum_fintype, Fintype.sum_prod_type, rhoAll]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (by exact_mod_cast hp w)
    (Finset.sum_nonneg fun t _ => by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (by exact_mod_cast hp w)
    (by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t => t ∈ X.stages w)]
  have hz : ∑ t ∈ univ.filter (fun t => ¬ t ∈ X.stages w),
      stageWeight X b (w, t) * threadHypothesis X L (w, t) h = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [stageWeight, (Finset.mem_filter.1 ht).2]
  rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [stageWeight, ht, ite_true, threadHypothesis]
  split_ifs <;> simp

end StreamMixture

/-- The forward slot bridge of Duplicate Sleeping Beauty as a stream mixture. -/
example (h : List Duplication.Obs) :
    ENNReal.ofReal (rhoAll Duplication.dup Duplication.dup.memory Duplication.forwardAddress
      univ h : ℚ) =
      SOA.Stream.mixture (stageWeight Duplication.dup Duplication.forwardAddress)
        (threadHypothesis Duplication.dup Duplication.dup.memory) h :=
  ofReal_rhoAll_eq_mixture _ _ (fun _ => by norm_num [Duplication.dup]) DSB.forward_nonneg h

/-! ## Post I: without duplication, Simple Bayes is consistent, and it is SIA -/

namespace Setup

variable [DecidableEq α] {S : Setup W O α}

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
    regular_streamTheory hpos hne,
    totalProbability_streamTheory _ (sum_through_nil_pos hpos hne).ne'⟩
  rw [through_prior_of_noDuplication hS, count_eq_occurs hna, one_mul]

/-- **Post I, the identification half.** Without duplication the conditionals of this theory
are SIA's at every possible history, anthropic or not. -/
theorem siaStream_cond (hS : S.NoDuplication) {h : List α} (hp : S.Possible h) (E : Finset W) :
    S.siaStream E h / S.siaStream univ h = S.sia E h := by
  have hT : ∑ w, S.through (fun w _ => S.prior w) w [] ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hp
    obtain ⟨o, ho, -⟩ := (S.coherent w₀ h).1 hw₀
    exact (sum_through_nil_pos (fun w _ _ => S.prior_pos w) ⟨w₀, o, ho⟩).ne'
  rw [siaStream, streamTheory, ofWeights_div hT]
  simp only [through_prior_of_noDuplication hS, sia]

end Setup

/-- **Creation instead of duplication.** As Duplicate Sleeping Beauty, except that on tails the
room-`B` occupant is a *new* agent, not a copy: she has no Sunday. -/
noncomputable def birth : Setup Coin Side Duplication.Obs :=
  Setup.ofLives (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    DSB.occupants (fun _ r => if r = .A then Duplication.hTue .A else [.wake, .room .B])

/-- **Armstrong: "Giving birth or creating new agents is not a problem."** The same coin, rooms
and labels as Duplicate Sleeping Beauty, with the copy replaced by a new agent, and all three
desiderata hold. -/
theorem desiderata_birth : ∃ Q, Desiderata birth Q :=
  ⟨_, Setup.desiderata_siaStream (Setup.noDuplication_ofLives _ _ _ _ _)
    ⟨.H, .A, by simp [birth, Setup.ofLives]⟩⟩

/-! ## A sharpening: uniform branching escapes the impossibility -/

namespace Setup

variable [DecidableEq α]

/-- **Uniform duplication is harmless.** If every world splits into the same number `k ≥ 1` of
agents, who share their history up to the split, the census theory (each agent of `w` weighs
`p(w)/k`) satisfies all three desiderata. So Armstrong's impossibility uses a duplication whose
branching *differs between worlds*. This sharpens post II's "no reasonable probability theory
can stay consistent across a duplication event"; it does not contradict it, since that claim
is about some duplication event, not every one. -/
theorem desiderata_census_ofSplit [DecidableEq W] (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) (d k : ℕ)
    (hk : ∀ w, (present w).card = k) (hk0 : k ≠ 0)
    (hsplit : ∀ w, ∀ o ∈ present w, ∀ o' ∈ present w, (life w o).take d = (life w o').take d) :
    Desiderata (ofSplit prior prior_pos sum_prior present life d)
      ((ofSplit prior prior_pos sum_prior present life d).streamTheory fun w _ => prior w / k) := by
  set S := ofSplit prior prior_pos sum_prior present life d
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
    regular_streamTheory hpos ⟨w₀, hne w₀⟩,
    totalProbability_streamTheory _ (sum_through_nil_pos hpos ⟨w₀, hne w₀⟩).ne'⟩
  by_cases hd : h.length ≤ d
  · refine ⟨1, fun w => ?_⟩
    rw [hthrough, one_mul]
    by_cases hex : ∃ o ∈ present w, h <+: life w o
    · obtain ⟨o, ho, hpre⟩ := hex
      have hall : (present w).filter (fun o => h <+: life w o) = present w := by
        refine filter_true_of_mem fun o' ho' => ?_
        have := List.prefix_take_iff.2 ⟨hpre, hd⟩
        rw [hsplit w o ho o' ho'] at this
        exact (List.prefix_take_iff.1 this).1
      have hocc : S.occurs w h = 1 := occurs_eq_one ((S.coherent w h).2 ⟨o, ho, hpre⟩)
      rw [hall, hk w, hocc, hpr]; field_simp
    · have hocc : S.occurs w h = 0 := ite_eq_right fun hc => hex ((S.coherent w h).1 hc)
      rw [filter_false_of_mem fun o ho hpre => hex ⟨o, ho, hpre⟩, hocc]; simp
  · refine ⟨1 / k, fun w => ?_⟩
    rw [hthrough, ← count_eq_occurs hna]
    have : S.count w h = ((present w).filter fun o => h <+: life w o).card := by
      simp [S, ofSplit, hd]
    rw [this, hpr]; ring

end Setup

/-- Observations for the variants below: Sunday, waking, a room label from any type of rooms,
and a reveal of the coin. -/
inductive VObs (R : Type) where
  /-- Sunday, before the duplication. -/
  | sunday
  /-- Waking on Monday. -/
  | awake
  /-- Being told the room on Tuesday. -/
  | room (r : R)
  /-- Being shown the coin. -/
  | reveal (c : Coin)
  deriving DecidableEq

/-- **Symmetric duplication.** Fair coin; in *both* worlds Beauty is duplicated after Sunday
into rooms `A` and `B`; on Tuesday each copy learns her room and the coin. -/
noncomputable def symmetric : Setup Coin Side (VObs Side) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun _ => univ) (fun c r => [.sunday, .awake, .room r, .reveal c]) 1

/-- It is a genuine duplication: one agent on Sunday, two indistinguishable copies on Monday. -/
theorem symmetric_duplicates (c : Coin) :
    symmetric.count c [.sunday] = 1 ∧ symmetric.count c [.sunday, .awake] = 2 := by
  cases c <;> decide

/-- **Consistency across a duplication event with equal branching.** In symmetric duplication
the census theory satisfies Simple Bayes, regularity and total probability. -/
theorem desiderata_symmetric : ∃ Q, Desiderata symmetric Q :=
  ⟨_, Setup.desiderata_census_ofSplit _ _ _ _ _ 1 2 (fun _ => by decide)
    (by norm_num) (fun _ _ _ _ _ => rfl)⟩

/-! ### Armstrong's inert duplicates -/

open Duplication in
/-- **Inert duplication** (Armstrong's footnote: "duplicates that are created in the heads
world and immediately deleted"): as Duplicate Sleeping Beauty, but on heads a duplicate is also
made and immediately destroyed; it never sees more than Sunday. Observers: `some r` for the
copy in room `r`, `none` for the inert duplicate. -/
noncomputable def inert : Setup Coin (Option Side) Obs :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun c => match c with | .H => {some .A, none} | .T => {some .A, some .B})
    (fun _ o => match o with | some r => hTue r | none => hSun) 1

section Inert

open Duplication

/-- Inert duplication escapes the impossibility: the census theory satisfies all three
desiderata (both worlds now branch into two). -/
theorem desiderata_inert :
    Desiderata inert (inert.streamTheory fun c _ => inert.prior c / 2) := by
  refine Setup.desiderata_census_ofSplit (k := 2) _ _ _ _ _ 1 (fun c => ?_) (by norm_num) ?_
  · cases c <;> decide
  · intro c o ho o' ho'
    cases c <;> simp only [mem_insert, mem_singleton] at ho ho' <;>
      rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> rfl

theorem inert_count_hTue_A (c : Coin) : inert.count c (hTue .A) = 1 := by cases c <;> decide

theorem inert_count_hTue_B_H : inert.count .H (hTue .B) = 0 := by decide

theorem inert_count_hTue_B_T : inert.count .T (hTue .B) = 1 := by decide

theorem inert_count_hSun (c : Coin) : inert.count c hSun = 1 := by cases c <;> decide

/-- **What the desiderata force under inert duplication**: `Q(h₁)/2 + Q(h₂) = 1/2`. -/
theorem inert_constraint {Q : Theory Coin Obs} (hQ : Desiderata inert Q) :
    Q univ (hTue .A) / 2 + Q univ (hTue .B) = 1 / 2 := by
  obtain ⟨hSB, -, hQ1, -, hLTP⟩ := hQ
  have hpartT : inert.IsPartitionOn {.T} {hTue .A, hTue .B} := by
    refine ⟨by decide, fun c hc o ho => ?_⟩
    rw [mem_singleton] at hc; subst hc
    simp only [inert, Setup.ofSplit, mem_insert, mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact ⟨hTue .A, by simp, List.prefix_rfl⟩
    · exact ⟨hTue .B, by simp, List.prefix_rfl⟩
  have hpart0 : inert.IsPartitionOn univ {hSun} := by
    refine ⟨by simp, fun c _ o ho => ⟨hSun, mem_singleton_self _, ?_⟩⟩
    cases c <;> simp only [inert, Setup.ofSplit, mem_insert, mem_singleton] at ho <;>
      rcases ho with rfl | rfl <;> decide
  have hna : ∀ r, inert.NonAnthropic (hTue r) := fun r c => by
    cases r
    · rw [inert_count_hTue_A]
    · cases c <;> simp [inert_count_hTue_B_H, inert_count_hTue_B_T]
  have hpA : inert.Possible (hTue .A) := ⟨.T, by rw [inert_count_hTue_A]; omega⟩
  have hpB : inert.Possible (hTue .B) := ⟨.T, by rw [inert_count_hTue_B_T]; omega⟩
  have hp0 : inert.Possible hSun := ⟨.T, by rw [inert_count_hSun]; omega⟩
  have hna0 : inert.NonAnthropic hSun := fun c => (inert_count_hSun c).le
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  have hQ0 : Q univ hSun = 1 := by
    have := hLTP univ _ hpart0; rwa [sum_singleton, hQ1] at this
  have hT0 : Q {.T} [] = 1 / 2 := by
    have := hLTP {.T} _ (hpart0.mono (subset_univ _))
    rw [sum_singleton] at this
    rw [← this, hSB _ hna0 hp0, hQ0]
    simp only [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_hSun, hpr, Coin.sum_eq,
      sum_singleton]
    norm_num
  have hTA : Q {.T} (hTue .A) = 1 / 2 * Q univ (hTue .A) := by
    rw [hSB _ (hna _) hpA]
    simp only [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_hTue_A, hpr, Coin.sum_eq,
      sum_singleton]
    norm_num
  have hTB : Q {.T} (hTue .B) = Q univ (hTue .B) := by
    rw [hSB _ (hna _) hpB]
    simp [Setup.bayes, Setup.evidence, Setup.occurs, inert_count_hTue_B_H,
      inert_count_hTue_B_T, hpr, Coin.sum_eq]
  have := hLTP {.T} _ hpartT
  rw [sum_pair (by decide), hTA, hTB, hT0] at this
  linarith

/-- **Armstrong's footnote numbers are not consistent.** He writes: "the only reasonable
probability assignments are `Q(h₁) = 3/4`, `Q(h₂) = 1/4`, and the probability of being a dead
duplicate is `1/4`". These sum to `5/4`, and no theory satisfying the desiderata has the first
two. -/
theorem inert_not_three_quarters {Q : Theory Coin Obs} (hQ : Desiderata inert Q) :
    ¬ (Q univ (hTue .A) = 3 / 4 ∧ Q univ (hTue .B) = 1 / 4) := by
  rintro ⟨hA, hB⟩
  have := inert_constraint hQ
  rw [hA, hB] at this; norm_num at this

/-- The census theory under inert duplication gives `Q(h₁) = 1/2`, `Q(h₂) = 1/4`, leaving `1/4`
for the dead duplicate: Armstrong's `1/4` for the duplicate and for `h₂`, but `1/2` for `h₁`. -/
theorem inert_census_values :
    inert.streamTheory (fun c _ => inert.prior c / 2) univ (hTue .A) = 1 / 2 ∧
      inert.streamTheory (fun c _ => inert.prior c / 2) univ (hTue .B) = 1 / 4 := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  simp only [Setup.streamTheory, Theory.ofWeights, Setup.through, Coin.sum_eq, hpr]
  simp [inert, Setup.ofSplit]
  norm_num

end Inert

/-! ### The forward slot bridge is the inert-duplicate census -/

section ForwardIsInert

open Duplication DSB

/-- The weights of the forward slot bridge of Duplicate Sleeping Beauty are twice the weights of
the census of the inert-duplicate problem, at every world and history. -/
theorem forward_weight_eq_inert (c : Coin) (h : List Obs) :
    ((rhoAll dup dup.memory forwardAddress {c} h : ℚ) : ℝ) =
      2 * inert.through (fun c _ => inert.prior c / 2) c h := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  cases c
  · simp only [rhoAll, sum_singleton, sum_stages_H, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h1 : h <+: hSun <;> by_cases h2 : h <+: hTue .A <;> simp [h1, h2] <;> norm_num
  · simp only [rhoAll, sum_singleton, sum_stages_T, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h2 : h <+: hTue .A <;> by_cases h3 : h <+: hTue .B <;> simp [h2, h3] <;> norm_num

/-- **The forward slot bridge's theory of Duplicate Sleeping Beauty is the census theory of the
inert-duplicate problem**, the theory that satisfies all three desiderata there
(`desiderata_inert`). Armstrong on inert duplicates: "This 'works' (in as much as redefining the
problem to be a different problem can be considered to work) because they are not attacking the
mutual exclusivity of `h₁` and `h₂`, but the exhaustiveness. [...] That means that
`Q(h₁) + Q(h₂) < 1`, with some of the probability going to the dead duplicate." In Duplicate
Sleeping Beauty there is no dead duplicate: the forward slot bridge puts that weight on a
stream that ends on Sunday in the heads world, which no agent has. -/
theorem haltTheory_forward_eq_inert_census :
    haltTheory forwardAddress = inert.streamTheory (fun c _ => inert.prior c / 2) := by
  funext E h
  simp only [haltTheory, Setup.streamTheory, Theory.ofWeights, forward_weight_eq_inert, ← mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num)]

end ForwardIsInert

/-! ## Post II: SIA lets present choices move the credence in a past coin -/

/-- **Chosen world-size Sleeping Beauty** (post II: "on Sunday, Sleeping Beauty gets to choose
how many total duplicates of her would exist in the tails world, from one to a billion"): on
tails there are `n + 1` copies, in rooms `0, …, n`; on heads one, in room `0`. -/
noncomputable def chosen (n : ℕ) : Setup Coin (Fin (n + 1)) (VObs (Fin (n + 1))) :=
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
`n`; with one tails copy it stays `1/2`. -/
theorem chosen_sia_strictAnti :
    StrictAnti fun n => (chosen n).sia {.H} [.sunday, .awake] := by
  intro m n hmn
  simp only [chosen_sia_monday]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast Nat.add_lt_add_right hmn 2

theorem chosen_sia_monday_zero : (chosen 0).sia {.H} [.sunday, .awake] = 1 / 2 := by
  rw [chosen_sia_monday]; norm_num

/-- **A slip in post II.** "If she chooses a billion, the Monday probability of heads is
`1,000,000,000/1,000,000,001`, almost `1`." With `10⁹` tails copies, heads gets `1/(10⁹ + 1)`
and it is tails that gets `10⁹/(10⁹ + 1)`. -/
theorem chosen_sia_billion :
    (chosen (10 ^ 9 - 1)).sia {.H} [.sunday, .awake] = 1 / (10 ^ 9 + 1) ∧
      (chosen (10 ^ 9 - 1)).sia {.T} [.sunday, .awake] = 10 ^ 9 / (10 ^ 9 + 1) := by
  constructor
  · rw [chosen_sia_monday]; norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, chosen_count_monday_H,
      chosen_count_monday_T]
    have : (chosen (10 ^ 9 - 1)).prior = fun _ => 1 / 2 := rfl
    rw [this]; norm_num

end SOA.Papers.Armstrong.Impossibility
