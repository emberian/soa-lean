import Mathlib.Algebra.BigOperators.Field
import SOA.Problems.Duplication
import SOA.Papers.Armstrong.Stiemke

set_option autoImplicit false

/-!
# Armstrong's anthropic impossibility theorem, and when the desiderata can be met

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

Armstrong proves this for one problem, Duplicate Sleeping Beauty. This module proves it, and then
answers the question it raises for every finite deterministic setup: **exactly when can the three
desiderata be met?**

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
  A *probability* theory is moreover nonnegative (`∀ E h, 0 ≤ Q E h`).
* `Theory.ofWeights g`: the theory with unnormalised weight `g w h` on "world `w`, history
  `h`". `Setup.streamTheory a` (a weight on each complete life) is a special case.

## The characterisation

The *minimal lives* of a world (`Setup.minLives`) are its complete lives of which no other life
of that world is a proper prefix; its *inner* histories (`Setup.inner`) are their prefixes. A
weighting `v` of the minimal lives is *balanced* (`Setup.Balanced`) if on every non-anthropic
history `h` the weight of the minimal lives through `h` (`Setup.mass`) is the same in every world
in which `h` is inner.

* `exists_desiderata_iff`: **a setup admits a nonnegative theory satisfying Simple Bayes,
  regularity and total probability iff it has an agent and a strictly positive balanced
  weighting of its minimal lives.** Necessity (`balancedSolvable_of_desiderata`): total
  probability over all partitions forces `Q({w}, ·)` to be additive over the minimal lives
  (`singleton_eq_mass`, a cut argument on the tree of each world), and Simple Bayes makes
  `Q({w}, h) / p(w)` independent of `w` on non-anthropic `h`. Sufficiency
  (`desiderata_ofWeights_balancedWeight`): the theory `Setup.balancedWeight` puts `p(w) v` on the
  minimal lives, adds up along the tree, and is free on the histories that extend a minimal life,
  which no partition of that world can contain (`Setup.mem_inner_of_mem_partition`).
* `Setup.exists_desiderata_iff_not_certificate`: the dual, by Stiemke's theorem
  (`exists_pos_orthogonal_iff`, from Mathlib's Farkas lemma). The desiderata are unsatisfiable iff
  there is a **duplication-imbalance certificate** (`Setup.Certificate`): signed weights on the
  incidences "the non-anthropic history `h` is inner in world `w`", cancelling across worlds for
  each `h`, under which every minimal life collects a nonnegative total along its prefixes and
  some minimal life a positive one.

**The multiplier reading.** On a minimal life `ℓ` that is non-anthropic, balance says `v(w, ℓ)`
is one number `x_ℓ` for all worlds; on Sunday's history `g` (inner everywhere, every minimal
life through it) it says `∑_{ℓ minimal in w} x_ℓ` is the same in every world. With the room
labels as the minimal lives this is the system `∑_{f occurs in w} x_f = 1`, whose necessity for a
single family is `sum_occurs_mul_multiplier_eq_one`. One family is not enough for the converse:
`DSB.single_family_not_sufficient` (the Sunday family's system is solvable, the desiderata are
not). The balance condition ranges over all non-anthropic histories at once.

## The faithful characterisation

`Setup.LifeDesiderata a`: `a` is a positive weight on every agent (an atom "I am this agent of
this world"), and the theory it induces (`Setup.streamTheory a`, additive over every split of a
history into its continuations and its stopping point) satisfies the three desiderata.

* `Setup.lifeDesiderata_iff`: for a given positive `a`, the desiderata hold iff `a / p` is
  balanced over the agents' lives (`Setup.LifeBalanced`): on every non-anthropic `h`, the weight
  of the agents through `h` is the same in every world containing `h`.
* `Setup.exists_lifeDesiderata_iff`, `Setup.exists_lifeDesiderata_iff_not_certificate`: the
  positive-solution iff and its Stiemke dual (`Setup.LifeCertificate`). Both dualities are one
  theorem about leaf systems, `exists_leafBalanced_iff_not_certificate`.
* `Setup.exists_lifeDesiderata_iff_exists_desiderata`: without nested lives
  (`Setup.NoNestedLives`) the two readings are equally satisfiable. `deadCopy_separates`: with
  nested lives they can differ.

## Main results

* `DSB.no_desiderata`: **Armstrong's impossibility theorem** for Duplicate Sleeping Beauty, with
  no nonnegativity assumed. `DSB.forced`: Simple Bayes and total probability alone force
  `Q(h₁) = 1`, `Q(h₂) = 0`. `DSB.monday_values`: post II's values. `DSB.certificate_imbalance`:
  the certificate (Sunday `+1` in tails and `-1` in heads, room `A` the reverse; the tails life in
  room `B` collects `+1`). Each pair of desiderata is satisfiable: `DSB.outsider_pair`,
  `DSB.roomA_pair` (and, in `Armstrong/Bridges.lean`, `DSB.census_pair`, `DSB.forward_pair`).
* `signed_desiderata`: **nonnegativity is needed in the characterisation.** In a three-world
  setup a signed theory (room multipliers `1, -2, 2, -1`) satisfies all three desiderata as
  formalised, but no nonnegative theory does. Armstrong's "probability distribution" carries
  weight.
* `Setup.sia_eq_bayes`: SIA is Simple Bayes on non-anthropic histories (post I's equivalence).
  `Setup.desiderata_siaStream`, `Setup.siaStream_cond`: without duplication the SIA stream
  theory satisfies all three desiderata and its conditionals are SIA's. `desiderata_birth`:
  replacing the duplicate by a newly created agent removes the impossibility.
* `inert_lifeDesiderata_iff`: under inert duplication a distribution on the agents satisfies
  the desiderata iff the dead duplicate weighs as much as the tails copy in room `B` and the two
  room-`A` copies weigh the same.
* `Setup.desiderata_census_ofSplit`: when every world splits into the same number of agents the
  census theory satisfies all three desiderata (`desiderata_symmetric`, `desiderata_inert`).
* `DSB.no_theory_with_sia_conditionals`: no theory with total probability has SIA's
  conditionals on Sunday and Monday. `chosen_sia_strictAnti`: in chosen world-size Sleeping
  Beauty the Monday SIA credence in heads is `1/(n+2)`.

The comparison with the stream theories of temporal bridges (`SOA/Problems`, `SOA/Stream`) is in
`Armstrong/Bridges.lean`.

## Fidelity

* Source claim: no `Q` for Duplicate Sleeping Beauty meets 1–3. Proved as stated
  (`DSB.no_desiderata`), for real-valued `Q` without nonnegativity. Armstrong's argument is the
  computation in `DSB.forced`.
* The characterisation is not in the source. A footnote of the source says "the real result is
  that any anthropic probability distribution [...] must break in some way"; the characterisation
  says exactly which setups force a break. It is stated for probability theories; without
  nonnegativity it is false (`signed_desiderata`).
* "Probability theory" in `exists_desiderata_iff` means a nonnegative `Theory` meeting the three
  desiderata as formalised. `TotalProbability` only quantifies over families exhaustive on whole
  worlds, so when one life of a world is a proper prefix of another (an agent who stops observing
  while a copy goes on), the histories past the end of the shorter life are constrained only by
  Simple Bayes and regularity, and such a `Q` need not be additive on centred events. The faithful
  reading is `Setup.LifeDesiderata`: a positive probability distribution on the agents, inducing
  `Q` as a stream theory, additive over every split of a history by construction. Its
  characterisation is `Setup.exists_lifeDesiderata_iff` (balance over the agents' lives on every
  non-anthropic history they contain) with dual `Setup.exists_lifeDesiderata_iff_not_certificate`.
  The two readings are equally satisfiable when no life is a proper prefix of another
  (`Setup.exists_lifeDesiderata_iff_exists_desiderata`); `deadCopy_separates` gives a setup with
  nested lives where the formal desiderata are satisfiable and the faithful ones are not. Nested
  lives are necessary for a separation but not sufficient: inert duplication has nested lives and
  is satisfiable under both readings (`desiderata_inert`, `inert_lifeDesiderata_census`).
* Assumed: finitely many worlds, deterministic worlds, finitely many agents per world. Excluded:
  infinite worlds (post III, `Armstrong/InfiniteWorlds.lean`).
* Negative tests: `DSB.single_family_not_sufficient` (one family's multiplier system does not
  decide satisfiability), `signed_desiderata` (the iff fails without nonnegativity) and
  `deadCopy_separates` (the formal and faithful readings differ with nested lives).
* Non-vacuity of both sides of the iff: `DSB.certificate_imbalance` (unsatisfiable),
  `desiderata_symmetric`, `desiderata_inert`, `desiderata_birth` (satisfiable).

## Where the source has slips

* The inert-duplicate footnote's `Q(h₁) = 3/4`, `Q(h₂) = 1/4` with `1/4` on the dead duplicate
  sums to `5/4` and contradicts the desiderata (`inert_not_three_quarters`); the census values
  are `1/2, 1/4` (`inert_census_values`). Probably a typo for `1/2`. Under the formal reading
  the dead duplicate helps because its life `h₀` is minimal in the heads world, so the room labels
  stop being inner there.
  That mechanism belongs to the weak reading. Under the faithful reading
  (`inert_lifeDesiderata_iff`) the heads world stays constrained at `h₁`, and a distribution works
  iff the dead duplicate weighs exactly as much as the tails copy in room `B` (and the room-`A`
  copies weigh the same). So `Q(dead) = Q(h₂)` and `Q(h₁) = 1 - 2 Q(h₂)`: the dead duplicate
  pays for the extra tails copy.
* Post II's chosen world-size example says a billion copies make the Monday probability of
  *heads* `10⁹/(10⁹ + 1)`; it is tails (`chosen_sia_billion`).

## A sharpening, not a refutation

Post II's tl;dr reads "no reasonable probability theory can stay consistent across a
duplication event". That is a claim about some duplication event (Duplicate Sleeping Beauty),
and it is true. `exists_desiderata_iff` says which duplication events: those whose minimal lives
admit no positive balanced weighting. Uniform branching always admits one
(`desiderata_census_ofSplit`); post II itself says "there are modifications of duplication
problems which SIA handles perfectly fine".

## Not formalised

Assumptions 1–5 of post I (counterfactual death, updating machines, Aumann agreement) are
philosophical arguments for Simple Bayes; only the equivalence and the consistency are proved.

## References

* S. Armstrong, *I. Anthropic reasoning without duplicates is just standard Bayesian updating*;
  *II. Anthropic reasoning with duplication is not consistent with the usual probability
  properties*; *Simplifying the anthropic impossibility result*, LessWrong, 2026.
* E. Stiemke, *Über positive Lösungen homogener linearer Gleichungen*, Math. Ann. 76 (1915)
  340–342 (via `Armstrong/Stiemke.lean`).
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

/-! ## The characterisation: minimal lives and balanced weightings

See the module docstring. -/

namespace Setup

variable [DecidableEq α] (S : Setup W O α)

/-- The minimal lives of world `w`: complete lives of `w` of which no life of `w` is a proper
prefix. -/
def minLives (w : W) : Finset (List α) :=
  ((S.present w).image (S.life w)).filter fun ℓ =>
    ∀ o ∈ S.present w, S.life w o <+: ℓ → S.life w o = ℓ

/-- The inner histories of `w`: the prefixes of its minimal lives. -/
def inner (w : W) : Finset (List α) :=
  (S.minLives w).biUnion fun ℓ => ℓ.inits.toFinset

/-- The weight `v` puts on the minimal lives of `w` that pass through `h`. -/
def mass (v : W → List α → ℝ) (w : W) (h : List α) : ℝ :=
  ∑ ℓ ∈ S.minLives w, if h <+: ℓ then v w ℓ else 0

/-- **The balance condition.** On every non-anthropic history `h`, the weight of the minimal lives
through `h` is the same in every world in which `h` is inner. -/
def Balanced (v : W → List α → ℝ) : Prop :=
  ∀ h, S.NonAnthropic h → ∀ w w', h ∈ S.inner w → h ∈ S.inner w' → S.mass v w h = S.mass v w' h

/-- A positive balanced weighting of the minimal lives. -/
def BalancedSolvable : Prop :=
  ∃ v : W → List α → ℝ, (∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ) ∧ S.Balanced v

variable {S}

theorem mem_minLives {w : W} {ℓ : List α} :
    ℓ ∈ S.minLives w ↔ (∃ o ∈ S.present w, S.life w o = ℓ) ∧
      ∀ o ∈ S.present w, S.life w o <+: ℓ → S.life w o = ℓ := by
  simp [minLives]

theorem mem_inner {w : W} {h : List α} : h ∈ S.inner w ↔ ∃ ℓ ∈ S.minLives w, h <+: ℓ := by
  simp [inner, List.mem_inits]

/-- Distinct minimal lives are incomparable. -/
theorem eq_of_prefix_of_mem_minLives {w : W} {ℓ ℓ' : List α} (hℓ : ℓ ∈ S.minLives w)
    (hℓ' : ℓ' ∈ S.minLives w) (h : ℓ <+: ℓ') : ℓ = ℓ' := by
  obtain ⟨⟨o, ho, rfl⟩, -⟩ := mem_minLives.1 hℓ
  exact (mem_minLives.1 hℓ').2 o ho h

/-- Every life passes through a minimal life. -/
theorem exists_minLives_prefix {w : W} {o : O} (ho : o ∈ S.present w) :
    ∃ ℓ ∈ S.minLives w, ℓ <+: S.life w o := by
  obtain ⟨o', ho', hmin⟩ :=
    ((S.present w).filter fun o' => S.life w o' <+: S.life w o).exists_min_image
    (fun o' => (S.life w o').length) ⟨o, by simp [ho]⟩
  rw [mem_filter] at ho'
  refine ⟨S.life w o', mem_minLives.2 ⟨⟨o', ho'.1, rfl⟩, fun o'' ho'' hpre => ?_⟩, ho'.2⟩
  exact hpre.eq_of_length (le_antisymm hpre.length_le
    (hmin o'' (mem_filter.2 ⟨ho'', hpre.trans ho'.2⟩)))

/-- The minimal lives of `w` are exclusive and exhaustive on `w`. -/
theorem isPartitionOn_minLives (w : W) : S.IsPartitionOn {w} (S.minLives w) := by
  refine ⟨fun f hf g hg h => eq_of_prefix_of_mem_minLives hf hg h, fun w' hw' o ho => ?_⟩
  rw [mem_singleton] at hw'; subst hw'
  exact exists_minLives_prefix ho

theorem count_pos_of_mem_inner {w : W} {h : List α} (hh : h ∈ S.inner w) : 0 < S.count w h := by
  obtain ⟨ℓ, hℓ, hpre⟩ := mem_inner.1 hh
  obtain ⟨⟨o, ho, rfl⟩, -⟩ := mem_minLives.1 hℓ
  exact (S.coherent w h).2 ⟨o, ho, hpre⟩

theorem mass_nonneg {v : W → List α → ℝ} (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ) (w : W)
    (h : List α) : 0 ≤ S.mass v w h :=
  sum_nonneg fun ℓ hℓ => by split_ifs <;> [exact (hv w ℓ hℓ).le; exact le_rfl]

theorem mass_pos {v : W → List α → ℝ} (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ) {w : W}
    {h : List α} (hh : h ∈ S.inner w) : 0 < S.mass v w h := by
  obtain ⟨ℓ, hℓ, hpre⟩ := mem_inner.1 hh
  exact sum_pos' (fun ℓ hℓ => by split_ifs <;> [exact (hv w ℓ hℓ).le; exact le_rfl])
    ⟨ℓ, hℓ, by simp [hpre, hv w ℓ hℓ]⟩

/-- A history through which some life of `w` passes, and which lies in a partition on `w`, is
inner: it cannot extend a minimal life. -/
theorem mem_inner_of_mem_partition {E : Finset W} {F : Finset (List α)} (hF : S.IsPartitionOn E F)
    {w : W} (hw : w ∈ E) {f : List α} (hf : f ∈ F) (hc : 0 < S.count w f) : f ∈ S.inner w := by
  obtain ⟨o, ho, hfo⟩ := (S.coherent w f).1 hc
  obtain ⟨m, hm, hmo⟩ := exists_minLives_prefix ho
  rcases List.prefix_or_prefix_of_prefix hfo hmo with h | h
  · exact mem_inner.2 ⟨m, hm, h⟩
  · obtain ⟨⟨o', ho', hlife⟩, -⟩ := mem_minLives.1 hm
    obtain ⟨g, hg, hgo⟩ := hF.2 w hw o' ho'
    rw [hlife] at hgo
    have := hF.1 g hg f hf (hgo.trans h)
    subst this
    exact mem_inner.2 ⟨m, hm, hgo⟩

end Setup

/-! ### Necessity -/

section Necessity

variable [DecidableEq α] [DecidableEq W] {S : Setup W O α} {Q : Theory W α}

/-- **Total probability is additivity over the minimal lives.** At an inner history `h` of `w`,
`Q({w}, h)` is the sum of `Q({w}, ℓ)` over the minimal lives `ℓ` of `w` through `h`. -/
theorem singleton_eq_mass (hTP : TotalProbability S Q) {w : W} {h : List α}
    (hh : h ∈ S.inner w) : Q {w} h = S.mass (fun w ℓ => Q {w} ℓ) w h := by
  obtain ⟨-, -, hLTP⟩ := hTP
  set L := S.minLives w
  have hL := hLTP {w} L (Setup.isPartitionOn_minLives w)
  have hnot : h ∉ L.filter fun ℓ => ¬ h <+: ℓ := by simp
  have hC : S.IsPartitionOn {w} (insert h (L.filter fun ℓ => ¬ h <+: ℓ)) := by
    obtain ⟨ℓ₀, hℓ₀, hpre₀⟩ := Setup.mem_inner.1 hh
    refine ⟨fun f hf g hg hfg => ?_, fun w' hw' o ho => ?_⟩
    · simp only [mem_insert, mem_filter] at hf hg
      rcases hf with rfl | ⟨hf, hf'⟩ <;> rcases hg with rfl | ⟨hg, hg'⟩
      · rfl
      · exact absurd hfg hg'
      · exact absurd (Setup.eq_of_prefix_of_mem_minLives hf hℓ₀ (hfg.trans hpre₀) ▸ hpre₀) hf'
      · exact Setup.eq_of_prefix_of_mem_minLives hf hg hfg
    · rw [mem_singleton] at hw'; subst hw'
      obtain ⟨m, hm, hmo⟩ := Setup.exists_minLives_prefix ho
      by_cases hhm : h <+: m
      · exact ⟨h, mem_insert_self _ _, hhm.trans hmo⟩
      · exact ⟨m, mem_insert_of_mem (mem_filter.2 ⟨hm, hhm⟩), hmo⟩
  have h2 := hLTP {w} _ hC
  rw [sum_insert hnot] at h2
  have h3 := sum_filter_add_sum_filter_not L (fun ℓ => h <+: ℓ) fun ℓ => Q {w} ℓ
  rw [sum_filter] at h3
  simp only [Setup.mass]
  linarith

/-- **Necessity.** A nonnegative theory satisfying the three desiderata gives a positive balanced
weighting of the minimal lives: `v w ℓ = Q({w}, ℓ) / p(w)`. -/
theorem balancedSolvable_of_desiderata (hQ : Desiderata S Q) (hnn : ∀ E h, 0 ≤ Q E h) :
    S.BalancedSolvable := by
  obtain ⟨hSB, hReg, hTP⟩ := hQ
  refine ⟨fun w ℓ => Q {w} ℓ / S.prior w, fun w ℓ hℓ => ?_, fun h hna w w' hw hw' => ?_⟩
  · refine div_pos (lt_of_le_of_ne (hnn _ _) (hReg {w} ℓ ⟨w, mem_singleton_self w,
      Setup.count_pos_of_mem_inner (Setup.mem_inner.2 ⟨ℓ, hℓ, List.prefix_rfl⟩)⟩).symm)
      (S.prior_pos w)
  · have key : ∀ u, h ∈ S.inner u → S.mass (fun w ℓ => Q {w} ℓ / S.prior w) u h =
        Q univ h / S.evidence h := fun u hu => by
      have hc := Setup.count_pos_of_mem_inner hu
      have e1 : S.mass (fun w ℓ => Q {w} ℓ / S.prior w) u h =
          S.mass (fun w ℓ => Q {w} ℓ) u h / S.prior u := by
        simp only [Setup.mass, sum_div]
        exact sum_congr rfl fun ℓ _ => by split_ifs <;> simp
      rw [e1, ← singleton_eq_mass hTP hu, hSB h hna ⟨u, hc⟩, Setup.bayes, sum_singleton,
        Setup.occurs_eq_one hc]
      have := (S.prior_pos u).ne'
      field_simp
    rw [key w hw, key w' hw']

end Necessity

/-! ### Sufficiency -/

namespace Setup

variable [DecidableEq α] (S : Setup W O α)

open Classical in
/-- The common mass of `v` at `h`, read in some world where `h` is inner (`1` if there is none). -/
noncomputable def commonMass (v : W → List α → ℝ) (h : List α) : ℝ :=
  if hh : ∃ w, h ∈ S.inner w then S.mass v hh.choose h else 1

open Classical in
/-- The weights of the theory built from a balanced weighting `v`: `p(w)` times the mass of `v`
at the inner histories of `w`, `p(w)` times the common mass at the histories of `w` that extend a
minimal life, `0` elsewhere. -/
noncomputable def balancedWeight (v : W → List α → ℝ) (w : W) (h : List α) : ℝ :=
  if h ∈ S.inner w then S.prior w * S.mass v w h
  else if 0 < S.count w h then S.prior w * S.commonMass v h else 0

variable {S}

theorem mass_eq_commonMass {v : W → List α → ℝ} (hb : S.Balanced v) {h : List α}
    (hna : S.NonAnthropic h) {w : W} (hw : h ∈ S.inner w) : S.mass v w h = S.commonMass v h := by
  have hh : ∃ w, h ∈ S.inner w := ⟨w, hw⟩
  rw [commonMass, dite_eq_left_of_eq_true (eq_true hh)]
  exact hb h hna w _ hw hh.choose_spec

theorem commonMass_pos {v : W → List α → ℝ} (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ)
    (h : List α) : 0 < S.commonMass v h := by
  unfold commonMass
  split_ifs with hh
  · exact mass_pos hv hh.choose_spec
  · exact one_pos

theorem balancedWeight_nonneg {v : W → List α → ℝ} (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ)
    (w : W) (h : List α) : 0 ≤ S.balancedWeight v w h := by
  unfold balancedWeight
  split_ifs
  · exact mul_nonneg (S.prior_pos w).le (mass_nonneg hv w h)
  · exact mul_nonneg (S.prior_pos w).le (commonMass_pos hv h).le
  · exact le_rfl

theorem balancedWeight_pos {v : W → List α → ℝ} (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ)
    {w : W} {h : List α} (hc : 0 < S.count w h) : 0 < S.balancedWeight v w h := by
  unfold balancedWeight
  split_ifs with hi
  · exact mul_pos (S.prior_pos w) (mass_pos hv hi)
  · exact mul_pos (S.prior_pos w) (commonMass_pos hv h)

/-- On a partition, the weights add up to the weight of the empty history. -/
theorem sum_balancedWeight_of_isPartitionOn {v : W → List α → ℝ} {E : Finset W}
    {F : Finset (List α)} (hF : S.IsPartitionOn E F) {w : W} (hw : w ∈ E) :
    ∑ f ∈ F, S.balancedWeight v w f = S.balancedWeight v w [] := by
  have hall : ∀ f, f ∈ F ∨ f = [] → S.balancedWeight v w f = S.prior w * S.mass v w f := by
    rintro f hf
    unfold balancedWeight
    split_ifs with hi hc
    · rfl
    · refine absurd ?_ hi
      rcases hf with hf | rfl
      · exact mem_inner_of_mem_partition hF hw hf hc
      · obtain ⟨o, ho, -⟩ := (S.coherent w []).1 hc
        obtain ⟨m, hm, -⟩ := exists_minLives_prefix ho
        exact mem_inner.2 ⟨m, hm, List.nil_prefix⟩
    · symm
      refine mul_eq_zero_of_right _ (sum_eq_zero fun ℓ hℓ => ite_eq_right fun hpre => hi ?_)
      exact mem_inner.2 ⟨ℓ, hℓ, hpre⟩
  rw [sum_congr rfl fun f hf => hall f (.inl hf), hall [] (.inr rfl), ← mul_sum]
  congr 1
  simp only [mass, List.nil_prefix, ite_true]
  rw [sum_comm]
  refine sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨⟨o, ho, rfl⟩, -⟩ := mem_minLives.1 hℓ
  exact sum_ite_prefix_of_isPartitionOn hF hw ho _

end Setup

section Sufficiency

variable [DecidableEq α] [DecidableEq W] {S : Setup W O α}

omit [DecidableEq W] in
/-- The theory of any balanced weighting, of any sign, satisfies Simple Bayes. -/
theorem simpleBayes_balancedWeight {v : W → List α → ℝ} (hb : S.Balanced v) :
    SimpleBayes S (Theory.ofWeights (S.balancedWeight v)) := by
  refine simpleBayes_ofWeights fun h hna _ => ⟨S.commonMass v h, fun w => ?_⟩
  unfold Setup.balancedWeight
  split_ifs with hi hc
  · rw [Setup.occurs_eq_one (Setup.count_pos_of_mem_inner hi),
      Setup.mass_eq_commonMass hb hna hi]; ring
  · rw [Setup.occurs_eq_one hc]; ring
  · simp [Setup.occurs, hc]

/-- The theory of any weighting of the minimal lives, of any sign and balanced or not, satisfies
total probability once its total weight is nonzero. -/
theorem totalProbability_balancedWeight {v : W → List α → ℝ}
    (hZ : ∑ w, S.balancedWeight v w [] ≠ 0) :
    TotalProbability S (Theory.ofWeights (S.balancedWeight v)) :=
  totalProbability_ofWeights hZ fun _ _ hF _ hw => Setup.sum_balancedWeight_of_isPartitionOn hF hw

/-- **Sufficiency.** A positive balanced weighting of the minimal lives of a setup with at least
one agent gives a nonnegative theory satisfying the three desiderata. -/
theorem desiderata_ofWeights_balancedWeight {v : W → List α → ℝ}
    (hv : ∀ w, ∀ ℓ ∈ S.minLives w, 0 < v w ℓ) (hb : S.Balanced v)
    (hne : ∃ w, (S.present w).Nonempty) :
    Desiderata S (Theory.ofWeights (S.balancedWeight v)) ∧
      ∀ E h, 0 ≤ Theory.ofWeights (S.balancedWeight v) E h := by
  obtain ⟨w₀, o₀, ho₀⟩ := hne
  have hc₀ : 0 < S.count w₀ [] := (S.coherent w₀ []).2 ⟨o₀, ho₀, List.nil_prefix⟩
  have hZ : 0 < ∑ w, S.balancedWeight v w [] :=
    lt_of_lt_of_le (Setup.balancedWeight_pos hv hc₀)
      (single_le_sum (fun w _ => Setup.balancedWeight_nonneg hv w []) (mem_univ w₀))
  refine ⟨⟨simpleBayes_balancedWeight hb,
    regular_ofWeights (Setup.balancedWeight_nonneg hv) (fun _ _ => Setup.balancedWeight_pos hv)
      ⟨w₀, hc₀⟩, totalProbability_balancedWeight hZ.ne'⟩, fun E h => ?_⟩
  exact div_nonneg (sum_nonneg fun w _ => Setup.balancedWeight_nonneg hv w h) hZ.le

/-- **Armstrong's desiderata, characterised.** A finite deterministic setup admits a
theory (a nonnegative `Q`) with Simple Bayes, regularity and total probability iff it has an agent
and its minimal lives carry positive weights `v` that are *balanced*: on every non-anthropic
history `h`, the weight of the minimal lives through `h` is the same in every world in which `h`
is inner. -/
theorem exists_desiderata_iff :
    (∃ Q : Theory W α, Desiderata S Q ∧ ∀ E h, 0 ≤ Q E h) ↔
      (∃ w, (S.present w).Nonempty) ∧ S.BalancedSolvable := by
  constructor
  · rintro ⟨Q, hQ, hnn⟩
    refine ⟨?_, balancedSolvable_of_desiderata hQ hnn⟩
    by_contra hne
    simp only [not_exists, Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨-, -, hQ1, -, hLTP⟩ := hQ
    have := hLTP univ ∅ ⟨by simp, fun w _ o ho => by simp [hne w] at ho⟩
    rw [sum_empty, hQ1] at this
    exact zero_ne_one this
  · rintro ⟨hne, v, hv, hb⟩
    exact ⟨_, desiderata_ofWeights_balancedWeight hv hb hne⟩

end Sufficiency

/-! ### The dual: duplication-imbalance certificates

The duality is proved once for a *leaf system*: in each world `w` a finite set `Λ w` of leaves,
leaf `i` labelled by a history `lab w i`, and a set `P` of constrained histories. It is used twice:
with the minimal lives (here) and with the agents' lives (the faithful version below). -/

section LeafSystem

variable [DecidableEq α] {κ : Type*} (Λ : W → Finset κ) (lab : W → κ → List α)
  (P : List α → Prop)

/-- The histories of `w` that some leaf passes through. -/
def leafSupport (w : W) : Finset (List α) := (Λ w).biUnion fun i => (lab w i).inits.toFinset

/-- The weight `v` puts on the leaves of `w` through `h`. -/
def leafMass (v : W → κ → ℝ) (w : W) (h : List α) : ℝ :=
  ∑ i ∈ Λ w, if h <+: lab w i then v w i else 0

/-- On every constrained history, the mass is the same in every world it is supported in. -/
def LeafBalanced (v : W → κ → ℝ) : Prop :=
  ∀ h, P h → ∀ w w', h ∈ leafSupport Λ lab w → h ∈ leafSupport Λ lab w' →
    leafMass Λ lab v w h = leafMass Λ lab v w' h

/-- The Stiemke dual of a positive balanced weighting: signed weights on the incidences
"constrained `h` is supported in `w`", cancelling across worlds for each `h`, under which every
leaf collects a nonnegative total along its prefixes and some leaf a positive one. -/
def LeafCertificate (y : W → List α → ℝ) : Prop :=
  (∀ w h, y w h ≠ 0 → P h ∧ h ∈ leafSupport Λ lab w) ∧ (∀ h, ∑ w, y w h = 0) ∧
    (∀ w, ∀ i ∈ Λ w, 0 ≤ ∑ h ∈ (lab w i).inits.toFinset, y w h) ∧
    ∃ w, ∃ i ∈ Λ w, 0 < ∑ h ∈ (lab w i).inits.toFinset, y w h

/-- The leaves, as pairs `(w, i)`. -/
def leafPairs : Finset (Σ _ : W, κ) := univ.sigma Λ

/-- The total `y` gives to the leaf `i` along its prefixes. -/
def pathSum (y : W → List α → ℝ) (i : leafPairs Λ) : ℝ :=
  ∑ h ∈ (lab i.1.1 i.1.2).inits.toFinset, y i.1.1 h

/-- The path totals of the signed weights that are supported on constrained incidences and cancel
across worlds. -/
def pathSpace : Submodule ℝ (leafPairs Λ → ℝ) where
  carrier := {z | ∃ y : W → List α → ℝ, (∀ w h, y w h ≠ 0 → P h ∧ h ∈ leafSupport Λ lab w) ∧
    (∀ h, ∑ w, y w h = 0) ∧ z = pathSum Λ lab y}
  add_mem' := by
    rintro _ _ ⟨y, hy, hy', rfl⟩ ⟨y', hz, hz', rfl⟩
    refine ⟨y + y', fun w h hne => ?_, fun h => ?_, ?_⟩
    · by_cases h1 : y w h = 0
      · exact hz w h fun h2 => hne (by simp [h1, h2])
      · exact hy w h h1
    · simp [sum_add_distrib, hy' h, hz' h]
    · funext i; simp [pathSum, sum_add_distrib]
  zero_mem' := ⟨0, by simp, by simp, by funext i; simp [pathSum]⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, hy', rfl⟩
    refine ⟨c • y, fun w h hne => hy w h fun h0 => hne (by simp [h0]), fun h => ?_, ?_⟩
    · simp [← mul_sum, hy' h]
    · funext i; simp [pathSum, mul_sum]

open Classical in
/-- The common mass at `h`, read in some world supporting `h` (`1` if there is none). -/
noncomputable def leafCommon (v : W → κ → ℝ) (h : List α) : ℝ :=
  if hh : ∃ w, h ∈ leafSupport Λ lab w then leafMass Λ lab v hh.choose h else 1

variable {Λ lab P}

omit [Fintype W] in
theorem mem_leafSupport {w : W} {h : List α} :
    h ∈ leafSupport Λ lab w ↔ ∃ i ∈ Λ w, h <+: lab w i := by
  simp [leafSupport, List.mem_inits]

theorem leafMass_eq_leafCommon {v : W → κ → ℝ} (hb : LeafBalanced Λ lab P v) {h : List α}
    (hP : P h) {w : W} (hw : h ∈ leafSupport Λ lab w) :
    leafMass Λ lab v w h = leafCommon Λ lab v h := by
  have hh : ∃ w, h ∈ leafSupport Λ lab w := ⟨w, hw⟩
  rw [leafCommon, dite_eq_left_of_eq_true (eq_true hh)]
  exact hb h hP w _ hw hh.choose_spec

/-- Pairing a weighting with the path totals of `y` sums `y` against the masses. -/
theorem sum_mul_pathSum (v : W → κ → ℝ) (y : W → List α → ℝ) :
    ∑ i : leafPairs Λ, v i.1.1 i.1.2 * pathSum Λ lab y i =
      ∑ w, ∑ h ∈ leafSupport Λ lab w, y w h * leafMass Λ lab v w h := by
  simp only [pathSum]
  rw [sum_coe_sort (leafPairs Λ)
    (fun i => v i.1 i.2 * ∑ h ∈ (lab i.1 i.2).inits.toFinset, y i.1 h), leafPairs, sum_sigma]
  refine sum_congr rfl fun w _ => ?_
  have hinits : ∀ i ∈ Λ w, ∑ h ∈ (lab w i).inits.toFinset, y w h =
      ∑ h ∈ leafSupport Λ lab w, if h <+: lab w i then y w h else 0 := by
    intro i hi
    rw [← sum_filter]
    congr 1
    ext h
    simp only [List.mem_toFinset, List.mem_inits, mem_filter, mem_leafSupport]
    exact ⟨fun hp => ⟨⟨i, hi, hp⟩, hp⟩, fun hp => hp.2⟩
  rw [sum_congr rfl fun i hi => by rw [hinits i hi]]
  simp only [leafMass, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Balance is orthogonality to the path space. -/
theorem leafBalanced_iff_forall_pathSpace (v : W → κ → ℝ) :
    LeafBalanced Λ lab P v ↔
      ∀ z ∈ pathSpace Λ lab P, ∑ i : leafPairs Λ, v i.1.1 i.1.2 * z i = 0 := by
  constructor
  · rintro hb _ ⟨y, hy, hy', rfl⟩
    rw [sum_mul_pathSum]
    set U := univ.biUnion (leafSupport Λ lab)
    have hext : ∀ w, ∑ h ∈ leafSupport Λ lab w, y w h * leafMass Λ lab v w h =
        ∑ h ∈ U, y w h * leafCommon Λ lab v h := by
      intro w
      rw [← sum_subset (subset_biUnion_of_mem (leafSupport Λ lab) (mem_univ w))]
      · refine sum_congr rfl fun h hh => ?_
        by_cases h0 : y w h = 0
        · simp [h0]
        · rw [leafMass_eq_leafCommon hb (hy w h h0).1 hh]
      · intro h _ hh
        by_cases h0 : y w h = 0
        · simp [h0]
        · exact absurd (hy w h h0).2 hh
    rw [sum_congr rfl fun w _ => hext w, sum_comm]
    exact sum_eq_zero fun h _ => by rw [← sum_mul, hy' h, zero_mul]
  · intro horth h hP w w' hw hw'
    classical
    let y : W → List α → ℝ := fun u k =>
      if k = h then (if u = w then 1 else 0) - (if u = w' then 1 else 0) else 0
    have hy : ∀ u k, y u k ≠ 0 → P k ∧ k ∈ leafSupport Λ lab u := by
      intro u k hne
      by_cases hk : k = h
      · subst hk
        refine ⟨hP, ?_⟩
        by_cases hu : u = w
        · exact hu ▸ hw
        by_cases hu' : u = w'
        · exact hu' ▸ hw'
        · simp [y, hu, hu'] at hne
      · simp [y, hk] at hne
    have hy' : ∀ k, ∑ u, y u k = 0 := by
      intro k
      by_cases hk : k = h
      · simp [y, hk, sum_sub_distrib]
      · simp [y, hk]
    have := horth _ ⟨y, hy, hy', rfl⟩
    rw [sum_mul_pathSum] at this
    have e : ∀ u, ∑ k ∈ leafSupport Λ lab u, y u k * leafMass Λ lab v u k =
        ((if u = w then 1 else 0) - (if u = w' then 1 else 0)) * leafMass Λ lab v u h := by
      intro u
      simp only [y, ite_mul, zero_mul]
      rw [sum_ite_eq']
      by_cases hu : h ∈ leafSupport Λ lab u
      · rw [ite_eq_left hu]
      · have h1 : u ≠ w := fun e => hu (e ▸ hw)
        have h2 : u ≠ w' := fun e => hu (e ▸ hw')
        simp [hu, h1, h2]
    simp only [e, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true] at this
    linarith

/-- **Positive balanced weightings and certificates are dual** (Stiemke). -/
theorem exists_leafBalanced_iff_not_certificate :
    (∃ v : W → κ → ℝ, (∀ w, ∀ i ∈ Λ w, 0 < v w i) ∧ LeafBalanced Λ lab P v) ↔
      ¬ ∃ y, LeafCertificate Λ lab P y := by
  classical
  have hst := exists_pos_orthogonal_iff (pathSpace Λ lab P)
  constructor
  · rintro ⟨v, hv, hb⟩ ⟨y, hy, hy', hnn, w, i, hi, hpos⟩
    have hz := (hst.1 ⟨fun j => v j.1.1 j.1.2, fun j => hv _ _ (mem_sigma.1 j.2).2,
      (leafBalanced_iff_forall_pathSpace v).1 hb⟩) _ ⟨y, hy, hy', rfl⟩
      (fun j => hnn _ _ (mem_sigma.1 j.2).2)
    have := congrFun hz ⟨⟨w, i⟩, mem_sigma.2 ⟨mem_univ w, hi⟩⟩
    simp only [pathSum, Pi.zero_apply] at this
    exact hpos.ne' this
  · intro hno
    obtain ⟨x, hx, horth⟩ := hst.2 fun z ⟨y, hy, hy', hz⟩ hnn => by
      subst hz
      by_contra hne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      exact hno ⟨y, hy, hy', fun w i hi => hnn ⟨⟨w, i⟩, mem_sigma.2 ⟨mem_univ w, hi⟩⟩,
        j.1.1, j.1.2, (mem_sigma.1 j.2).2, lt_of_le_of_ne (hnn j) (Ne.symm hj)⟩
    let v : W → κ → ℝ := fun w i =>
      if hi : (⟨w, i⟩ : Σ _ : W, κ) ∈ leafPairs Λ then x ⟨_, hi⟩ else 1
    have hvx : ∀ j : leafPairs Λ, v j.1.1 j.1.2 = x j := fun j => by simp [v, j.2]
    refine ⟨v, fun w i hi => ?_, (leafBalanced_iff_forall_pathSpace v).2 fun z hz => ?_⟩
    · have hmem : (⟨w, i⟩ : Σ _ : W, κ) ∈ leafPairs Λ := mem_sigma.2 ⟨mem_univ w, hi⟩
      simp only [v, hmem, ↓reduceDIte]
      exact hx _
    · simp only [hvx]; exact horth z hz

end LeafSystem

namespace Setup

variable [DecidableEq α] (S : Setup W O α)

/-- **A duplication-imbalance certificate** (the Stiemke dual of `BalancedSolvable`). A signed
weight `y w h` on the incidences "the non-anthropic history `h` is inner in world `w`", which
cancels across the worlds for each history, under which every minimal life collects a
nonnegative total along its prefixes, and some minimal life a positive one. -/
def Certificate (y : W → List α → ℝ) : Prop :=
  LeafCertificate S.minLives (fun _ ℓ => ℓ) S.NonAnthropic y

variable {S}

/-- **Balanced weightings and certificates are dual** (Stiemke). A positive balanced weighting of
the minimal lives exists iff there is no duplication-imbalance certificate. -/
theorem balancedSolvable_iff_not_certificate :
    S.BalancedSolvable ↔ ¬ ∃ y, S.Certificate y :=
  exists_leafBalanced_iff_not_certificate

/-- **Armstrong's desiderata, dual form.** A setup with an agent admits a nonnegative theory with
Simple Bayes, regularity and total probability iff it has no duplication-imbalance certificate. -/
theorem exists_desiderata_iff_not_certificate [DecidableEq W] :
    (∃ Q : Theory W α, Desiderata S Q ∧ ∀ E h, 0 ≤ Q E h) ↔
      (∃ w, (S.present w).Nonempty) ∧ ¬ ∃ y, S.Certificate y := by
  rw [exists_desiderata_iff, balancedSolvable_iff_not_certificate]

end Setup

/-! ## The faithful version: probability distributions on lives

Armstrong's `Q` is a probability distribution over "which world, and which agent am I". Each agent
of a world is one atom: the agent with life `ℓ`. A probability distribution on these atoms induces
`Q(E, h)` as the weight of the atoms in `E`-worlds whose life passes through `h`. That is a stream
theory `Setup.streamTheory a`, and it is finitely additive on centred events by construction: the
weight through `h` is the weight that stops at `h` plus the weight through each continuation.
Regularity for atoms says every agent has positive weight. A `LifeDesiderata` theory is such a
distribution whose induced `Q` also satisfies the three desiderata.

`TotalProbability` alone is weaker. It only sees families exhaustive on whole worlds, so it does not
constrain the histories past the end of a life that another life of the same world extends
(`deadCopy` below). -/

namespace Setup

variable [DecidableEq α] (S : Setup W O α)

/-- **The faithful desiderata**: `a` weighs every agent positively, and the theory it induces on
centred events satisfies Simple Bayes, regularity and total probability. -/
def LifeDesiderata [DecidableEq W] (a : W → O → ℝ) : Prop :=
  (∀ w, ∀ o ∈ S.present w, 0 < a w o) ∧ Desiderata S (S.streamTheory a)

/-- Balance over the agents' lives: on every non-anthropic history `h`, the weight of the agents
through `h` is the same in every world containing `h`. -/
def LifeBalanced (v : W → O → ℝ) : Prop :=
  LeafBalanced S.present S.life S.NonAnthropic v

/-- A positive balanced weighting of the agents. -/
def LifeBalancedSolvable : Prop :=
  ∃ v : W → O → ℝ, (∀ w, ∀ o ∈ S.present w, 0 < v w o) ∧ S.LifeBalanced v

/-- A duplication-imbalance certificate for the agents' lives. -/
def LifeCertificate (y : W → List α → ℝ) : Prop :=
  LeafCertificate S.present S.life S.NonAnthropic y

variable {S}

theorem mem_leafSupport_lives {w : W} {h : List α} :
    h ∈ leafSupport S.present S.life w ↔ 0 < S.count w h := by
  rw [mem_leafSupport, S.coherent]

theorem through_eq_leafMass (a : W → O → ℝ) (w : W) (h : List α) :
    S.through a w h = leafMass S.present S.life a w h := rfl

theorem through_eq_zero {a : W → O → ℝ} {w : W} {h : List α} (hc : ¬ 0 < S.count w h) :
    S.through a w h = 0 :=
  sum_eq_zero fun o ho => ite_eq_right fun hp => hc ((S.coherent w h).2 ⟨o, ho, hp⟩)

/-- **The faithful desiderata, per weighting.** For positive weights on the agents of a setup with
an agent, the induced theory satisfies the three desiderata iff the weights divided by the prior
are balanced over the agents' lives. -/
theorem lifeDesiderata_iff [DecidableEq W] {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hne : ∃ w, (S.present w).Nonempty) :
    S.LifeDesiderata a ↔ S.LifeBalanced fun w o => a w o / S.prior w := by
  have hZ := sum_through_nil_pos ha hne
  have hdiv : ∀ w h, leafMass S.present S.life (fun w o => a w o / S.prior w) w h =
      S.through a w h / S.prior w := fun w h => by
    simp only [leafMass, through, sum_div]
    exact sum_congr rfl fun o _ => by split_ifs <;> simp
  constructor
  · rintro ⟨-, hSB, -, -⟩ h hna w w' hw hw'
    rw [mem_leafSupport_lives] at hw hw'
    have key : ∀ u, 0 < S.count u h → S.through a u h / S.prior u =
        (∑ w, S.through a w []) * (S.streamTheory a univ h / S.evidence h) := fun u hu => by
      have e := hSB h hna ⟨u, hu⟩ {u}
      simp only [streamTheory, Theory.ofWeights, sum_singleton, bayes, occurs_eq_one hu,
        mul_one] at e
      have := (S.prior_pos u).ne'
      have := (evidence_pos ⟨u, hu⟩ : 0 < S.evidence h).ne'
      rw [div_eq_iff hZ.ne'] at e
      simp only [streamTheory, Theory.ofWeights]
      rw [e]
      field_simp
    rw [hdiv, hdiv, key w hw, key w' hw']
  · intro hb
    refine ⟨ha, simpleBayes_streamTheory fun h hna ⟨w₀, hw₀⟩ => ⟨S.through a w₀ h / S.prior w₀,
      fun w => ?_⟩, regular_streamTheory ha hne, totalProbability_streamTheory _ hZ.ne'⟩
    by_cases hc : 0 < S.count w h
    · have := hb h hna w w₀ (mem_leafSupport_lives.2 hc) (mem_leafSupport_lives.2 hw₀)
      rw [hdiv, hdiv, div_eq_iff (S.prior_pos w).ne'] at this
      rw [occurs_eq_one hc, this]; ring
    · rw [through_eq_zero hc, occurs, ite_eq_right hc]; ring

/-- **The faithful characterisation.** A setup admits a probability distribution on its agents
whose induced theory satisfies Simple Bayes, regularity and total probability iff it has an agent
and a positive weighting of the agents that is balanced over their lives. -/
theorem exists_lifeDesiderata_iff [DecidableEq W] :
    (∃ a, S.LifeDesiderata a) ↔ (∃ w, (S.present w).Nonempty) ∧ S.LifeBalancedSolvable := by
  constructor
  · rintro ⟨a, ha, hQ⟩
    have hne : ∃ w, (S.present w).Nonempty := by
      by_contra hne
      simp only [not_exists, Finset.not_nonempty_iff_eq_empty] at hne
      have h1 := hQ.2.2.1
      simp [streamTheory, Theory.ofWeights, through, hne] at h1
    exact ⟨hne, _, fun w o ho => div_pos (ha w o ho) (S.prior_pos w),
      (lifeDesiderata_iff ha hne).1 ⟨ha, hQ⟩⟩
  · rintro ⟨hne, v, hv, hb⟩
    have ha : ∀ w, ∀ o ∈ S.present w, 0 < S.prior w * v w o := fun w o ho =>
      mul_pos (S.prior_pos w) (hv w o ho)
    refine ⟨_, (lifeDesiderata_iff ha hne).2 ?_⟩
    have : (fun w o => S.prior w * v w o / S.prior w) = v := by
      funext w o; field_simp [(S.prior_pos w).ne']
    rwa [this]

/-- **The faithful characterisation, dual form.** -/
theorem exists_lifeDesiderata_iff_not_certificate [DecidableEq W] :
    (∃ a, S.LifeDesiderata a) ↔ (∃ w, (S.present w).Nonempty) ∧ ¬ ∃ y, S.LifeCertificate y := by
  rw [exists_lifeDesiderata_iff]
  exact and_congr_right fun _ => exists_leafBalanced_iff_not_certificate

/-- A faithful theory is a nonnegative theory satisfying the desiderata. -/
theorem desiderata_of_lifeDesiderata [DecidableEq W] {a : W → O → ℝ} (h : S.LifeDesiderata a) :
    Desiderata S (S.streamTheory a) ∧ ∀ E k, 0 ≤ S.streamTheory a E k := by
  refine ⟨h.2, fun E k => div_nonneg (sum_nonneg fun w _ => through_nonneg h.1 w k)
    (sum_nonneg fun w _ => through_nonneg h.1 w [])⟩

/-- No life of a world is a proper prefix of another life of the same world. -/
def NoNestedLives : Prop :=
  ∀ w, ∀ o ∈ S.present w, ∀ o' ∈ S.present w, S.life w o <+: S.life w o' → S.life w o = S.life w o'

theorem minLives_eq_image (hS : S.NoNestedLives) (w : W) :
    S.minLives w = (S.present w).image (S.life w) :=
  filter_true_of_mem fun ℓ hℓ o ho hpre => by
    obtain ⟨o', ho', rfl⟩ := mem_image.1 hℓ
    exact hS w o ho o' ho' hpre

theorem inner_eq_leafSupport (hS : S.NoNestedLives) (w : W) :
    S.inner w = leafSupport S.present S.life w := by
  ext h
  rw [mem_inner, mem_leafSupport, minLives_eq_image hS]
  simp

/-- Under no nesting, a weighting of the agents and its fibre sums over equal lives have the same
masses. -/
theorem leafMass_eq_mass_fiber (hS : S.NoNestedLives) (u : W → O → ℝ) (w : W) (h : List α) :
    leafMass S.present S.life u w h =
      S.mass (fun w ℓ => ∑ o ∈ (S.present w).filter (S.life w · = ℓ), u w o) w h := by
  rw [mass, minLives_eq_image hS, leafMass]
  rw [← sum_fiberwise_of_maps_to (g := S.life w) (t := (S.present w).image (S.life w))
    (fun o ho => mem_image_of_mem _ ho)]
  refine sum_congr rfl fun ℓ _ => ?_
  split_ifs with hc
  · exact sum_congr rfl fun o ho => ite_eq_left ((mem_filter.1 ho).2 ▸ hc)
  · exact sum_eq_zero fun o ho => ite_eq_right ((mem_filter.1 ho).2 ▸ hc)

theorem mass_congr {v₁ v₂ : W → List α → ℝ} {w : W} (h : ∀ ℓ ∈ S.minLives w, v₁ w ℓ = v₂ w ℓ)
    (k : List α) : S.mass v₁ w k = S.mass v₂ w k :=
  sum_congr rfl fun ℓ hℓ => by rw [h ℓ hℓ]

/-- **Without nested lives the two characterisations coincide**: a positive weighting of the
agents balanced over their lives exists iff a positive weighting of the minimal lives balanced
over the inner histories does. -/
theorem lifeBalancedSolvable_iff_of_noNestedLives (hS : S.NoNestedLives) :
    S.LifeBalancedSolvable ↔ S.BalancedSolvable := by
  constructor
  · rintro ⟨v, hv, hb⟩
    refine ⟨fun w ℓ => ∑ o ∈ (S.present w).filter (S.life w · = ℓ), v w o, fun w ℓ hℓ => ?_,
      fun h hna w w' hw hw' => ?_⟩
    · rw [minLives_eq_image hS] at hℓ
      obtain ⟨o, ho, rfl⟩ := mem_image.1 hℓ
      exact sum_pos (fun o' ho' => hv w o' (mem_filter.1 ho').1) ⟨o, mem_filter.2 ⟨ho, rfl⟩⟩
    · rw [inner_eq_leafSupport hS] at hw hw'
      rw [← leafMass_eq_mass_fiber hS, ← leafMass_eq_mass_fiber hS]
      exact hb h hna w w' hw hw'
  · rintro ⟨v, hv, hb⟩
    let m : W → List α → ℕ := fun w ℓ => ((S.present w).filter (S.life w · = ℓ)).card
    have hm : ∀ w, ∀ o ∈ S.present w, (0 : ℝ) < m w (S.life w o) := fun w o ho => by
      have : 0 < m w (S.life w o) := card_pos.2 ⟨o, mem_filter.2 ⟨ho, rfl⟩⟩
      exact_mod_cast this
    have hmin : ∀ w, ∀ o ∈ S.present w, S.life w o ∈ S.minLives w := fun w o ho => by
      rw [minLives_eq_image hS]; exact mem_image_of_mem _ ho
    refine ⟨fun w o => v w (S.life w o) / m w (S.life w o),
      fun w o ho => div_pos (hv w _ (hmin w o ho)) (hm w o ho), fun h hna w w' hw hw' => ?_⟩
    have hfib : ∀ w, ∀ ℓ ∈ S.minLives w,
        ∑ o ∈ (S.present w).filter (S.life w · = ℓ), v w (S.life w o) / m w (S.life w o) =
          v w ℓ := fun w ℓ hℓ => by
      rw [minLives_eq_image hS] at hℓ
      obtain ⟨o₀, ho₀, rfl⟩ := mem_image.1 hℓ
      rw [sum_congr rfl fun o ho => by rw [(mem_filter.1 ho).2], sum_const, nsmul_eq_mul]
      have := (hm w o₀ ho₀).ne'
      field_simp
      simp only [m]; ring
    rw [leafMass_eq_mass_fiber hS, leafMass_eq_mass_fiber hS, mass_congr (w := w) (hfib w),
      mass_congr (w := w') (hfib w')]
    rw [← inner_eq_leafSupport hS] at hw hw'
    exact hb h hna w w' hw hw'

/-- **Without nested lives, the faithful and the formal desiderata are equally satisfiable.** -/
theorem exists_lifeDesiderata_iff_exists_desiderata [DecidableEq W] (hS : S.NoNestedLives) :
    (∃ a, S.LifeDesiderata a) ↔ ∃ Q : Theory W α, Desiderata S Q ∧ ∀ E h, 0 ≤ Q E h := by
  rw [exists_lifeDesiderata_iff, exists_desiderata_iff,
    lifeBalancedSolvable_iff_of_noNestedLives hS]

end Setup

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

/-! ### The impossibility as a certificate -/

theorem minLives_H : setup.minLives .H = {hTue .A} := by decide
theorem minLives_T : setup.minLives .T = {hTue .A, hTue .B} := by decide

/-- **The duplication imbalance of Duplicate Sleeping Beauty**, as a certificate: Sunday counted
`+1` in tails and `-1` in heads, room `A` counted the other way round. Every minimal life
collects `0`, except the tails life in room `B`, which collects `+1`. -/
noncomputable def imbalance (c : Coin) (h : List Obs) : ℝ :=
  if h = hSun then (if c = .T then 1 else -1)
  else if h = hTue .A then (if c = .H then 1 else -1) else 0

theorem certificate_imbalance : setup.Certificate imbalance := by
  have hne : hTue .A ≠ hSun := by decide
  refine ⟨fun c h h0 => ?_, fun h => ?_, fun c ℓ hℓ => ?_, .T, hTue .B,
    by rw [minLives_T]; simp, ?_⟩
  · by_cases h1 : h = hSun
    · subst h1; exact ⟨nonAnthropic_hSun, by cases c <;> decide⟩
    by_cases h2 : h = hTue .A
    · subst h2; exact ⟨nonAnthropic_hTue .A, by cases c <;> decide⟩
    · simp [imbalance, h1, h2] at h0
  · rw [Coin.sum_eq]
    by_cases h1 : h = hSun
    · subst h1; simp [imbalance]
    by_cases h2 : h = hTue .A
    · subst h2; simp [imbalance, hne]
    · simp [imbalance, h1, h2]
  · cases c
    · rw [minLives_H, mem_singleton] at hℓ; subst hℓ
      simp [imbalance, hTue, hSun]
    · rw [minLives_T] at hℓ
      simp only [mem_insert, mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;> simp [imbalance, hTue, hSun]
  · simp [imbalance, hTue, hSun]

/-- **Armstrong's impossibility theorem, the Farkas way**: no nonnegative theory of Duplicate
Sleeping Beauty satisfies the three desiderata, because `imbalance` is a certificate
(`exists_desiderata_iff_not_certificate`). -/
example : ¬ ∃ Q : Theory Coin Obs, Desiderata setup Q ∧ ∀ E h, 0 ≤ Q E h := fun h =>
  (Setup.exists_desiderata_iff_not_certificate.1 h).2 ⟨_, certificate_imbalance⟩

/-- **One family's multiplier system does not decide satisfiability.** The Sunday family `{hSun}`
is exclusive, exhaustive and non-anthropic, and its system `∑_{f occurs in c} x_f = 1` has the
positive solution `x = 1`; yet no theory satisfies the desiderata. The balance condition of
`exists_desiderata_iff` has to hold on every non-anthropic history at once (here the room labels
break it). -/
theorem single_family_not_sufficient :
    setup.IsPartitionOn univ {hSun} ∧ setup.NonAnthropic hSun ∧
      (∀ c, ∑ f ∈ ({hSun} : Finset (List Obs)), setup.occurs c f * 1 = 1) ∧
      ¬ ∃ Q, Desiderata setup Q :=
  ⟨isPartitionOn_hSun univ, nonAnthropic_hSun,
    fun c => by rw [sum_singleton, Setup.occurs_eq_one (by rw [count_hSun]; omega), one_mul],
    no_desiderata⟩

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

end DSB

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

/-! ## Nonnegativity is needed -/

/-- The rooms occupied in each world of the signed example: `{0}`, `{0, 1, 2}`, `{2, 3}`. -/
def signedRooms : Fin 3 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {0, 1, 2}
  | 2 => {2, 3}

/-- The life of the copy in room `r`. -/
def signedLife (r : Fin 4) : List (VObs (Fin 4)) := [.sunday, .awake, .room r]

/-- **A setup where only signed theories satisfy the desiderata.** Three equiprobable worlds;
after Sunday Beauty is duplicated into the rooms `signedRooms w`, and each copy learns her room. -/
noncomputable def signed : Setup (Fin 3) (Fin 4) (VObs (Fin 4)) :=
  Setup.ofSplit (fun _ => 1 / 3) (fun _ => by norm_num) (by simp) signedRooms
    (fun _ => signedLife) 1

/-- The multipliers `1, -2, 2, -1` of the rooms: they sum to `1` in every world. -/
def signedMult : Fin 4 → ℝ := ![1, -2, 2, -1]

/-- The signed weighting: the multiplier of its room on each life. -/
def signedWeight (_ : Fin 3) (ℓ : List (VObs (Fin 4))) : ℝ :=
  match ℓ with
  | [_, _, .room r] => signedMult r
  | _ => 0

namespace Signed

theorem signedLife_prefix_iff {r r' : Fin 4} : signedLife r <+: signedLife r' ↔ r = r' := by
  constructor
  · intro h
    have := h.eq_of_length (by simp [signedLife])
    simpa [signedLife] using this
  · rintro rfl; exact List.prefix_rfl

theorem signedLife_injective : Function.Injective signedLife := fun r r' e =>
  signedLife_prefix_iff.1 (by rw [e])

theorem minLives_eq (w : Fin 3) : signed.minLives w = (signedRooms w).image signedLife := by
  fin_cases w <;> decide

theorem mem_inner_iff {w : Fin 3} {h : List (VObs (Fin 4))} :
    h ∈ signed.inner w ↔ ∃ r ∈ signedRooms w, h <+: signedLife r := by
  simp [Setup.mem_inner, minLives_eq]

theorem count_pos_iff {w : Fin 3} {h : List (VObs (Fin 4))} :
    0 < signed.count w h ↔ h ∈ signed.inner w := by
  rw [signed.coherent, mem_inner_iff]; rfl

theorem mass_eq (w : Fin 3) (h : List (VObs (Fin 4))) :
    signed.mass signedWeight w h =
      ∑ r ∈ signedRooms w, if h <+: signedLife r then signedMult r else 0 := by
  rw [Setup.mass, minLives_eq, sum_image fun r _ r' _ e => signedLife_injective e]
  rfl

theorem sum_signedMult (w : Fin 3) : ∑ r ∈ signedRooms w, signedMult r = 1 := by
  fin_cases w <;> norm_num [signedRooms, signedMult]

/-- The prefixes of a life: the trunk `[sunday, awake]` and its prefixes, or the life itself. -/
theorem prefix_signedLife {h : List (VObs (Fin 4))} {r : Fin 4} (hpre : h <+: signedLife r) :
    h <+: [.sunday, .awake] ∨ h = signedLife r := by
  rw [← List.mem_inits] at hpre
  simp only [signedLife, List.inits, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hpre
  rcases hpre with rfl | rfl | rfl | rfl <;> simp [signedLife]

theorem mass_trunk {h : List (VObs (Fin 4))} (hh : h <+: [.sunday, .awake]) (w : Fin 3) :
    signed.mass signedWeight w h = 1 := by
  rw [mass_eq, ← sum_signedMult w]
  exact sum_congr rfl fun r _ => ite_eq_left (hh.trans (by simp [signedLife]))

theorem mass_life (r : Fin 4) (w : Fin 3) :
    signed.mass signedWeight w (signedLife r) = if r ∈ signedRooms w then signedMult r else 0 := by
  rw [mass_eq]
  simp only [signedLife_prefix_iff]
  rw [sum_ite_eq]

theorem balanced : signed.Balanced signedWeight := by
  intro h hna w w' hw hw'
  obtain ⟨r, hr, hpre⟩ := mem_inner_iff.1 hw
  rcases prefix_signedLife hpre with ht | rfl
  · rw [mass_trunk ht, mass_trunk ht]
  · obtain ⟨r', hr', hpre'⟩ := mem_inner_iff.1 hw'
    obtain rfl := signedLife_prefix_iff.1 hpre'
    rw [mass_life, mass_life, ite_eq_left hr, ite_eq_left hr']

theorem balancedWeight_eq (w : Fin 3) (h : List (VObs (Fin 4))) :
    signed.balancedWeight signedWeight w h =
      if h ∈ signed.inner w then 1 / 3 * signed.mass signedWeight w h else 0 := by
  unfold Setup.balancedWeight
  split_ifs with hi hc
  · rfl
  · exact absurd (count_pos_iff.1 hc) hi
  · rfl

end Signed

open Signed in
/-- **Nonnegativity is needed in the characterisation.** In `signed` the theory built from the
multipliers `1, -2, 2, -1` satisfies Simple Bayes, regularity and total probability, but no
nonnegative theory does: Sunday's history is non-anthropic and inner in every world, so the
multipliers of the rooms of each world sum to the same constant, and world `0` against world `1`
forces the multipliers of rooms `1` and `2` to sum to `0`. So `exists_desiderata_iff` fails
without `∀ E h, 0 ≤ Q E h`; Armstrong's "probability distribution `Q`" carries weight. -/
theorem signed_desiderata :
    Desiderata signed (Theory.ofWeights (signed.balancedWeight signedWeight)) ∧
      ¬ ∃ Q, Desiderata signed Q ∧ ∀ E h, 0 ≤ Q E h := by
  have hZ : ∑ w, signed.balancedWeight signedWeight w [] = 1 := by
    simp only [balancedWeight_eq, mem_inner_iff, List.nil_prefix, and_true,
      mass_trunk List.nil_prefix, Fin.sum_univ_three]
    simp [signedRooms]; norm_num
  refine ⟨⟨simpleBayes_balancedWeight balanced, fun E h ⟨w, hw, hc⟩ => ?_,
    totalProbability_balancedWeight (by rw [hZ]; norm_num)⟩, ?_⟩
  · rw [Theory.ofWeights, hZ, div_one]
    obtain ⟨r, hr, hpre⟩ := mem_inner_iff.1 (count_pos_iff.1 hc)
    rcases prefix_signedLife hpre with ht | rfl
    · have : ∀ u, signed.balancedWeight signedWeight u h = 1 / 3 := fun u => by
        rw [balancedWeight_eq, mass_trunk ht, ite_eq_left]
        · ring
        · refine mem_inner_iff.2 ?_
          fin_cases u
          · exact ⟨0, by decide, ht.trans (by simp [signedLife])⟩
          · exact ⟨0, by decide, ht.trans (by simp [signedLife])⟩
          · exact ⟨2, by decide, ht.trans (by simp [signedLife])⟩
      rw [sum_congr rfl fun u _ => this u, sum_const, nsmul_eq_mul]
      have : (0 : ℝ) < E.card := by exact_mod_cast card_pos.2 ⟨w, hw⟩
      positivity
    · have : ∀ u, signed.balancedWeight signedWeight u (signedLife r) =
          signedMult r / 3 * if r ∈ signedRooms u then 1 else 0 := fun u => by
        rw [balancedWeight_eq, mass_life]
        by_cases hu : r ∈ signedRooms u
        · rw [ite_eq_left (mem_inner_iff.2 ⟨r, hu, List.prefix_rfl⟩), ite_eq_left hu,
            ite_eq_left hu]; ring
        · rw [ite_eq_right hu, ite_eq_right hu]
          split_ifs <;> ring
      rw [sum_congr rfl fun u _ => this u, ← mul_sum, sum_boole]
      have hm : signedMult r ≠ 0 := by fin_cases r <;> simp [signedMult]
      have : (0 : ℝ) < (E.filter fun u => r ∈ signedRooms u).card := by
        exact_mod_cast card_pos.2 ⟨w, mem_filter.2 ⟨hw, hr⟩⟩
      exact mul_ne_zero (div_ne_zero hm (by norm_num)) this.ne'
  · rintro ⟨Q, hQ, hnn⟩
    obtain ⟨v, hv, hb⟩ := balancedSolvable_of_desiderata hQ hnn
    have hna0 : signed.NonAnthropic [] := fun w => by fin_cases w <;> decide
    have hnaL : signed.NonAnthropic (signedLife 0) := fun w => by fin_cases w <;> decide
    have hm : ∀ w h, signed.mass v w h =
        ∑ r ∈ signedRooms w, if h <+: signedLife r then v w (signedLife r) else 0 := fun w h => by
      rw [Setup.mass, minLives_eq,
        sum_image fun r _ r' _ e => signedLife_injective e]
    have i0 : ∀ w, [] ∈ signed.inner w := fun w => by fin_cases w <;> decide
    have e1 := hb [] hna0 0 1 (i0 0) (i0 1)
    have e2 := hb (signedLife 0) hnaL 0 1 (by decide) (by decide)
    simp only [hm, List.nil_prefix, ite_true, signedLife_prefix_iff] at e1 e2
    simp [signedRooms] at e1 e2
    have p1 := hv 1 (signedLife 1) (by rw [minLives_eq]; decide)
    have p2 := hv 1 (signedLife 2) (by rw [minLives_eq]; decide)
    linarith

/-! ## The faithful reading: the dead copy and inert duplication -/

/-- The lives of the dead-copy setup. World `true`: a copy that stops after `[0]`, and two copies
that see `[0, 1]` and then `2` or `3`; world `false`: one life `[0, 1, 2]`. -/
def deadCopyLife : Bool → Fin 3 → List ℕ
  | true, 0 => [0]
  | true, 1 => [0, 1, 2]
  | true, 2 => [0, 1, 3]
  | false, _ => [0, 1, 2]

/-- The agents of the dead-copy setup. -/
def deadCopyPresent : Bool → Finset (Fin 3)
  | true => univ
  | false => {1}

/-- **The dead-copy setup.** Every history has at most one agent-stage in
each world. -/
noncomputable def deadCopy : Setup Bool (Fin 3) ℕ where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  sum_prior := by norm_num
  present := deadCopyPresent
  life := deadCopyLife
  count w h := if ∃ o ∈ deadCopyPresent w, h <+: deadCopyLife w o then 1 else 0
  coherent w h := by split_ifs with hh <;> simp [hh]

namespace DeadCopy

theorem nonAnthropic (h : List ℕ) : deadCopy.NonAnthropic h := fun w => by
  show (if _ then 1 else 0) ≤ 1; split_ifs <;> omega

theorem minLives_eq (w : Bool) : deadCopy.minLives w = if w then {[0]} else {[0, 1, 2]} := by
  cases w <;> decide

end DeadCopy

open DeadCopy in
/-- **The dead copy separates the two readings.** In `deadCopy` a nonnegative theory satisfies the
three desiderata as formalised (`v = 1` on the minimal lives is balanced), but no probability
distribution on the agents does: balance at `[0, 1]` and at `[0, 1, 2]` forces weight `0` on the
copy that goes on to `3`. The setup has nested lives, as it must
(`exists_lifeDesiderata_iff_exists_desiderata`). -/
theorem deadCopy_separates :
    (∃ Q : Theory Bool ℕ, Desiderata deadCopy Q ∧ ∀ E h, 0 ≤ Q E h) ∧
      ¬ (∃ a, deadCopy.LifeDesiderata a) ∧ ¬ deadCopy.NoNestedLives := by
  refine ⟨exists_desiderata_iff.2 ⟨⟨false, ⟨1, by simp [deadCopy, deadCopyPresent]⟩⟩,
    fun _ _ => 1, fun _ _ _ => one_pos, fun h _ w w' hw hw' => ?_⟩, fun ⟨a, ha⟩ => ?_, fun hS => ?_⟩
  · have key : ∀ u, h ∈ deadCopy.inner u → deadCopy.mass (fun _ _ => (1 : ℝ)) u h = 1 :=
      fun u hu => by
        obtain ⟨ℓ, hℓ, hp⟩ := Setup.mem_inner.1 hu
        rw [minLives_eq] at hℓ
        rw [Setup.mass, minLives_eq]
        cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false, mem_singleton] at hℓ ⊢ <;>
          subst hℓ <;> rw [sum_singleton, ite_eq_left hp]
    rw [key w hw, key w' hw']
  · obtain ⟨-, v, hv, hb⟩ := Setup.exists_lifeDesiderata_iff.1 ⟨a, ha⟩
    have e1 := hb [0, 1] (nonAnthropic _) true false (by decide) (by decide)
    have e2 := hb [0, 1, 2] (nonAnthropic _) true false (by decide) (by decide)
    simp [leafMass, deadCopy, deadCopyPresent, deadCopyLife, Fin.sum_univ_three] at e1 e2
    have := hv true 2 (by simp [deadCopy, deadCopyPresent])
    linarith
  · have := hS true 0 (by simp [deadCopy, deadCopyPresent]) 1 (by simp [deadCopy, deadCopyPresent])
      (by decide)
    simp [deadCopy, deadCopyLife] at this


section InertFaithful

open Duplication

theorem inert_leafMass (v : Coin → Option Side → ℝ) (c : Coin) (h : List Obs) :
    leafMass inert.present inert.life v c h = match c with
      | .H => (if h <+: hTue .A then v .H (some .A) else 0) + (if h <+: hSun then v .H none else 0)
      | .T => (if h <+: hTue .A then v .T (some .A) else 0) +
          (if h <+: hTue .B then v .T (some .B) else 0) := by
  cases c <;> simp only [leafMass, inert, Setup.ofSplit] <;> rw [sum_pair (by decide)]

/-- **Inert duplication under the faithful reading.** A probability distribution `a` on the agents
of the inert-duplicate problem satisfies the three desiderata iff the dead duplicate weighs as
much as the tails copy in room `B`, and the two room-`A` copies weigh the same. So the heads world
is *not* exempt from the room labels' constraints (`hTue A` is a history of both worlds), and the
escape is not that the labels stop being exhaustive in heads: it is that the dead duplicate's
weight exactly offsets the second tails copy. In every such theory the dead duplicate and room `B`
get the same probability, and room `A` gets `1 - 2 Q(h₂)`; Armstrong's `3/4, 1/4, 1/4` is not of
this form (`inert_not_three_quarters`), the census `1/2, 1/4, 1/4` is. -/
theorem inert_lifeDesiderata_iff {a : Coin → Option Side → ℝ}
    (ha : ∀ c, ∀ o ∈ inert.present c, 0 < a c o) :
    inert.LifeDesiderata a ↔ a .H none = a .T (some .B) ∧ a .H (some .A) = a .T (some .A) := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  rw [Setup.lifeDesiderata_iff ha ⟨.H, ⟨some .A, by simp [inert, Setup.ofSplit]⟩⟩]
  have hsupp : ∀ c h, h ∈ leafSupport inert.present inert.life c ↔
      (h <+: hTue .A ∨ (c = .H ∧ h <+: hSun) ∨ (c = .T ∧ h <+: hTue .B)) := fun c h => by
    rw [mem_leafSupport]
    cases c <;> simp [inert, Setup.ofSplit]
  have hna0 : inert.NonAnthropic [] := fun c => by cases c <;> decide
  have hnaA : inert.NonAnthropic (hTue .A) := fun c => by cases c <;> decide
  constructor
  · intro hb
    have e1 := hb [] hna0 .H .T ((hsupp _ _).2 (.inl List.nil_prefix))
      ((hsupp _ _).2 (.inl List.nil_prefix))
    have e2 := hb (hTue .A) hnaA .H .T ((hsupp _ _).2 (.inl List.prefix_rfl))
      ((hsupp _ _).2 (.inl List.prefix_rfl))
    simp only [inert_leafMass, hpr, List.nil_prefix, ite_true, List.prefix_rfl] at e1 e2
    have h3 : ¬ hTue .A <+: hSun := by decide
    have h4 : ¬ hTue .A <+: hTue .B := by decide
    simp only [h3, h4, ite_false, add_zero] at e2
    have e2' : a .H (some .A) = a .T (some .A) := by linarith
    refine ⟨?_, e2'⟩
    linarith
  · rintro ⟨e1, e2⟩
    have toT : ∀ h, inert.NonAnthropic h → ∀ c, h ∈ leafSupport inert.present inert.life c →
        leafMass inert.present inert.life (fun c o => a c o / inert.prior c) c h =
          leafMass inert.present inert.life (fun c o => a c o / inert.prior c) .T h := by
      intro h hna c hc
      cases c
      · rw [hsupp] at hc
        have hmon : h ≠ hMon := by
          rintro rfl; have := hna .T; revert this; decide
        rcases hc with hc | ⟨-, hc⟩ | ⟨h0, -⟩
        · rcases DSB.prefix_hTue_iff.1 hc with rfl | rfl | rfl | rfl
          · simp [inert_leafMass, hpr, e1, e2]
          · simp [inert_leafMass, hpr, e1, e2, hTue, hSun]
          · exact absurd rfl hmon
          · simp [inert_leafMass, hpr, e2, hTue, hSun]
        · have : h = [] ∨ h = hSun := by
            rw [← List.mem_inits] at hc; simpa [hSun, List.inits] using hc
          rcases this with rfl | rfl
          · simp [inert_leafMass, hpr, e1, e2]
          · simp [inert_leafMass, hpr, e1, e2, hTue, hSun]
        · exact absurd h0 (by decide)
      · rfl
    intro h hna w w' hw hw'
    rw [toT h hna w hw, toT h hna w' hw']

/-- The census theory is a faithful witness under inert duplication. -/
theorem inert_lifeDesiderata_census :
    inert.LifeDesiderata fun c _ => inert.prior c / 2 :=
  ⟨fun c _ _ => div_pos (inert.prior_pos c) two_pos, desiderata_inert⟩

end InertFaithful

end SOA.Papers.Armstrong.Impossibility
