import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

/-!
# De se update rules on centred possibilities: the common core

The literature on Sleeping Beauty disagrees about one thing: how a credence over **centred**
possibilities (world, person-stage) is to be revised. This file states the competing rules as
operations on one kind of object and classifies them by the principles they satisfy. The files
under `SOA/Papers/{Halpern,Meacham,Titelbaum,Bostrom,Dorr,DraperPust,Arntzenius}` formalise the
individual papers on top of it.

## Objects

* `Evidence W S := W → Finset S`: an **information set**. `K w` is the set of centres (stages) of
  world `w` compatible with the agent's present evidence. This is Halpern's `K_i(r, m)` cut by
  runs (`K_i(r,m)({r'})`), and Meacham's set of doxastic alternatives.
  `K.worlds` are the doxastic worlds (`R(K_i(r, m))`), `K.Sync` says that each world has at most
  one centre (Halpern's synchrony, for this information set), `K.Uniform` that all doxastic
  worlds have the same number.
* `Rule W S := Evidence W S → W → S → ℚ`: a centred credence for each information set.
  `P.world K w` is the credence in world `w`; `P.mass K K'` is the credence `P K` gives to the
  centred proposition `K'`.

## The rules

* `cc hp`: **centred conditionalization** on a hypothetical prior `hp` over centres (Meacham §2;
  Lewis 1979 as read by Elga and Lewis).
* `elga π := cc (fun w _ => π w)`: **Halpern's "Elga approach"**: every point of the information
  set on run `w` gets the probability of `w`, then normalise.
* `comp π hp`: **compartmentalized conditionalization** (Meacham §2): condition the world prior
  `π` on the doxastic worlds, then split each world among its centres in proportion to `hp`.
  Its world marginal is **Halpern's HT approach**.
* `ht π := comp π 1`: the HT approach with the uniform split, which is also **Bostrom's hybrid
  model** (`ht_eq_ssa_self`).
* `ssa π K₀`: the self-sampling rule with a **fixed** reference class `K₀` followed by centred
  conditionalization: Lewis's halfer when `K₀` is the set of awakenings.

## The principles

* `Rule.CC`: centred conditionalization: stronger centred evidence conditions the credence.
* `Rule.RL`: Titelbaum's *Relevance-Limiting Thesis*: evidence that eliminates no world changes
  no credence about worlds.
* `Rule.SyncPrinciple π`: on an information set with at most one centre per world the credence
  in worlds is the prior conditioned on the doxastic worlds. **This is stronger than the case
  Halpern calls "relatively noncontroversial".** His synchrony is a property of a system (the
  agent knows the time). `Evidence.Sync` has no time coordinate: it also holds of sets such as
  {heads-Monday, tails-Tuesday} and of the coloured-paper sets of `Tagging.lean`, whose centres
  lie on different days. The principle is stated as Bayes on worlds (the prior conditioned on
  `K.worlds`), with no reference to either approach; both `ht` and `elga` satisfy it
  (`ht_sync`, `elga_sync`). Titelbaum argues for it through (PEP).
  Restricted to same-day sets it no longer determines Elga's rule:
  `cc_mul_world_of_subset_singleton`.
* `Rule.Indifferent`: Elga's restricted indifference: equal credence in the centres of one world.

## Main results

* `cc_CC`: every hypothetical-prior rule satisfies `CC`. `eq_cc_of_CC` is the converse below
  one information set and is the definition of `CC` rewritten.
* `world_eq_elga_of_CC_of_sync`, `apply_eq_elga_of_CC_of_sync`: **`CC` and `SyncPrinciple`
  determine Elga's rule**, and when two worlds are open they force indifference as well. The
  indifference comes from applying `SyncPrinciple` to pairs of centres on different days (Halpern:
  "that use of the Principle of Indifference is implicit in the assumption that the relative
  probability of `(r₁, m)` and `(r₂, m)` is the same for `m = 1` and `m = 2`"). With the
  principle only for same-day sets, `CC` leaves a one-parameter family on Sleeping Beauty
  (`cc_mul_world_of_subset_singleton`, `discounted_awake` in `Tagging.lean`: any waking credence
  strictly between `θ / (2 - θ)` and `θ`).
* `world_eq_ht_of_RL_of_sync`: **`RL` and `SyncPrinciple` determine the HT world credence.** A
  two-line consequence: pick one centre per world.
* `elga_eq_ht_iff`: **Halpern's Lemma 3.1**: the two approaches agree exactly on uniform
  information sets.
* `not_CC_sync_RL`: the **trilemma**: on an information set whose worlds differ in their number
  of centres no rule satisfies `CC`, `RL` and the synchronous case. `elga` satisfies the first and
  third (`elga_CC`, `elga_sync`), `ht` the second and third (`ht_RL`, `ht_sync`).
* `not_CC_RL_of_regular`: **Meacham's incompatibility** of centred conditionalization with
  conditionalization on worlds, for every regular rule; no assumption on the synchronous case.
* `ssa_world`, `ssa_world_self`, `ssa_not_sync`: the fixed-reference-class rule keeps the prior
  on its reference class and afterwards weighs a world by the fraction of its centres that
  remain; it satisfies `CC` (`ssa_CC`) and gives up the synchronous case.

| rule | `CC` | `RL` | synchronous case |
|---|---|---|---|
| `elga` (Elga, Dorr, Titelbaum) | yes | no | yes |
| `ht`, `comp` (Halpern, Meacham, Bostrom) | no | yes | yes |
| `ssa π K₀` (Lewis) | yes | at `K₀` only | no |

The "no" entries hold on every information set that is not uniform (`elga_not_RL`, `ht_not_CC`,
`ssa_not_sync`), and no rule has three "yes" (`not_CC_sync_RL`). "Synchronous case" is
`SyncPrinciple`, the strong form above. Lewis's rule fails it already on a same-day set
("it is Monday"), and there it changes the world credence with no world eliminated, so it gives
up `RL` as well.
* `ht_world_of_worlds_subset`, `ht_reflection`: **Halpern's Theorem 4.2 and the partition case
  of Theorem 4.3**: the HT credence in worlds updates by conditioning on the worlds still open
  and is a mixture of the later credences when these partition the worlds (then with explicit
  weights; Halpern's theorem, under perfect recall, gives existence of weights for nested or
  disjoint run sets and does not claim these weights). `elga_reflection`: the Elga credence is a
  mixture of the later credences when the **centres** are conserved. Each rule obeys Reflection
  along its own conservation law.

## Fidelity

The paper sections of `SOA/Papers/DeSe/Instances.lean` quote the sources against these
statements and carry the negative tests. Non-vacuity of the principles: `elga_CC`, `elga_sync`,
`elga_indifferent`, `elga_normalized`; `ht_RL`, `ht_sync`, `ht_indifferent`, `ht_normalized`.

## References

* J. Y. Halpern, *Sleeping Beauty reconsidered: conditioning and reflection in asynchronous
  systems*, Oxford Studies in Epistemology 1 (2005) 111–142,
  doi:10.1093/oso/9780199285891.003.0005; arXiv:cs/0410050.
* C. J. G. Meacham, *Sleeping Beauty and the dynamics of de se beliefs*, Philosophical Studies
  138 (2008) 245–269, doi:10.1007/s11098-006-9036-1.
* M. G. Titelbaum, *The relevance of self-locating beliefs*, Philosophical Review 117 (2008)
  555–606, doi:10.1215/00318108-2008-016.
* N. Bostrom, *Sleeping Beauty and self-location: a hybrid model*, Synthese 157 (2007) 59–78,
  doi:10.1007/s11229-006-9010-7.
-/

open Finset

namespace SOA.Papers.DeSe

variable {W S : Type*}

/-- An information set: for each world the centres compatible with the present evidence. -/
abbrev Evidence (W S : Type*) := W → Finset S

namespace Evidence

/-- Synchrony at this information set: at most one centre in each world. -/
def Sync (K : Evidence W S) : Prop := ∀ w, (K w).card ≤ 1

variable [Fintype W]

/-- The doxastic worlds: those with a compatible centre. -/
def worlds (K : Evidence W S) : Finset W := univ.filter fun w => (K w).Nonempty

@[simp] theorem mem_worlds {K : Evidence W S} {w : W} : w ∈ K.worlds ↔ (K w).Nonempty := by
  simp [worlds]

/-- All doxastic worlds have the same number of centres. -/
def Uniform (K : Evidence W S) : Prop :=
  ∀ w ∈ K.worlds, ∀ w' ∈ K.worlds, (K w).card = (K w').card

theorem Sync.card_eq_one {K : Evidence W S} (hK : K.Sync) {w : W} (hw : w ∈ K.worlds) :
    (K w).card = 1 :=
  le_antisymm (hK w) (Finset.card_pos.2 (mem_worlds.1 hw))

theorem Sync.uniform {K : Evidence W S} (hK : K.Sync) : K.Uniform :=
  fun _ hw _ hw' => (hK.card_eq_one hw).trans (hK.card_eq_one hw').symm

end Evidence

/-- A centred credence rule: the credence of being at centre `(w, s)` given the information set. -/
abbrev Rule (W S : Type*) := Evidence W S → W → S → ℚ

section Normalisers

variable [Fintype W]

/-- The normaliser of the Elga approach: prior times number of centres. -/
def elgaMass (π : W → ℚ) (K : Evidence W S) : ℚ := ∑ w, π w * (K w).card

/-- The normaliser of the HT approach: the prior of the doxastic worlds. -/
def htMass (π : W → ℚ) (K : Evidence W S) : ℚ := ∑ w ∈ K.worlds, π w

variable {π : W → ℚ} {K : Evidence W S}

theorem elgaMass_eq_sum_worlds (π : W → ℚ) (K : Evidence W S) :
    elgaMass π K = ∑ w ∈ K.worlds, π w * (K w).card := by
  rw [elgaMass, Evidence.worlds, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp

theorem htMass_pos (hπ : ∀ w, 0 < π w) (hK : K.worlds.Nonempty) : 0 < htMass π K :=
  Finset.sum_pos (fun w _ => hπ w) hK

theorem elgaMass_pos (hπ : ∀ w, 0 < π w) (hK : K.worlds.Nonempty) : 0 < elgaMass π K := by
  rw [elgaMass_eq_sum_worlds]
  refine Finset.sum_pos (fun w hw => mul_pos (hπ w) ?_) hK
  exact_mod_cast Finset.card_pos.2 (Evidence.mem_worlds.1 hw)

theorem elgaMass_eq_htMass_of_sync (hK : K.Sync) : elgaMass π K = htMass π K := by
  rw [elgaMass_eq_sum_worlds, htMass]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hK.card_eq_one hw]; simp

/-- Uniformity in terms of the two normalisers. -/
theorem uniform_iff (hπ : ∀ w, 0 < π w) :
    K.Uniform ↔ ∀ w ∈ K.worlds, ((K w).card : ℚ) * htMass π K = elgaMass π K := by
  constructor
  · intro h w hw
    rw [elgaMass_eq_sum_worlds, htMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    rw [h w hw w' hw']; ring
  · intro h w hw w' hw'
    have hV : 0 < htMass π K := htMass_pos hπ ⟨w, hw⟩
    have e : ((K w).card : ℚ) * htMass π K = (K w').card * htMass π K :=
      (h w hw).trans (h w' hw').symm
    exact_mod_cast mul_right_cancel₀ hV.ne' e

end Normalisers

/-! ## The rules -/

section Rules

variable [Fintype W] [DecidableEq S]

/-- **Centred conditionalization** on a hypothetical prior over centres: restrict the prior to
the information set and normalise. -/
def cc (hp : W → S → ℚ) : Rule W S :=
  fun K w s => if s ∈ K w then hp w s / ∑ w', ∑ s' ∈ K w', hp w' s' else 0

/-- **Halpern's Elga approach**: each point of the information set on run `w` gets the
probability of `w`; normalise. -/
def elga (π : W → ℚ) : Rule W S := cc fun w _ => π w

/-- **Compartmentalized conditionalization** (Meacham): the world prior conditioned on the
doxastic worlds, each world split among its centres in proportion to `hp`. -/
def comp (π : W → ℚ) (hp : W → S → ℚ) : Rule W S :=
  fun K w s => if s ∈ K w then π w / htMass π K * (hp w s / ∑ s' ∈ K w, hp w s') else 0

/-- **The HT approach** with the uniform split of a run among its points; Bostrom's hybrid
model. -/
def ht (π : W → ℚ) : Rule W S := comp π fun _ _ => 1

/-- **Self-sampling with the fixed reference class `K₀`**, then centred conditionalization. -/
def ssa (π : W → ℚ) (K₀ : Evidence W S) : Rule W S :=
  cc fun w s => if s ∈ K₀ w then π w / (K₀ w).card else 0

end Rules

namespace Rule

/-- The credence in world `w`. -/
def world (P : Rule W S) (K : Evidence W S) (w : W) : ℚ := ∑ s ∈ K w, P K w s

variable [Fintype W]

/-- The credence that `P K` gives to the centred proposition `K'`. -/
def mass (P : Rule W S) (K K' : Evidence W S) : ℚ := ∑ w, ∑ s ∈ K' w, P K w s

/-- Credences are nonnegative. -/
def Nonneg (P : Rule W S) : Prop := ∀ K w s, 0 ≤ P K w s

/-- Credences sum to one whenever some world is open. -/
def Normalized (P : Rule W S) : Prop := ∀ K, K.worlds.Nonempty → ∑ w, P.world K w = 1

/-- **Centred conditionalization**: on stronger centred evidence `K' ≤ K` of positive credence
the new credence is the old one conditioned on `K'`. -/
def CC (P : Rule W S) : Prop :=
  ∀ K K', K' ≤ K → P.mass K K' ≠ 0 → ∀ w, ∀ s ∈ K' w, P K' w s = P K w s / P.mass K K'

/-- **The Relevance-Limiting Thesis**: information sets with the same doxastic worlds give the
same credence about worlds. -/
def RL (P : Rule W S) : Prop := ∀ K K', K.worlds = K'.worlds → ∀ w, P.world K w = P.world K' w

open Classical in
/-- **The synchronous case**, in a strong form: with at most one centre per world, the credence
in worlds is Bayes on worlds, the prior conditioned on the doxastic worlds `K.worlds`. The
centres of different worlds need not be simultaneous (see the module docstring). That the HT
approach satisfies it is a lemma (`ht_sync`), not part of the definition. -/
def SyncPrinciple (π : W → ℚ) (P : Rule W S) : Prop :=
  ∀ K, K.Sync → ∀ w, P.world K w = if w ∈ K.worlds then π w / ∑ w' ∈ K.worlds, π w' else 0

open Classical in
/-- `SyncPrinciple` in terms of the normaliser `htMass` (the prior mass of the doxastic
worlds). -/
theorem syncPrinciple_iff {π : W → ℚ} {P : Rule W S} :
    P.SyncPrinciple π ↔
      ∀ K, K.Sync → ∀ w, P.world K w = if (K w).Nonempty then π w / htMass π K else 0 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by
    rw [htMass]
    exact iff_of_eq (congrArg _ (if_congr Evidence.mem_worlds rfl rfl))

/-- **Elga's restricted indifference**: the centres of one world are equally likely. -/
def Indifferent (P : Rule W S) : Prop := ∀ K w, ∀ s ∈ K w, ∀ s' ∈ K w, P K w s = P K w s'

end Rule

/-! ## Values of the rules -/

section Values

variable [Fintype W] [DecidableEq S] {π : W → ℚ} {K : Evidence W S}

theorem cc_apply (hp : W → S → ℚ) {w : W} {s : S} (hs : s ∈ K w) :
    cc hp K w s = hp w s / ∑ w', ∑ s' ∈ K w', hp w' s' := ite_eq_left hs

/-- The credence of centred conditionalization in a world. -/
theorem cc_world (hp : W → S → ℚ) (K : Evidence W S) (w : W) :
    (cc hp).world K w = (∑ s ∈ K w, hp w s) / ∑ w', ∑ s' ∈ K w', hp w' s' := by
  rw [Rule.world, Finset.sum_congr rfl fun s hs => cc_apply hp hs, Finset.sum_div]

theorem elga_apply (π : W → ℚ) {w : W} {s : S} (hs : s ∈ K w) :
    elga π K w s = π w / elgaMass π K := by
  rw [elga, cc_apply _ hs, elgaMass]
  congr 1
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The Elga credence in a world: prior times number of centres, normalised. -/
theorem elga_world (π : W → ℚ) (K : Evidence W S) (w : W) :
    (elga π).world K w = π w * (K w).card / elgaMass π K := by
  rw [Rule.world, Finset.sum_congr rfl fun s hs => elga_apply π hs, Finset.sum_const,
    nsmul_eq_mul]
  ring

theorem comp_apply (π : W → ℚ) (hp : W → S → ℚ) {w : W} {s : S} (hs : s ∈ K w) :
    comp π hp K w s = π w / htMass π K * (hp w s / ∑ s' ∈ K w, hp w s') := ite_eq_left hs

/-- **The world credence of compartmentalized conditionalization does not depend on the split**:
it is the prior conditioned on the doxastic worlds (the HT approach). -/
theorem comp_world (π : W → ℚ) {hp : W → S → ℚ} {w : W} (h : ∑ s ∈ K w, hp w s ≠ 0) :
    (comp π hp).world K w = π w / htMass π K := by
  rw [Rule.world, Finset.sum_congr rfl fun s hs => comp_apply π hp hs, ← Finset.mul_sum,
    ← Finset.sum_div, div_self h, mul_one]

theorem ht_apply (π : W → ℚ) {w : W} {s : S} (hs : s ∈ K w) :
    ht π K w s = π w / htMass π K / (K w).card := by
  rw [ht, comp_apply _ _ hs, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- The HT credence in a world. -/
theorem ht_world (π : W → ℚ) (K : Evidence W S) (w : W) :
    (ht π).world K w = if (K w).Nonempty then π w / htMass π K else 0 := by
  split_ifs with h
  · refine comp_world π ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_pos.2 h).ne'
  · rw [Rule.world, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]

theorem ssa_apply (π : W → ℚ) {K₀ : Evidence W S} (hK : K ≤ K₀) {w : W} {s : S} (hs : s ∈ K w) :
    ssa π K₀ K w s =
      π w / (K₀ w).card / ∑ w', π w' * (K w').card / (K₀ w').card := by
  rw [ssa, cc_apply _ hs, ite_eq_left (hK w hs)]
  congr 1
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_congr rfl fun s' hs' => ite_eq_left (hK w' hs'), Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The fixed-reference-class rule**: below its reference class a world is weighed by the
prior times the fraction of its centres that remain. -/
theorem ssa_world (π : W → ℚ) {K₀ : Evidence W S} (hK : K ≤ K₀) (w : W) :
    (ssa π K₀).world K w =
      π w * (K w).card / (K₀ w).card / ∑ w', π w' * (K w').card / (K₀ w').card := by
  rw [Rule.world, Finset.sum_congr rfl fun s hs => ssa_apply π hK hs, Finset.sum_const,
    nsmul_eq_mul]
  ring

omit [DecidableEq S] in
private theorem sum_prior_mul_card_div_card (π : W → ℚ) (K : Evidence W S) :
    ∑ w', π w' * (K w').card / (K w').card = htMass π K := by
  rw [htMass, Evidence.worlds, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w' _ => ?_
  split_ifs with h
  · have : ((K w').card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h).ne'
    rw [mul_div_assoc, div_self this, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp

/-- On its reference class the rule keeps the prior: the HT world credence. -/
theorem ssa_world_self (π : W → ℚ) (K : Evidence W S) (w : W) :
    (ssa π K).world K w = if (K w).Nonempty then π w / htMass π K else 0 := by
  rw [ssa_world π le_rfl, sum_prior_mul_card_div_card]
  split_ifs with h
  · have : ((K w).card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h).ne'
    rw [mul_div_assoc, div_self this, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp

/-- **Bostrom's hybrid model is self-sampling with the reference class tied to the evidence**:
the HT rule with uniform split is `ssa` taken at its own reference class. -/
theorem ht_eq_ssa_self (π : W → ℚ) (K : Evidence W S) (w : W) (s : S) :
    ht π K w s = ssa π K K w s := by
  by_cases hs : s ∈ K w
  · rw [ht_apply π hs, ssa_apply π le_rfl hs, sum_prior_mul_card_div_card]
    ring
  · rw [ht, comp, ssa, cc]; simp [hs]

end Values

/-! ## What each rule satisfies -/

section Satisfies

variable [Fintype W] [DecidableEq S] {π : W → ℚ}

/-- Every hypothetical-prior rule satisfies centred conditionalization. -/
theorem cc_CC (hp : W → S → ℚ) : (cc hp).CC := by
  intro K K' hK hm w s hs
  have hD : ∑ w', ∑ s' ∈ K w', hp w' s' ≠ 0 := by
    intro h0
    apply hm
    unfold Rule.mass
    refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun s' hs' => ?_
    rw [cc_apply hp (hK w' hs'), h0, div_zero]
  have hmass : (cc hp).mass K K' =
      (∑ w', ∑ s' ∈ K' w', hp w' s') / ∑ w', ∑ s' ∈ K w', hp w' s' := by
    unfold Rule.mass
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s' hs' => cc_apply hp (hK w' hs')
  have hD' : ∑ w', ∑ s' ∈ K' w', hp w' s' ≠ 0 := by
    intro h0; rw [hmass, h0, zero_div] at hm; exact hm rfl
  rw [cc_apply hp hs, cc_apply hp (hK w hs), hmass]
  field_simp

/-- **A rule that conditionalizes is a hypothetical-prior rule**: below `K` it is centred
conditionalization on its own credence at `K` (Meacham: "the credences she ought to have if she
had no evidence", with `K` the set of all centres). -/
theorem eq_cc_of_CC {P : Rule W S} (hP : P.CC) {K K' : Evidence W S} (hK : K' ≤ K)
    (hm : P.mass K K' ≠ 0) {w : W} {s : S} (hs : s ∈ K' w) :
    P K' w s = cc (P K) K' w s := by
  rw [cc_apply _ hs]; exact hP K K' hK hm w s hs

theorem elga_CC (π : W → ℚ) : (elga π : Rule W S).CC := cc_CC _

theorem ssa_CC (π : W → ℚ) (K₀ : Evidence W S) : (ssa π K₀).CC := cc_CC _

theorem elga_nonneg (hπ : ∀ w, 0 < π w) : (elga π : Rule W S).Nonneg := by
  intro K w s
  unfold elga cc
  split_ifs
  · exact div_nonneg (hπ w).le
      (Finset.sum_nonneg fun w' _ => Finset.sum_nonneg fun _ _ => (hπ w').le)
  · exact le_rfl

theorem elga_normalized (hπ : ∀ w, 0 < π w) : (elga π : Rule W S).Normalized := by
  intro K hK
  simp only [elga_world]
  rw [← Finset.sum_div]
  exact div_self (elgaMass_pos hπ hK).ne'

/-- The Elga approach agrees with conditioning in the synchronous case. -/
theorem elga_sync (π : W → ℚ) : (elga π : Rule W S).SyncPrinciple π := by
  refine Rule.syncPrinciple_iff.2 fun K hK w => ?_
  rw [elga_world, elgaMass_eq_htMass_of_sync hK]
  split_ifs with h
  · rw [hK.card_eq_one (Evidence.mem_worlds.2 h)]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.1 h]; simp

theorem elga_indifferent (π : W → ℚ) : (elga π : Rule W S).Indifferent :=
  fun _ _ _ hs _ hs' => (elga_apply π hs).trans (elga_apply π hs').symm

theorem ht_nonneg (hπ : ∀ w, 0 < π w) : (ht π : Rule W S).Nonneg := by
  intro K w s
  unfold ht comp
  split_ifs
  · exact mul_nonneg (div_nonneg (hπ w).le (Finset.sum_nonneg fun w' _ => (hπ w').le))
      (div_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => zero_le_one))
  · exact le_rfl

theorem ht_normalized (hπ : ∀ w, 0 < π w) : (ht π : Rule W S).Normalized := by
  intro K hK
  simp only [ht_world]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (htMass_pos hπ hK).ne'

/-- **The HT approach satisfies the Relevance-Limiting Thesis** (Titelbaum §2.7: "the HT approach
yields the Relevance-Limiting Thesis as a theorem"). -/
theorem ht_RL (π : W → ℚ) : (ht π : Rule W S).RL := by
  intro K K' h w
  have hw : (K w).Nonempty ↔ (K' w).Nonempty := by
    rw [← Evidence.mem_worlds, ← Evidence.mem_worlds, h]
  rw [ht_world, ht_world, htMass, htMass, h]
  exact if_congr hw rfl rfl

/-- The HT approach is Bayes on worlds on every synchronous information set (indeed on every
information set: `ht_world`). -/
theorem ht_sync (π : W → ℚ) : (ht π : Rule W S).SyncPrinciple π :=
  Rule.syncPrinciple_iff.2 fun K _ w => ht_world π K w

theorem ht_indifferent (π : W → ℚ) : (ht π : Rule W S).Indifferent :=
  fun _ _ _ hs _ hs' => (ht_apply π hs).trans (ht_apply π hs').symm

end Satisfies

/-! ## Halpern's Lemma 3.1 -/

section Lemma31

variable [Fintype W] [DecidableEq S] {π : W → ℚ} {K : Evidence W S}

/-- The two world credences agree exactly on uniform information sets. -/
theorem elga_world_eq_ht_world_iff (hπ : ∀ w, 0 < π w) :
    (∀ w, (elga π).world K w = (ht π).world K w) ↔ K.Uniform := by
  rw [uniform_iff hπ]
  refine forall_congr' fun w => ?_
  rw [elga_world, ht_world]
  constructor
  · intro h hw
    have hE := elgaMass_pos hπ ⟨w, hw⟩
    have hV := htMass_pos hπ ⟨w, hw⟩
    rw [ite_eq_left (Evidence.mem_worlds.1 hw), div_eq_div_iff hE.ne' hV.ne'] at h
    have := hπ w
    exact mul_left_cancel₀ this.ne' (by linear_combination h)
  · intro h
    split_ifs with hw
    · have hw' := Evidence.mem_worlds.2 hw
      have hE := elgaMass_pos hπ ⟨w, hw'⟩
      have hV := htMass_pos hπ ⟨w, hw'⟩
      rw [div_eq_div_iff hE.ne' hV.ne', ← h hw']
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hw]; simp

/-- **Halpern's Lemma 3.1.** `Pr^Elga = Pr^HT` (the latter with all points of a run equally
likely) iff all runs through the information set have the same number of points in it. -/
theorem elga_eq_ht_iff (hπ : ∀ w, 0 < π w) :
    (∀ w, ∀ s ∈ K w, elga π K w s = ht π K w s) ↔ K.Uniform := by
  rw [uniform_iff hπ]
  constructor
  · intro h w hw
    obtain ⟨s, hs⟩ := Evidence.mem_worlds.1 hw
    have hE := elgaMass_pos hπ ⟨w, hw⟩
    have hV := htMass_pos hπ ⟨w, hw⟩
    have hc : (0 : ℚ) < (K w).card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
    have e := h w s hs
    rw [elga_apply π hs, ht_apply π hs, div_div, div_eq_div_iff hE.ne' (by positivity)] at e
    have := hπ w
    exact mul_left_cancel₀ this.ne' (by linear_combination e)
  · intro h w s hs
    have hw := Evidence.mem_worlds.2 ⟨s, hs⟩
    have hE := elgaMass_pos hπ ⟨w, hw⟩
    have hV := htMass_pos hπ ⟨w, hw⟩
    have hc : (0 : ℚ) < (K w).card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
    rw [elga_apply π hs, ht_apply π hs, div_div, div_eq_div_iff hE.ne' (by positivity), ← h w hw]
    ring

end Lemma31

/-! ## The classification -/

section Classification

variable [Fintype W] [DecidableEq W] [DecidableEq S] {π : W → ℚ} {P : Rule W S}

/-- The information set with the single centre `(w, s)` and the single centre `(w', s')`. -/
def pair (w : W) (s : S) (w' : W) (s' : S) : Evidence W S :=
  fun v => if v = w then {s} else if v = w' then {s'} else ∅

omit [Fintype W] [DecidableEq S] in
theorem pair_sync (w : W) (s : S) (w' : W) (s' : S) : (pair w s w' s').Sync := by
  intro v; unfold pair; split_ifs <;> simp

omit [DecidableEq S] in
/-- **Elga's step**, in general: a rule that conditionalizes and is right in the synchronous
case gives two centres in different worlds the odds of their worlds. -/
theorem mul_prior_eq_of_CC_of_sync (hπ : ∀ w, 0 < π w) (h0 : P.Nonneg) (hcc : P.CC)
    (hsync : P.SyncPrinciple π) {K : Evidence W S} {w w' : W} (hne : w ≠ w') {s s' : S}
    (hs : s ∈ K w) (hs' : s' ∈ K w') : P K w s * π w' = P K w' s' * π w := by
  set K' := pair w s w' s' with hK'
  have e1 : K' w = {s} := by simp [hK', pair]
  have e2 : K' w' = {s'} := by simp [hK', pair, hne.symm]
  have e3 : ∀ v, v ≠ w ∧ v ≠ w' → K' v = ∅ := fun v hv => by simp [hK', pair, hv.1, hv.2]
  have hle : K' ≤ K := by
    intro v
    by_cases h1 : v = w
    · subst h1; rw [e1]; simpa using hs
    · by_cases h2 : v = w'
      · subst h2; rw [e2]; simpa using hs'
      · rw [e3 v ⟨h1, h2⟩]; exact Finset.empty_subset _
  have hmass : P.mass K K' = P K w s + P K w' s' := by
    unfold Rule.mass
    rw [Fintype.sum_eq_add w w' hne fun v hv => by rw [e3 v hv, Finset.sum_empty], e1, e2,
      Finset.sum_singleton, Finset.sum_singleton]
  have hV : htMass π K' = π w + π w' := by
    rw [htMass, Evidence.worlds, Finset.sum_filter,
      Fintype.sum_eq_add w w' hne fun v hv => by rw [e3 v hv]; simp, e1, e2]
    simp
  by_cases hm : P.mass K K' = 0
  · have h1 := h0 K w s
    have h2 := h0 K w' s'
    rw [hmass] at hm
    have a1 : P K w s = 0 := by linarith
    have a2 : P K w' s' = 0 := by linarith
    rw [a1, a2]; ring
  · have c1 := hcc K K' hle hm w s (by rw [e1]; simp)
    have c2 := hcc K K' hle hm w' s' (by rw [e2]; simp)
    have s1 := Rule.syncPrinciple_iff.1 hsync K' (pair_sync w s w' s') w
    have s2 := Rule.syncPrinciple_iff.1 hsync K' (pair_sync w s w' s') w'
    rw [Rule.world, e1, Finset.sum_singleton, ite_eq_left (by simp), hV, c1] at s1
    rw [Rule.world, e2, Finset.sum_singleton, ite_eq_left (by simp), hV, c2] at s2
    have hp : π w + π w' ≠ 0 := (add_pos (hπ w) (hπ w')).ne'
    rw [div_eq_div_iff hm hp] at s1 s2
    rw [hmass] at s1 s2
    linear_combination s1

/-- **Centred conditionalization and the synchronous case determine Elga's rule** for the
credence in worlds: prior times number of centres. This is Elga's argument in general, and the
uniqueness that Halpern states for `Pr^Elga`. -/
theorem world_eq_elga_of_CC_of_sync (hπ : ∀ w, 0 < π w) (h0 : P.Nonneg) (h1 : P.Normalized)
    (hcc : P.CC) (hsync : P.SyncPrinciple π) (K : Evidence W S) (w : W) :
    P.world K w = (elga π).world K w := by
  rw [elga_world]
  by_cases hK : K.worlds.Nonempty
  · have hE := elgaMass_pos hπ hK
    rw [eq_div_iff hE.ne']
    have key : ∀ w', ∑ s ∈ K w, ∑ s' ∈ K w', P K w s * π w' =
        ∑ s ∈ K w, ∑ s' ∈ K w', P K w' s' * π w := by
      intro w'
      by_cases hne : w = w'
      · subst hne
        rw [Finset.sum_comm]
      · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' =>
          mul_prior_eq_of_CC_of_sync hπ h0 hcc hsync hne hs hs'
    calc P.world K w * elgaMass π K
        = ∑ w', ∑ s ∈ K w, ∑ s' ∈ K w', P K w s * π w' := by
          rw [Rule.world, elgaMass, Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ w', ∑ s ∈ K w, ∑ s' ∈ K w', P K w' s' * π w :=
          Finset.sum_congr rfl fun w' _ => key w'
      _ = π w * (K w).card * ∑ w', P.world K w' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, Rule.world, ← Finset.sum_mul]; ring
      _ = π w * (K w).card := by rw [h1 K hK, mul_one]
  · have hw : K w = ∅ := by
      by_contra h
      exact hK ⟨w, Evidence.mem_worlds.2 (Finset.nonempty_iff_ne_empty.2 h)⟩
    rw [Rule.world, hw]; simp

/-- With two worlds open, the same two principles force Elga's indifference too: the credence in
every centre is the Elga credence. The proof applies `SyncPrinciple` to pairs of centres on
different days, which is where Halpern locates the indifference ("implicit in the assumption
that the relative probability of `(r₁, m)` and `(r₂, m)` is the same for `m = 1` and `m = 2`").
`cc_mul_world_of_subset_singleton` shows that the same-day form of the principle does not force
it. -/
theorem apply_eq_elga_of_CC_of_sync (hπ : ∀ w, 0 < π w) (h0 : P.Nonneg) (h1 : P.Normalized)
    (hcc : P.CC) (hsync : P.SyncPrinciple π) {K : Evidence W S} {w w' : W} (hne : w ≠ w')
    {s s' : S} (hs : s ∈ K w) (hs' : s' ∈ K w') : P K w s = elga π K w s := by
  have hK : K.worlds.Nonempty := ⟨w, Evidence.mem_worlds.2 ⟨s, hs⟩⟩
  have hE := elgaMass_pos hπ hK
  have hw := world_eq_elga_of_CC_of_sync hπ h0 h1 hcc hsync K w
  have hall : ∀ t ∈ K w, P K w t = P K w s := fun t ht => by
    have a := mul_prior_eq_of_CC_of_sync hπ h0 hcc hsync hne ht hs'
    have b := mul_prior_eq_of_CC_of_sync hπ h0 hcc hsync hne hs hs'
    exact mul_right_cancel₀ (hπ w').ne' (a.trans b.symm)
  rw [Rule.world, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, elga_world] at hw
  have hc : (0 : ℚ) < (K w).card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  rw [elga_apply π hs, eq_div_iff hE.ne']
  rw [eq_div_iff hE.ne'] at hw
  exact mul_left_cancel₀ hc.ne' (by linear_combination hw)

omit [DecidableEq W] in
open Classical in
/-- **The Relevance-Limiting Thesis and the synchronous case determine the HT credence in
worlds**: the prior conditioned on the doxastic worlds. -/
theorem world_eq_ht_of_RL_of_sync (hrl : P.RL) (hsync : P.SyncPrinciple π) (K : Evidence W S)
    (w : W) : P.world K w = (ht π).world K w := by
  set K' : Evidence W S := fun v => if h : (K v).Nonempty then {h.choose} else ∅ with hK'
  have hne : ∀ v, (K' v).Nonempty ↔ (K v).Nonempty := fun v => by
    by_cases h : (K v).Nonempty <;> simp [hK', h]
  have hworlds : K.worlds = K'.worlds := by
    ext v; rw [Evidence.mem_worlds, Evidence.mem_worlds, hne]
  have hS : K'.Sync := fun v => by
    by_cases h : (K v).Nonempty <;> simp [hK', h]
  rw [hrl K K' hworlds w, Rule.syncPrinciple_iff.1 hsync K' hS w, ht_world, htMass, htMass,
    hworlds]
  exact if_congr (hne w) rfl rfl

/-- **The trilemma.** If two doxastic worlds have different numbers of centres, no credence rule
satisfies centred conditionalization, the Relevance-Limiting Thesis and the synchronous case.
Elga, Dorr and Titelbaum give up the second; Halpern, Meacham and Bostrom the first; Lewis the
third. -/
theorem not_CC_sync_RL (hπ : ∀ w, 0 < π w) {K : Evidence W S} {w w' : W} (hw : w ∈ K.worlds)
    (hw' : w' ∈ K.worlds) (hne : (K w).card ≠ (K w').card) :
    ¬ (P.Nonneg ∧ P.Normalized ∧ P.CC ∧ P.SyncPrinciple π ∧ P.RL) := by
  rintro ⟨h0, h1, hcc, hsync, hrl⟩
  have hU : K.Uniform := (elga_world_eq_ht_world_iff hπ).1 fun v =>
    (world_eq_elga_of_CC_of_sync hπ h0 h1 hcc hsync K v).symm.trans
      (world_eq_ht_of_RL_of_sync hrl hsync K v)
  exact hne (hU w hw w' hw')

/-- The Elga approach violates the Relevance-Limiting Thesis as soon as some information set is
not uniform. -/
theorem elga_not_RL (hπ : ∀ w, 0 < π w) {K : Evidence W S} {w w' : W} (hw : w ∈ K.worlds)
    (hw' : w' ∈ K.worlds) (hne : (K w).card ≠ (K w').card) : ¬ (elga π : Rule W S).RL :=
  fun h => not_CC_sync_RL hπ hw hw' hne
    ⟨elga_nonneg hπ, elga_normalized hπ, elga_CC π, elga_sync π, h⟩

/-- The HT approach violates centred conditionalization as soon as some information set is not
uniform. -/
theorem ht_not_CC (hπ : ∀ w, 0 < π w) {K : Evidence W S} {w w' : W} (hw : w ∈ K.worlds)
    (hw' : w' ∈ K.worlds) (hne : (K w).card ≠ (K w').card) : ¬ (ht π : Rule W S).CC :=
  fun h => not_CC_sync_RL hπ hw hw' hne
    ⟨ht_nonneg hπ, ht_normalized hπ, h, ht_sync π, ht_RL π⟩

/-- **The fixed-reference-class rule gives up the synchronous case.** If two worlds of the
reference class `K₀` have different numbers of centres, `ssa π K₀` is not the conditioned prior
on the synchronous information set made of one centre from each: it weighs the world with more
centres less (Lewis's `2/3` after "it is Monday"). -/
theorem ssa_not_sync (hπ : ∀ w, 0 < π w) {K₀ : Evidence W S} {w w' : W} (hw : w ∈ K₀.worlds)
    (hw' : w' ∈ K₀.worlds) (hne : (K₀ w).card ≠ (K₀ w').card) :
    ¬ (ssa π K₀).SyncPrinciple π := by
  intro hsync
  have hww : w ≠ w' := fun h => hne (by rw [h])
  obtain ⟨s, hs⟩ := Evidence.mem_worlds.1 hw
  obtain ⟨s', hs'⟩ := Evidence.mem_worlds.1 hw'
  set K := pair w s w' s' with hK
  have e1 : K w = {s} := by simp [hK, pair]
  have e2 : K w' = {s'} := by simp [hK, pair, hww.symm]
  have e3 : ∀ v, v ≠ w ∧ v ≠ w' → K v = ∅ := fun v hv => by simp [hK, pair, hv.1, hv.2]
  have hle : K ≤ K₀ := by
    intro v
    by_cases h1 : v = w
    · subst h1; rw [e1]; simpa using hs
    · by_cases h2 : v = w'
      · subst h2; rw [e2]; simpa using hs'
      · rw [e3 v ⟨h1, h2⟩]; exact Finset.empty_subset _
  have hV : htMass π K = π w + π w' := by
    rw [htMass, Evidence.worlds, Finset.sum_filter,
      Fintype.sum_eq_add w w' hww fun v hv => by rw [e3 v hv]; simp, e1, e2]
    simp
  have hn : (0 : ℚ) < (K₀ w).card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  have hn' : (0 : ℚ) < (K₀ w').card := by exact_mod_cast Finset.card_pos.2 ⟨s', hs'⟩
  have a := hπ w
  have b := hπ w'
  have h1 := Rule.syncPrinciple_iff.1 hsync K (pair_sync w s w' s') w
  rw [ssa_world π hle, e1, ite_eq_left (by simp), hV,
    Fintype.sum_eq_add w w' hww fun v hv => by rw [e3 v hv]; simp, e1, e2] at h1
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  simp only [div_eq_mul_inv] at h1
  have h2 : π w * π w' * ((K₀ w).card : ℚ)⁻¹ = π w * π w' * ((K₀ w').card : ℚ)⁻¹ := by
    linear_combination h1
  have h3 := inv_inj.1 (mul_left_cancel₀ (mul_pos a b).ne' h2)
  exact hne (by exact_mod_cast h3)

omit [DecidableEq W] in
/-- **Meacham's incompatibility.** A rule whose credence at `K` is regular cannot both
conditionalize on centred evidence and obey the Relevance-Limiting Thesis, once `K` has two
centres in one world and a centre in another. No assumption about the synchronous case. -/
theorem not_CC_RL_of_regular {K : Evidence W S} (hreg : ∀ v, ∀ s ∈ K v, 0 < P K v s) {w w' : W}
    (hne : w ≠ w') {s₁ s₂ t : S} (h₁ : s₁ ∈ K w) (h₂ : s₂ ∈ K w) (h₁₂ : s₁ ≠ s₂)
    (ht : t ∈ K w') : ¬ (P.CC ∧ P.RL) := by
  classical
  rintro ⟨hcc, hrl⟩
  set K' : Evidence W S := fun v => if v = w then (K w).erase s₂ else K v with hK'
  have e1 : K' w = (K w).erase s₂ := by simp [hK']
  have e2 : ∀ v, v ≠ w → K' v = K v := fun v hv => by simp [hK', hv]
  have hle : K' ≤ K := by
    intro v
    by_cases hv : v = w
    · subst hv; rw [e1]; exact Finset.erase_subset _ _
    · rw [e2 v hv]
  have hworlds : K.worlds = K'.worlds := by
    ext v
    rw [Evidence.mem_worlds, Evidence.mem_worlds]
    by_cases hv : v = w
    · subst hv
      rw [e1]
      exact ⟨fun _ => ⟨s₁, Finset.mem_erase.2 ⟨h₁₂, h₁⟩⟩, fun _ => ⟨s₁, h₁⟩⟩
    · rw [e2 v hv]
  have ht' : t ∈ K' w' := by rw [e2 w' hne.symm]; exact ht
  have hmpos : 0 < P.mass K K' := by
    unfold Rule.mass
    refine Finset.sum_pos' (fun v _ => Finset.sum_nonneg fun s hs => (hreg v s (hle v hs)).le)
      ⟨w', Finset.mem_univ _, Finset.sum_pos (fun s hs => hreg w' s (hle w' hs)) ⟨t, ht'⟩⟩
  have hc := hcc K K' hle hmpos.ne'
  have hw'pos : 0 < P.world K w' := Finset.sum_pos (fun s hs => hreg w' s hs) ⟨t, ht⟩
  have r1 : P.world K' w' = P.world K w' / P.mass K K' := by
    rw [Rule.world, Rule.world, e2 w' hne.symm, Finset.sum_div]
    exact Finset.sum_congr rfl fun s hs => hc w' s (by rw [e2 w' hne.symm]; exact hs)
  have hm1 : P.mass K K' = 1 := by
    have := hrl K K' hworlds w'
    rw [r1, eq_div_iff hmpos.ne'] at this
    exact mul_left_cancel₀ hw'pos.ne' (by linear_combination this)
  have r2 : P.world K' w = P.world K w - P K w s₂ := by
    rw [Rule.world, Rule.world, e1, ← Finset.sum_erase_add _ _ h₂, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hc w s (by rw [e1]; exact hs), hm1, div_one]
  have := hrl K K' hworlds w
  rw [r2] at this
  have := hreg w s₂ h₂
  linarith

end Classification

/-! ## The synchronous case on same-day sets only -/

section SameDay

variable [Fintype W] [DecidableEq S]

/-- **The same-day synchronous case does not determine Elga's rule.** Centred conditionalization
on the prior `π w * g s` (the world's prior times a weight `g` for the stage) satisfies `CC`
(`cc_CC`), and on every information set all of whose centres are one stage `s₀` its world
credence is the conditioned prior. For non-constant `g` it is not Elga's rule
(`discounted_awake` in `Tagging.lean`). So the uniqueness in `world_eq_elga_of_CC_of_sync` uses
`SyncPrinciple` on sets whose centres are different stages. -/
theorem cc_mul_world_of_subset_singleton (π : W → ℚ) (g : S → ℚ) {K : Evidence W S} {s₀ : S}
    (hK : ∀ w, K w ⊆ {s₀}) (hg : g s₀ ≠ 0) (w : W) :
    (cc fun w s => π w * g s).world K w = if (K w).Nonempty then π w / htMass π K else 0 := by
  have hsum : ∀ v, ∑ s ∈ K v, π v * g s = if (K v).Nonempty then π v * g s₀ else 0 := by
    intro v
    rcases Finset.subset_singleton_iff.1 (hK v) with h | h
    · rw [h]; simp
    · rw [h]; simp
  rw [cc_world, hsum w, Finset.sum_congr rfl fun v _ => hsum v]
  have hD : (∑ v, if (K v).Nonempty then π v * g s₀ else 0) = htMass π K * g s₀ := by
    rw [htMass, Evidence.worlds, Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [hD]
  split_ifs with h
  · rw [mul_div_mul_right _ _ hg]
  · simp

end SameDay

/-! ## Conditioning and Reflection -/

section Reflection

variable [Fintype W] [DecidableEq S] {π : W → ℚ}

/-- **Halpern's Theorem 4.2**, for worlds. When the later information set opens no new world,
the HT credence in worlds is the earlier one conditioned on the worlds still open; this holds
"no matter how the probability among points on a run is distributed". -/
theorem ht_world_of_worlds_subset (hπ : ∀ w, 0 < π w) {K K' : Evidence W S}
    (h : K'.worlds ⊆ K.worlds) {w : W} (hw : w ∈ K'.worlds) :
    (ht π).world K' w = (ht π).world K w / ∑ v ∈ K'.worlds, (ht π).world K v := by
  have hV := htMass_pos hπ ⟨w, h hw⟩
  have hV' := htMass_pos hπ ⟨w, hw⟩
  have hs : ∑ v ∈ K'.worlds, (ht π).world K v = htMass π K' / htMass π K := by
    rw [htMass, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [ht_world, ite_eq_left (Evidence.mem_worlds.1 (h hv))]
  rw [hs, ht_world, ht_world, ite_eq_left (Evidence.mem_worlds.1 hw),
    ite_eq_left (Evidence.mem_worlds.1 (h hw))]
  field_simp

/-- **Halpern's Theorem 4.3 / Corollary 4.4, the partition case.** If the later information sets
`K' j` partition the worlds open at `K`, the HT credence at `K` is the mixture of the later
credences with weights `α j`, the present credence of the worlds of `K' j`. (Halpern assumes
perfect recall, which makes the run sets nested or disjoint, and asserts only that weights
exist; "I am not claiming here that `α_j = Pr(R(K_i(r_j, m)))`".) -/
theorem ht_reflection (hπ : ∀ w, 0 < π w) {ι : Type*} [Fintype ι] {K : Evidence W S}
    {K' : ι → Evidence W S} (hsub : ∀ j, (K' j).worlds ⊆ K.worlds)
    (hpart : ∀ w ∈ K.worlds, ∃! j, w ∈ (K' j).worlds) (w : W) :
    (ht π).world K w =
      ∑ j, (∑ v ∈ (K' j).worlds, (ht π).world K v) * (ht π).world (K' j) w := by
  have term : ∀ j, (∑ v ∈ (K' j).worlds, (ht π).world K v) * (ht π).world (K' j) w =
      if (K' j w).Nonempty then π w / htMass π K else 0 := by
    intro j
    split_ifs with hw'
    · have hw := Evidence.mem_worlds.2 hw'
      have hV := htMass_pos hπ ⟨w, hsub j hw⟩
      have hV' := htMass_pos hπ ⟨w, hw⟩
      have hs : ∑ v ∈ (K' j).worlds, (ht π).world K v = htMass π (K' j) / htMass π K := by
        rw [htMass, Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [ht_world, ite_eq_left (Evidence.mem_worlds.1 (hsub j hv))]
      rw [hs, ht_world, ite_eq_left (Evidence.mem_worlds.1 hw)]
      field_simp
    · rw [ht_world, ite_eq_right hw', mul_zero]
  simp only [term]
  by_cases hw : w ∈ K.worlds
  · obtain ⟨j, hj, huniq⟩ := hpart w hw
    rw [Finset.sum_eq_single j
      (fun i _ hi => ite_eq_right fun h => hi (huniq i (Evidence.mem_worlds.2 h)))
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left (Evidence.mem_worlds.1 hj), ht_world,
      ite_eq_left (Evidence.mem_worlds.1 hw)]
  · rw [ht_world, ite_eq_right fun h => hw (Evidence.mem_worlds.2 h)]
    exact (Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => hw (hsub j (Evidence.mem_worlds.2 h))).symm

/-- **Reflection for the Elga approach holds when centres are conserved**: if every centre of
`K` has exactly one successor among the `K' j` (so the numbers of centres add up in every
world), the Elga credence at `K` is the mixture of the later ones with weights
`elgaMass (K' j) / elgaMass K`. -/
theorem elga_reflection (hπ : ∀ w, 0 < π w) {ι : Type*} [Fintype ι] {K : Evidence W S}
    {K' : ι → Evidence W S} (hcons : ∀ w, ∑ j, (K' j w).card = (K w).card) (w : W) :
    (elga π).world K w =
      ∑ j, elgaMass π (K' j) / elgaMass π K * (elga π).world (K' j) w := by
  have term : ∀ j, elgaMass π (K' j) / elgaMass π K * (elga π).world (K' j) w =
      π w * (K' j w).card / elgaMass π K := by
    intro j
    rw [elga_world]
    by_cases hj : (K' j).worlds.Nonempty
    · have := (elgaMass_pos hπ hj).ne'
      field_simp
    · have hw : K' j w = ∅ := by
        by_contra h
        exact hj ⟨w, Evidence.mem_worlds.2 (Finset.nonempty_iff_ne_empty.2 h)⟩
      rw [hw]; simp
  simp only [term]
  rw [← Finset.sum_div, ← Finset.mul_sum, elga_world]
  congr 2
  exact_mod_cast (hcons w).symm

end Reflection

end SOA.Papers.DeSe
