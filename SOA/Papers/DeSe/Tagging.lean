import SOA.Papers.DeSe.Rules
import SOA.Problems.Basic

set_option autoImplicit false

/-!
# Distinguishing the centres: coloured papers and coloured rooms

Titelbaum's *Technicolor Beauty* (Phil. Review 2008, §2.5) and Meacham's black-and-white room
(Phil. Studies 2008, §7) add to an asynchronous information set a device, independent of the
worlds, that lets the agent tell her centres apart: a coloured paper, a coloured room. After the
device is seen, each world has at most one compatible centre. This file proves what that does
to the rules of `SOA/Papers/DeSe/Rules.lean`, for an arbitrary information set and device.

## Setting

* `K : Evidence W S` is the original information set, `π` the prior on worlds.
* A **tagging** adds an independent random element `t : T` with law `μ`, and a colour
  `col w t s : C` for every centre. The tagged system has worlds `W × T` and prior `tagPrior π μ`.
  `untagged K` is the information set before the colour is seen, `tagged K col c` after colour
  `c` is seen.
* `Tagging μ K col κ`: within a world distinct centres get distinct colours (`inj`), and the
  expected number of centres of a world that get colour `c` is `κ` times its number of centres
  (`rate`). For Titelbaum's papers and Meacham's rooms `κ = 1/2`.

## Main results

* `tagged_sync`: after the colour is seen the information set has one centre per world
  (`Evidence.Sync`). The centres of different worlds lie on different days (after "red": Monday
  where Monday is the red day, Tuesday where Tuesday is), so this is not a set on which the
  agent knows the time, and `SyncPrinciple` is used here in its strong form.
* `world_tagged_of_sync`: **every rule that is right in the synchronous case gives, after any
  colour, the Elga credence of the original problem**: `π w * |K w|`, normalised. Titelbaum's
  equation (16), `1/3`, in general.
* `ht_untagged`, `elga_untagged`: before the colour is seen the tagged system gives the HT rule
  its HT value and the Elga rule its Elga value. So **Elga's rule is invariant under the
  device and the HT rule is not**.
* `sureThing_fails_of_not_uniform`: if `K` is not uniform, then for a rule that is right in the
  synchronous case the credence after seeing a colour is the same for every colour and differs
  from the credence at any synchronous information set with the same worlds (Sunday). No value
  for the credence in between satisfies the Sure-Thing Principle in both directions.

Instances (non-vacuity): `SOA/Papers/DeSe/Instances.lean` (`Titelbaum.paper_tagging`,
`Meacham.room_tagging`).
-/

open Finset

namespace SOA.Papers.DeSe

variable {W S T C : Type*}

/-- The prior of the tagged system: the device is independent of the world. -/
def tagPrior (π : W → ℚ) (μ : T → ℚ) : W × T → ℚ := fun x => π x.1 * μ x.2

/-- The information set before the colour is seen. -/
def untagged (K : Evidence W S) : Evidence (W × T) S := fun x => K x.1

/-- The information set after colour `c` is seen. -/
def tagged [DecidableEq C] (K : Evidence W S) (col : W → T → S → C) (c : C) :
    Evidence (W × T) S :=
  fun x => (K x.1).filter fun s => col x.1 x.2 s = c

/-- A tagging of the information set `K` at rate `κ`. -/
structure Tagging [Fintype T] [DecidableEq C] (μ : T → ℚ) (K : Evidence W S)
    (col : W → T → S → C) (κ : ℚ) : Prop where
  /-- The law of the device is positive. -/
  pos : ∀ t, 0 < μ t
  /-- The law of the device is a probability. -/
  sum_eq_one : ∑ t, μ t = 1
  /-- The rate is positive. -/
  rate_pos : 0 < κ
  /-- Within a world, distinct centres get distinct colours. -/
  inj : ∀ w t, Set.InjOn (col w t) (K w)
  /-- The expected number of centres of `w` with colour `c` is `κ` per centre. -/
  rate : ∀ w c, ∑ t, μ t * ((K w).filter fun s => col w t s = c).card = κ * (K w).card

section

variable [Fintype W] [Fintype T] [DecidableEq S] [DecidableEq C] {π : W → ℚ} {μ : T → ℚ}
  {K : Evidence W S} {col : W → T → S → C} {κ : ℚ}

omit [Fintype W] [DecidableEq S] in
/-- After the colour is seen each world has at most one compatible centre. -/
theorem tagged_sync (h : Tagging μ K col κ) (c : C) : (tagged K col c).Sync := by
  rintro ⟨w, t⟩
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  rw [tagged, Finset.mem_filter] at ha hb
  exact h.inj w t ha.1 hb.1 (ha.2.trans hb.2.symm)

omit [Fintype W] [DecidableEq S] in
private theorem ite_nonempty (h : Tagging μ K col κ) (c : C) (w : W) (t : T) (x : ℚ) :
    (if (tagged K col c (w, t)).Nonempty then x else 0) =
      x * ((K w).filter fun s => col w t s = c).card := by
  have hle := tagged_sync h c (w, t)
  change ((K w).filter fun s => col w t s = c).card ≤ 1 at hle
  change (if ((K w).filter fun s => col w t s = c).Nonempty then x else 0) = _
  split_ifs with hn
  · rw [le_antisymm hle (Finset.card_pos.2 hn)]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.1 hn]; simp

omit [DecidableEq S] in
/-- The doxastic worlds of a colour weigh `κ` times the Elga normaliser. -/
theorem htMass_tagged (h : Tagging μ K col κ) (c : C) :
    htMass (tagPrior π μ) (tagged K col c) = κ * elgaMass π K := by
  rw [htMass, Evidence.worlds, Finset.sum_filter, Fintype.sum_prod_type, elgaMass,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ite_nonempty h c w, tagPrior]
  rw [show κ * (π w * ((K w).card : ℚ)) = π w * (κ * (K w).card) by ring, ← h.rate w c,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **After any colour, a rule that is right in the synchronous case gives the Elga credence of
the original problem.** -/
theorem world_tagged_of_sync {P : Rule (W × T) S}
    (hP : P.SyncPrinciple (tagPrior π μ)) (h : Tagging μ K col κ) (c : C) (w : W) :
    ∑ t, P.world (tagged K col c) (w, t) = (elga π).world K w := by
  simp only [Rule.syncPrinciple_iff.1 hP _ (tagged_sync h c), ite_nonempty h c w,
    htMass_tagged h, tagPrior]
  rw [elga_world]
  calc ∑ t, π w * μ t / (κ * elgaMass π K) * ((K w).filter fun s => col w t s = c).card
      = π w / (κ * elgaMass π K) * (κ * (K w).card) := by
        rw [← h.rate w c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = π w * (K w).card / elgaMass π K := by
        rcases eq_or_ne (elgaMass π K) 0 with h0 | h0
        · simp [h0]
        · have := h.rate_pos.ne'
          field_simp

/-- The HT rule after any colour: the Elga credence. -/
theorem ht_tagged (h : Tagging μ K col κ) (c : C) (w : W) :
    ∑ t, (ht (tagPrior π μ)).world (tagged K col c) (w, t) = (elga π).world K w :=
  world_tagged_of_sync (ht_sync _) h c w

omit [DecidableEq C] in
/-- The HT rule before the colour is seen: the HT credence of the original problem. -/
theorem ht_untagged (hμ : ∑ t, μ t = 1) (w : W) :
    ∑ t, (ht (tagPrior π μ)).world (untagged K) (w, t) = (ht π).world K w := by
  have hV : htMass (tagPrior π μ) (untagged K : Evidence (W × T) S) = htMass π K := by
    rw [htMass, htMass, Evidence.worlds, Evidence.worlds, Finset.sum_filter, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ∑ t, (if (K v).Nonempty then π v * μ t else 0) = _
    split_ifs
    · rw [← Finset.mul_sum, hμ, mul_one]
    · simp
  simp only [ht_world, hV]
  change ∑ t, (if (K w).Nonempty then tagPrior π μ (w, t) / htMass π K else 0) = _
  split_ifs
  · simp only [tagPrior]
    rw [← Finset.sum_div, ← Finset.mul_sum, hμ, mul_one]
  · simp

omit [DecidableEq C] in
/-- **Elga's rule is invariant under the device**: before the colour is seen it gives the Elga
credence of the original problem (and after, by `world_tagged_of_sync`). -/
theorem elga_untagged (hμ : ∑ t, μ t = 1) (w : W) :
    ∑ t, (elga (tagPrior π μ)).world (untagged K) (w, t) = (elga π).world K w := by
  have hE : elgaMass (tagPrior π μ) (untagged K : Evidence (W × T) S) = elgaMass π K := by
    rw [elgaMass, elgaMass, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ∑ t, π v * μ t * (K v).card = _
    rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]
  simp only [elga_world, hE]
  change ∑ t, π w * μ t * (K w).card / elgaMass π K = _
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]

/-- **No credence in between satisfies the Sure-Thing Principle both ways.** Let `K` be not
uniform, `K₀` a synchronous information set with the same worlds (Sunday), and `P` a rule on
the tagged system that is right in the synchronous case. Then for some world the credence
after seeing a colour, the same for every colour, differs from the credence at `K₀`. A rule
that keeps the `K₀` credence at `untagged K` breaks the principle when the colour is seen (the
HT rule); one that already has the later credence breaks it on the way from `K₀` (Elga's). -/
theorem sureThing_fails_of_not_uniform [DecidableEq W] {P : Rule (W × T) S}
    (hπ : ∀ w, 0 < π w) (hP : P.SyncPrinciple (tagPrior π μ)) (h : Tagging μ K col κ)
    (hK : ¬ K.Uniform) {K₀ : Evidence W S} (h₀ : K₀.Sync) (hw : K₀.worlds = K.worlds) :
    ∃ w, ∀ c, ∑ t, P.world (tagged K col c) (w, t) ≠ ∑ t, P.world (untagged K₀) (w, t) := by
  have hne : ¬ ∀ w, (elga π).world K w = (ht π).world K w :=
    fun hall => hK ((elga_world_eq_ht_world_iff hπ).1 hall)
  obtain ⟨w, hw'⟩ := not_forall.1 hne
  refine ⟨w, fun c => ?_⟩
  have hS : (untagged K₀ : Evidence (W × T) S).Sync := fun x => h₀ x.1
  have e : ∀ t, P.world (untagged K₀) (w, t) = (ht (tagPrior π μ)).world (untagged K₀) (w, t) :=
    fun t => (hP _ hS (w, t)).trans (ht_sync _ _ hS (w, t)).symm
  rw [world_tagged_of_sync hP h c w, Finset.sum_congr rfl fun t _ => e t,
    ht_untagged h.sum_eq_one, ht_RL π K₀ K hw w]
  exact hw'

end

/-! ## The awakenings of Sleeping Beauty -/

section Beauty

open SOA.Problems

/-- The awakenings: Monday (`false`) on heads; Monday and Tuesday (`true`) on tails. This is the
waking information set of Halpern's system `R₁`. -/
def awake : Evidence Coin Bool := fun c =>
  match c with
  | .H => {false}
  | .T => {false, true}

/-- The world prior of a coin of chance `θ`. -/
def coin (θ : ℚ) : Coin → ℚ := fun c =>
  match c with
  | .H => θ
  | .T => 1 - θ

theorem coin_pos {θ : ℚ} (h0 : 0 < θ) (h1 : θ < 1) (c : Coin) : 0 < coin θ c := by
  cases c <;> simp only [coin] <;> linarith

theorem card_awake (c : Coin) :
    (awake c).card =
      match c with
      | .H => 1
      | .T => 2 := by
  revert c; decide

theorem worlds_awake : (awake : Evidence Coin Bool).worlds = univ := by
  ext c; cases c <;> simp [awake]

/-- The Elga credence in heads at an awakening. -/
theorem elga_awake (θ : ℚ) : (elga (coin θ)).world awake .H = θ / (2 - θ) := by
  rw [elga_world, elgaMass, Coin.sum_eq]
  simp only [card_awake, coin]
  push_cast
  congr 1 <;> ring

/-- The HT credence in heads at an awakening. -/
theorem ht_awake (θ : ℚ) : (ht (coin θ)).world awake .H = θ := by
  rw [ht_world, ite_eq_left (by simp [awake]), htMass, worlds_awake, Coin.sum_eq]
  simp only [coin]
  rw [show θ + (1 - θ) = 1 by ring, div_one]

/-- **A conditionalizer that is right on same-day sets and is not Elga's rule.** Weigh Tuesday's
awakening by `ε`: the prior `coin θ c * g s` satisfies `CC` and the same-day synchronous case
(`cc_mul_world_of_subset_singleton`), and its waking credence in heads is
`θ / (θ + (1 - θ)(1 + ε))`: Elga's `θ / (2 - θ)` at `ε = 1`, and any value up to `θ`
(excluded) as `ε → 0`. -/
theorem discounted_awake (θ ε : ℚ) :
    (cc fun c s => coin θ c * (if s then ε else 1)).world awake .H =
      θ / (θ + (1 - θ) * (1 + ε)) := by
  rw [cc_world, Coin.sum_eq]
  simp [awake, coin]
  congr 1; ring

/-- The awakenings are not uniform. -/
theorem not_uniform_awake : ¬ (awake : Evidence Coin Bool).Uniform := by
  intro h
  have := h .H (by simp [awake]) .T (by simp [awake])
  rw [card_awake, card_awake] at this
  exact absurd this (by decide)

end Beauty

end SOA.Papers.DeSe
