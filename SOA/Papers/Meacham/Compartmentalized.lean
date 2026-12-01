import SOA.Papers.DeSe.Tagging
import SOA.Papers.Halpern.Asynchrony

/-!
# Meacham (2008): compartmentalized conditionalization

C. J. G. Meacham, *Sleeping Beauty and the dynamics of de se beliefs*, Philosophical Studies 138
(2008) 245–269, doi:10.1007/s11098-006-9036-1 (`source/dese/meacham2008.pdf`, the author's
version). The rules are in `SOA/Papers/DeSe/Rules.lean`:

* `DeSe.cc hp`, **centered conditionalization**: "take your hypothetical priors in centered
  worlds, set the credence in every centered world incompatible with your evidence to 0, and
  then normalize the credences in the remaining doxastic alternatives".
* `DeSe.comp π hp`, **compartmentalized conditionalization**: "you use hp-conditionalization to
  assign your credence in worlds, and then you divide your credence in each world among its
  centered worlds in proportion to your centered world's priors". The prior of a world is "the
  sum of your priors in the centered worlds at that world": `worldPrior hp A`, with `A` the set
  of all centres, and `compHP hp A := comp (worldPrior hp A) hp`.

## Main results

* `compHP_top`: with no evidence compartmentalized conditionalization returns the hypothetical
  priors (footnote 11); `ht_top_ne`: the rule that splits a world equally does not.
* `meacham_example`: the two-worlds example of §2 on which the two rules disagree (`1/2` against
  `1/3`). The general statement is `DeSe.not_CC_RL_of_regular`; `dogmatic_CC_RL` shows that it
  needs regularity.
* `comp_RL`: **credences in worlds change only when worlds are gained or lost**, whatever the
  centred priors. `cc_clock`: under centered conditionalization the same change of alternatives
  can move the credence in a world to any value in `(0, 1)`; `cc_continuity`: it does not when
  the priors of the new alternatives keep the ratios of the old ones (the Continuity Principle
  for centered conditionalization).
* §§4–6, the three accounts of Sleeping Beauty as hypothetical-prior rules on
  `ElgaLewis.lewisExp θ`: `elga_account` (`θ / (2 - θ)`, then `θ`), `lewis_account` (`θ`, then
  `2θ / (1 + θ)`), `meacham_account` (`θ`, `θ`, `θ`, the tails credence split in proportion to
  the priors). `lewis_ssa`: Lewis's account is `DeSe.ssa` with the awakenings as reference
  class.
* §4's summary, "how such a belief change affects the subject's credence in that world":
  `alts_elga` (the credence follows the number of alternatives up and down), `alts_ssa` (it
  stays when they increase and falls when they decrease), `alts_ht` (it stays).
* Appendix A, `manyBrains`, `manyBrains_tendsto`; Appendix B, `sadisticScientists`,
  `sadisticScientists_tendsto`; §8, the Up-and-Down case: `upDown_elga`, `upDown_lewis`,
  `upDown_ht`.
* §7, the black and white rooms: `room_tagging`, `room_comp`, `room_elga`, `room_lewis`.

## Fidelity

* **Compartmentalized conditionalization.** The three-step description of §2 is `comp`: step 2
  is the factor `π w / htMass π K`, step 3 the factor `hp w s / ∑ s' ∈ K w, hp w s'`. Proved:
  its world credence is the conditioned prior for every `hp` whose total at the world is not
  zero (`DeSe.comp_world`). Negative test: `ht_top_ne`, the "simpler rule" of footnote 11 that
  Meacham withdrew.
* **Incompatibility** (§2: "centered conditionalization and unmodified hp-conditionalization are
  incompatible"). Source: an example. Proved: the example, and in general that no regular rule
  satisfies both `CC` and `RL` at an information set with two centres in one world and a centre
  in another. Regularity is needed: `dogmatic_CC_RL`.
* **The accounts.** Meacham: "Neither Elga nor Lewis offer an explicit account of the dynamics
  of de se beliefs they endorse", and reconstructs them from (1) centered conditionalization,
  (2) the Principal Principle, (3) Elga's Indifference Principle, (4) a Continuity Principle
  and, for Lewis, (5) the No-Increase Principle. The hypotheses of `elga_account` and
  `lewis_account` are those premises for the stages of `lewisExp`; the Principal Principle is
  used on Sunday only, as the source stresses. Non-vacuity: `elga_account_inst`,
  `lewis_account_inst`.
* **Appendices.** A: `cr_t(D) = (t+1) / (t+1+1/k)` with `k` the prior odds; proved as
  `p (t+1) / (p (t+1) + (1-p))` with `k = p / (1-p)`. B: `cr(D) = 1 / (1 + (n+1)/k)`; proved as
  `p / (p + (1-p)(n+1))`. Both limits are proved in ε-form over `ℚ`. The source destroys the
  brains one at a time; the credence after the last one is the same if they go at once, since
  conditionalizations compose (`DeSe.cc_CC`).
* **Up-and-Down** (§8). Source: "every day at noon the scientists will create `n` brains …, and
  at midnight will destroy `n/2` of them", and on Elga's account the credence in tails "will
  converge to 1", on Lewis's the credence in heads "will converge to 1", on Meacham's the
  credences "will remain 1/2 / 1/2". No proof is given. Proved, with `n = 2a`: after `d` days
  the odds of tails are multiplied by `1 + d a` (Elga), by `(1 + a) / (1 + (d+1) a)` (Lewis: the
  daily factors telescope), by `1` (Meacham). The Lewis recursion `lewisOdds` applies
  No-Increase at noon and conditionalizes at midnight; its daily factor is `alts_ssa`
  (`lewisOdds_step`).
* **Rooms** (§7). Source: after seeing a black room "on Elga's and Lewis' accounts your credences
  will be the same", on compartmentalized conditionalization "your credence in heads/tails will
  become 1/3 / 2/3". Proved for a coin of chance `θ`: `θ / (2 - θ)` (Meacham, Elga) and `θ`
  (Lewis). The device is a `DeSe.Tagging`.
* Excluded: the Many Brains and Varied Brains arguments as arguments about what is
  counterintuitive; the paper's claims about which constraint on priors is "weaker" are
  represented by `comp_RL` (no constraint needed for worlds) against `cc_clock`.

## References

* C. J. G. Meacham, as above.
* A. Elga, *Defeating Dr. Evil with self-locating belief*, Philosophy and Phenomenological
  Research 69 (2004) 383–396 (the Indifference Principle; cited through Meacham, not read).
-/

open Finset

namespace SOA.Papers.Meacham

open SOA.Problems SOA.Papers.DeSe

/-! ## Hypothetical priors -/

section HP

variable {W S : Type*} [Fintype W] [DecidableEq S]

/-- The hypothetical prior of a world: the sum of the priors of its centres. -/
def worldPrior (hp : W → S → ℚ) (A : Evidence W S) (w : W) : ℚ := ∑ s ∈ A w, hp w s

/-- Compartmentalized conditionalization on the hypothetical prior `hp` over the centres `A`. -/
def compHP (hp : W → S → ℚ) (A : Evidence W S) : Rule W S := comp (worldPrior hp A) hp

/-- **With no evidence, compartmentalized conditionalization returns the hypothetical priors**
(footnote 11). -/
theorem compHP_top {hp : W → S → ℚ} {A : Evidence W S} (hpos : ∀ w, ∀ s ∈ A w, 0 < hp w s)
    (hsum : ∑ w, worldPrior hp A w = 1) {w : W} {s : S} (hs : s ∈ A w) :
    compHP hp A A w s = hp w s := by
  have hV : htMass (worldPrior hp A) A = 1 := by
    rw [← hsum, htMass, Evidence.worlds, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · rw [worldPrior, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  have hw : worldPrior hp A w ≠ 0 := (Finset.sum_pos (hpos w) ⟨s, hs⟩).ne'
  rw [compHP, comp_apply _ _ hs, hV, div_one]
  exact mul_div_cancel₀ _ hw

/-- **The equal-split rule does not return the priors**: one world, two centres with priors
`1/3` and `2/3`; splitting the world equally gives `1/2`. -/
theorem ht_top_ne :
    let hp : Unit → Bool → ℚ := fun _ b => if b then 2 / 3 else 1 / 3
    let A : Evidence Unit Bool := fun _ => {false, true}
    ht (worldPrior hp A) A () false = 1 / 2 ∧ hp () false = 1 / 3 := by
  refine ⟨?_, by simp⟩
  rw [ht_apply _ (by simp)]
  simp [htMass, Evidence.worlds, worldPrior]
  norm_num

/-- **The credence of compartmentalized conditionalization in worlds obeys the Relevance-Limiting
Thesis**, for every positive centred prior: "a subject's credence in worlds … only changes when
she gains or loses doxastic worlds". -/
theorem comp_RL (π : W → ℚ) {hp : W → S → ℚ} (hpos : ∀ w s, 0 < hp w s) : (comp π hp).RL := by
  intro K K' h w
  by_cases hw : (K w).Nonempty
  · have hw' : (K' w).Nonempty := by
      rw [← Evidence.mem_worlds, ← h]; exact Evidence.mem_worlds.2 hw
    rw [comp_world π (Finset.sum_pos (fun s _ => hpos w s) hw).ne',
      comp_world π (Finset.sum_pos (fun s _ => hpos w s) hw').ne', htMass, htMass, h]
  · have hw' : ¬ (K' w).Nonempty := by
      rw [← Evidence.mem_worlds, ← h]; exact fun h' => hw (Evidence.mem_worlds.1 h')
    rw [Rule.world, Rule.world, Finset.not_nonempty_iff_eq_empty.1 hw,
      Finset.not_nonempty_iff_eq_empty.1 hw', Finset.sum_empty, Finset.sum_empty]

end HP

/-! ## The example of §2, and the clock of §3 -/

section Examples

/-- "A subject with just two doxastic worlds, `A` and `B`, with two doxastic alternatives at
each world." -/
def two : Evidence Bool Bool := fun _ => {false, true}

/-- "One of her alternatives at `A` is eliminated." (`A` is `true`.) -/
def twoMinus : Evidence Bool Bool := fun w => if w then {false} else {false, true}

/-- **Meacham's example.** After an alternative at `A` is eliminated, conditionalization on
worlds keeps `1/2` for `A`, and centered conditionalization moves it to `1/3`. -/
theorem meacham_example :
    (ht fun _ : Bool => (1 / 2 : ℚ)).world twoMinus true = 1 / 2 ∧
      (elga fun _ : Bool => (1 / 2 : ℚ)).world twoMinus true = 1 / 3 ∧
      (elga fun _ : Bool => (1 / 2 : ℚ)).world two true = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ht_world, ite_eq_left (by simp [twoMinus]), htMass, Evidence.worlds, Finset.sum_filter,
      Fintype.sum_bool]
    simp [twoMinus]
    norm_num
  · rw [elga_world, elgaMass, Fintype.sum_bool]
    simp [twoMinus]
    norm_num
  · rw [elga_world, elgaMass, Fintype.sum_bool]
    simp [two]
    norm_num

/-- A dogmatic rule on two worlds: all credence on the first open world, and in it on the first
compatible centre. -/
def dogmatic : Rule Bool Bool := fun K w s =>
  if w = (if (K false).Nonempty then false else true) ∧
      s = (if false ∈ K (if (K false).Nonempty then false else true) then false else true) ∧
      s ∈ K w then 1 else 0

/-- **Regularity is needed for the incompatibility**: the dogmatic rule satisfies centered
conditionalization and the Relevance-Limiting Thesis on every information set, `two` included.
It gives three of the four alternatives of `two` credence zero. -/
theorem dogmatic_CC_RL : dogmatic.CC ∧ dogmatic.RL ∧ dogmatic two false true = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Rule.CC Rule.mass dogmatic
    decide +kernel
  · unfold Rule.RL Rule.world dogmatic Evidence.worlds
    decide +kernel
  · decide +kernel

/-- The clock: at 9:00 the alternatives are the centres `false`, at 9:01 the centres `true`. -/
def clock (t : Bool) : Evidence Bool Bool := fun _ => {t}

/-- **Centered conditionalization without a Continuity Principle**: with equal priors in the
9:00 alternatives, the credence in world `A` at 9:01 can be any `x` in `(0, 1)`. -/
theorem cc_clock {x : ℚ} :
    ∃ hp : Bool → Bool → ℚ, hp true false = hp false false ∧
      (cc hp).world (clock false) true = 1 / 2 ∧ (cc hp).world (clock true) true = x := by
  refine ⟨fun w t => if t then (if w then x else 1 - x) else 1, rfl, ?_, ?_⟩
  · rw [cc_world, Fintype.sum_bool]; simp [clock]; norm_num
  · rw [cc_world, Fintype.sum_bool]; simp [clock]

/-- **The Continuity Principle for centered conditionalization**: if the priors of the new
alternatives are a common multiple of the priors of the old ones, the credences in worlds are
carried over. -/
theorem cc_continuity {W S : Type*} [Fintype W] [DecidableEq S] {hp : W → S → ℚ}
    {K K' : Evidence W S} {c : ℚ} (hc : c ≠ 0)
    (h : ∀ w, ∑ s ∈ K' w, hp w s = c * ∑ s ∈ K w, hp w s) (w : W) :
    (cc hp).world K' w = (cc hp).world K w := by
  rw [cc_world, cc_world, h w, Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc]

end Examples

/-! ## The three accounts of Sleeping Beauty -/

section Accounts

open ElgaLewis Halpern

variable {θ : ℚ} {hp : Coin → Stage → ℚ}

private theorem cc_lewis (hp : Coin → Stage → ℚ) (θ : ℚ) :
    (cc hp).world (centres (lewisExp θ) hSun) .H = hp .H .sun / (hp .H .sun + hp .T .sun) ∧
      (cc hp).world (centres (lewisExp θ) hWake) .H =
        hp .H .monWake / (hp .H .monWake + (hp .T .monWake + hp .T .tueWake)) ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H =
        hp .H .monTold / (hp .H .monTold + hp .T .monTold) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).1, (centres_lewis θ .T).1]; simp
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).2.1, (centres_lewis θ .T).2.1,
      Finset.sum_singleton, Finset.sum_pair (by decide)]
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).2.2, (centres_lewis θ .T).2.2]; simp

/-- **Elga's account** (§5): centered conditionalization, the Principal Principle on Sunday,
Elga's Indifference Principle (`ind`) and Elga's Continuity Principle (`c₁`: Monday's
alternatives continue Sunday's; `c₂`: the told alternatives continue Monday's). On waking the
credence in heads is `θ / (2 - θ)`, and after "it is Monday" it is `θ`. -/
theorem elga_account (h0 : 0 < θ) (h1 : θ < 1) (hpos : ∀ c s, 0 < hp c s)
    (pp : (cc hp).world (centres (lewisExp θ) hSun) .H = θ)
    (c₁ : hp .H .monWake * hp .T .sun = hp .T .monWake * hp .H .sun)
    (c₂ : hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake)
    (ind : hp .T .monWake = hp .T .tueWake) :
    (cc hp).world (centres (lewisExp θ) hWake) .H = θ / (2 - θ) ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H = θ := by
  obtain ⟨e1, e2, e3⟩ := cc_lewis hp θ
  have a := hpos .H .sun
  have b := hpos .T .sun
  have x := hpos .H .monWake
  have y := hpos .T .monWake
  have u := hpos .H .monTold
  have v := hpos .T .monTold
  rw [e1, div_eq_iff (by positivity)] at pp
  have k : hp .H .monWake * (1 - θ) = θ * hp .T .monWake := by
    refine mul_right_cancel₀ b.ne' ?_
    linear_combination (1 - θ) * c₁ + hp .T .monWake * pp
  have k' : hp .H .monTold * (1 - θ) = θ * hp .T .monTold := by
    refine mul_right_cancel₀ y.ne' ?_
    linear_combination (1 - θ) * c₂ + hp .T .monTold * k
  refine ⟨?_, ?_⟩
  · rw [e2, ← ind, div_eq_div_iff (by positivity) (by linarith)]
    linear_combination 2 * k
  · rw [e3, div_eq_iff (by positivity)]
    linear_combination k'

/-- **Lewis's account** (§6): centered conditionalization, the Principal Principle on Sunday,
Elga's Indifference Principle, the No-Increase Principle (`noInc`: the new alternative at the
tails world leaves the credence in tails unchanged) and continuity from waking to being told
(`c₂`). On waking the credence in heads is `θ`, and after "it is Monday" it is `2θ / (1 + θ)`. -/
theorem lewis_account (h0 : 0 < θ) (h1 : θ < 1) (hpos : ∀ c s, 0 < hp c s)
    (pp : (cc hp).world (centres (lewisExp θ) hSun) .H = θ)
    (noInc : (cc hp).world (centres (lewisExp θ) hWake) .H =
      (cc hp).world (centres (lewisExp θ) hSun) .H)
    (c₂ : hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake)
    (ind : hp .T .monWake = hp .T .tueWake) :
    (cc hp).world (centres (lewisExp θ) hWake) .H = θ ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H = 2 * θ / (1 + θ) := by
  obtain ⟨-, e2, e3⟩ := cc_lewis hp θ
  have x := hpos .H .monWake
  have y := hpos .T .monWake
  have u := hpos .H .monTold
  have v := hpos .T .monTold
  have hw := noInc.trans pp
  refine ⟨hw, ?_⟩
  rw [e2, ← ind, div_eq_iff (by positivity)] at hw
  have k' : hp .H .monTold * (1 - θ) = 2 * θ * hp .T .monTold := by
    refine mul_right_cancel₀ y.ne' ?_
    linear_combination (1 - θ) * c₂ + hp .T .monTold * hw
  rw [e3, div_eq_div_iff (by positivity) (by linarith)]
  linear_combination k'

/-- **Meacham's account** (§4): compartmentalized conditionalization and the Principal Principle.
The credence in heads is `θ` on Sunday, on waking and after "it is Monday", for every positive
centred prior; on waking the credence in tails is divided between Monday and Tuesday in
proportion to their priors. -/
theorem meacham_account {π : Coin → ℚ} (hH : π .H = θ) (hT : π .T = 1 - θ)
    (hpos : ∀ c s, 0 < hp c s) :
    (comp π hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      (comp π hp).world (centres (lewisExp θ) hWake) .H = θ ∧
      (comp π hp).world (centres (lewisExp θ) hTold) .H = θ ∧
      comp π hp (centres (lewisExp θ) hWake) .T .monWake =
        (1 - θ) * (hp .T .monWake / (hp .T .monWake + hp .T .tueWake)) := by
  have hV : ∀ h : List Obs, (∀ c, (centres (lewisExp θ) h c).Nonempty) →
      htMass π (centres (lewisExp θ) h) = 1 := by
    intro h hh
    have : (centres (lewisExp θ) h).worlds = univ := by ext c; simp [hh c]
    rw [htMass, this, Coin.sum_eq, hH, hT]; ring
  have n1 : ∀ c, (centres (lewisExp θ) hSun c).Nonempty := fun c => by
    rw [(centres_lewis θ c).1]; simp
  have n2 : ∀ c, (centres (lewisExp θ) hWake c).Nonempty := fun c => by
    rw [(centres_lewis θ c).2.1]; cases c <;> simp
  have n3 : ∀ c, (centres (lewisExp θ) hTold c).Nonempty := fun c => by
    rw [(centres_lewis θ c).2.2]; simp
  have key : ∀ h : List Obs, (∀ c, (centres (lewisExp θ) h c).Nonempty) →
      (comp π hp).world (centres (lewisExp θ) h) .H = θ := fun h hh => by
    rw [comp_world π (Finset.sum_pos (fun s _ => hpos .H s) (hh .H)).ne', hV h hh, hH, div_one]
  refine ⟨key _ n1, key _ n2, key _ n3, ?_⟩
  rw [comp_apply _ _ (by rw [(centres_lewis θ .T).2.1]; simp), hV _ n2, hT, div_one,
    (centres_lewis θ .T).2.1, Finset.sum_pair (by decide)]

/-- **Lewis's account as self-sampling with a fixed reference class.** With the awakenings as
reference class, `DeSe.ssa` gives heads `θ` on waking and `2θ / (1 + θ)` on the centred evidence
"it is Monday" (the Monday awakening of each world): the values of `lewis_account` and of
`ElgaLewis.lewis_argument`. -/
theorem lewis_ssa (h0 : 0 < θ) :
    (ssa (lewisExp θ).prior (centres (lewisExp θ) hWake)).world (centres (lewisExp θ) hWake) .H =
        θ ∧
      (ssa (lewisExp θ).prior (centres (lewisExp θ) hWake)).world (fun _ => {.monWake}) .H =
        2 * θ / (1 + θ) := by
  refine ⟨?_, ?_⟩
  · have hw : (centres (lewisExp θ) hWake).worlds = univ := by
      ext c; rw [Evidence.mem_worlds, (centres_lewis θ c).2.1]; cases c <;> simp
    rw [ssa_world_self, ite_eq_left (by rw [(centres_lewis θ .H).2.1]; simp), htMass, hw,
      Coin.sum_eq]
    simp only [prior_heads, prior_tails]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · have hle : (fun _ => {Stage.monWake} : Evidence Coin Stage) ≤ centres (lewisExp θ) hWake := by
      intro c; rw [(centres_lewis θ c).2.1]; cases c <;> simp
    rw [ssa_world _ hle, Coin.sum_eq, (centres_lewis θ .H).2.1, (centres_lewis θ .T).2.1,
      Finset.card_pair (by decide)]
    simp only [prior_heads, prior_tails, Finset.card_singleton, Nat.cast_one, mul_one, div_one]
    rw [div_eq_div_iff (by push_cast; linarith) (by linarith)]
    push_cast
    ring

/-- Hypothetical priors satisfying the premises of Elga's account: every centre of a world gets
the chance of the world. -/
theorem elga_account_inst (h0 : 0 < θ) (h1 : θ < 1) :
    let hp : Coin → Stage → ℚ := fun c _ => (lewisExp θ).prior c
    (∀ c s, 0 < hp c s) ∧ (cc hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      hp .H .monWake * hp .T .sun = hp .T .monWake * hp .H .sun ∧
      hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake ∧
      hp .T .monWake = hp .T .tueWake := by
  refine ⟨fun c s => ?_, ?_, ?_, ?_, rfl⟩
  · cases c <;> simp only [lewisExp] <;> linarith
  · rw [(cc_lewis _ θ).1]; simp only [prior_heads, prior_tails]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · simp only [prior_heads, prior_tails]; ring
  · simp only [prior_heads, prior_tails]; ring

/-- Hypothetical priors satisfying the premises of Lewis's account: the chance of the world on
Sunday, and afterwards the chance of the world divided among its awakenings. -/
theorem lewis_account_inst (h0 : 0 < θ) (h1 : θ < 1) :
    let hp : Coin → Stage → ℚ := fun c s =>
      match c, s with
      | .T, .monWake => (1 - θ) / 2
      | .T, .monTold => (1 - θ) / 2
      | .T, .tueWake => (1 - θ) / 2
      | .T, .sun => 1 - θ
      | .H, _ => θ
    (∀ c s, 0 < hp c s) ∧ (cc hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      (cc hp).world (centres (lewisExp θ) hWake) .H =
        (cc hp).world (centres (lewisExp θ) hSun) .H ∧
      hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake ∧
      hp .T .monWake = hp .T .tueWake := by
  refine ⟨fun c s => ?_, ?_, ?_, ?_, rfl⟩
  · cases c <;> cases s <;> simp only <;> linarith
  · rw [(cc_lewis _ θ).1]; simp only
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · rw [(cc_lewis _ θ).1, (cc_lewis _ θ).2.1]; simp only
    rw [show θ + ((1 - θ) / 2 + (1 - θ) / 2) = 1 by ring, show θ + (1 - θ) = 1 by ring]
  · simp only; ring

end Accounts

/-! ## Multiplying and destroying alternatives -/

section Alternatives

/-- Two worlds: the strange world `true`, with `m` subjectively indistinguishable alternatives
(you and `m - 1` brains in vats), and the normal world `false`, with one. -/
def alts (m : ℕ) : Evidence Bool ℕ := fun w => if w then Finset.range m else Finset.range 1

/-- The prior: `p` for the strange world. -/
def strange (p : ℚ) : Bool → ℚ := fun w => if w then p else 1 - p

variable {p : ℚ}

theorem alts_le {m M : ℕ} (h : m ≤ M) : alts m ≤ alts M := by
  intro w
  cases w
  · exact le_rfl
  · exact Finset.range_subset_range.2 h

/-- **Elga's account**: the credence in a world goes up and down with its number of
alternatives. -/
theorem alts_elga (p : ℚ) (m : ℕ) :
    (elga (strange p)).world (alts m) true = p * m / (p * m + (1 - p)) := by
  rw [elga_world, elgaMass, Fintype.sum_bool]
  simp [alts, strange]

/-- **Lewis's account**: with the reference class fixed when there were `M` alternatives, the
credence in the world is weighed by the fraction `m / M` that remains. -/
theorem alts_ssa (p : ℚ) {m M : ℕ} (h : m ≤ M) :
    (ssa (strange p) (alts M)).world (alts m) true =
      p * m / M / (p * m / M + (1 - p)) := by
  rw [ssa_world _ (alts_le h), Fintype.sum_bool]
  simp [alts, strange]

/-- No-Increase: on the reference class itself the credence is the prior. -/
theorem alts_ssa_self {M : ℕ} (hM : 0 < M) :
    (ssa (strange p) (alts M)).world (alts M) true = p := by
  have : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [alts_ssa p le_rfl, mul_div_assoc, div_self this, mul_one,
    show p + (1 - p) = 1 by ring, div_one]

/-- **Meacham's account**: the credence does not depend on the number of alternatives. -/
theorem alts_ht (p : ℚ) {m : ℕ} (hm : 0 < m) : (ht (strange p)).world (alts m) true = p := by
  have hw : (alts m).worlds = univ := by
    ext w; cases w <;> simp [alts, hm.ne']
  rw [ht_world, ite_eq_left (by simp [alts, hm.ne']), htMass, hw, Fintype.sum_bool]
  simp [strange]

/-- **Appendix A, the Many Brains Argument.** On Elga's account, with `t + 1` alternatives at the
duplicating world at time `t`, `cr_t(D) = p (t+1) / (p (t+1) + (1 - p))`. -/
theorem manyBrains (p : ℚ) (t : ℕ) :
    (elga (strange p)).world (alts (t + 1)) true = p * (t + 1) / (p * (t + 1) + (1 - p)) := by
  rw [alts_elga]; push_cast; rfl

/-- "Your credence in this hypothesis should be constantly increasing and will converge to 1." -/
theorem manyBrains_tendsto (h0 : 0 < p) (h1 : p < 1) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, 1 - ε < (elga (strange p)).world (alts (t + 1)) true := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((1 - p) / (ε * p))
  refine ⟨T, fun t ht => ?_⟩
  have htq : (T : ℚ) ≤ t := by exact_mod_cast ht
  have hεp : 0 < ε * p := mul_pos hε h0
  rw [div_lt_iff₀ hεp] at hT
  have hd : 0 < p * (t + 1) + (1 - p) := by nlinarith
  rw [manyBrains, lt_div_iff₀ hd]
  nlinarith

/-- **Appendix B, the Sadistic Scientists Argument.** On Lewis's account, after `n` brains are
created (No-Increase) and destroyed again (conditionalization), the credence in the world where
this happens is `p / (p + (1 - p) (n + 1))`. -/
theorem sadisticScientists (p : ℚ) (n : ℕ) :
    (ssa (strange p) (alts (n + 1))).world (alts 1) true = p / (p + (1 - p) * (n + 1)) := by
  rw [alts_ssa p (Nat.succ_le_succ (Nat.zero_le n))]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [div_div, mul_one]
  congr 1
  field_simp

/-- "As each second passes, your credence that you are in such a world will decrease and
converge to 0": in the number `n` of brains. -/
theorem sadisticScientists_tendsto (h0 : 0 < p) (h1 : p < 1) {ε : ℚ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (ssa (strange p) (alts (n + 1))).world (alts 1) true < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (p / (ε * (1 - p)))
  refine ⟨N, fun n hn => ?_⟩
  have hnq : (N : ℚ) ≤ n := by exact_mod_cast hn
  have hε' : 0 < ε * (1 - p) := mul_pos hε (by linarith)
  rw [div_lt_iff₀ hε'] at hN
  have hd : 0 < p + (1 - p) * (n + 1) := by nlinarith
  rw [sadisticScientists, div_lt_iff₀ hd]
  nlinarith

/-! ### The Up-and-Down case

Tails (`true`): every day at noon `2a` brains are created, at midnight `a` of them are destroyed.
At the start of day `d` there are `1 + d a` alternatives at the tails world. -/

/-- **Up-and-Down on Elga's account**: after `d` days the credence in tails is the Elga credence
with `1 + d a` alternatives. -/
theorem upDown_elga (p : ℚ) (a d : ℕ) :
    (elga (strange p)).world (alts (1 + d * a)) true =
      p * (1 + d * a) / (p * (1 + d * a) + (1 - p)) := by
  rw [alts_elga]; push_cast; rfl

/-- "Your credence that the coin came up tails will converge to 1." -/
theorem upDown_elga_tendsto (h0 : 0 < p) (h1 : p < 1) {a : ℕ} (ha : 0 < a) {ε : ℚ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 - ε < (elga (strange p)).world (alts (1 + d * a)) true := by
  obtain ⟨T, hT⟩ := manyBrains_tendsto h0 h1 hε
  refine ⟨T, fun d hd => ?_⟩
  rw [Nat.add_comm]
  exact hT (d * a) (hd.trans (Nat.le_mul_of_pos_right d ha))

/-- **Up-and-Down on Meacham's account**: the credence in tails stays `p`. -/
theorem upDown_ht (p : ℚ) (a d : ℕ) : (ht (strange p)).world (alts (1 + d * a)) true = p :=
  alts_ht p (by omega)

/-- One day on Lewis's account, in odds. At noon the reference class becomes the `M`
alternatives then present and the credence `q` is kept (No-Increase); at midnight `m` remain and
the credence is conditionalized: the odds of the world are multiplied by `m / M`. -/
theorem odds_alts_ssa {q : ℚ} (q0 : 0 < q) (q1 : q < 1) {m M : ℕ} (hm : 0 < m) (h : m ≤ M) :
    (ssa (strange q) (alts M)).world (alts m) true /
        (1 - (ssa (strange q) (alts M)).world (alts m) true) =
      q / (1 - q) * (m / M) := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hMq : (0 : ℚ) < M := by exact_mod_cast hm.trans_le h
  have hA : 0 < q * m / M := by positivity
  have hB : 0 < 1 - q := by linarith
  rw [alts_ssa q h]
  have : 1 - q * m / M / (q * m / M + (1 - q)) = (1 - q) / (q * m / M + (1 - q)) := by
    field_simp; ring
  rw [this, div_div_div_cancel_right₀ (by positivity)]
  field_simp

/-- The odds of tails on Lewis's account at the start of day `d`, from prior odds `k`: each day
they are multiplied by the fraction `(1 + (d+1) a) / (1 + d a + 2a)` of the noon alternatives
that survive midnight (`odds_alts_ssa`). -/
def lewisOdds (a : ℕ) (k : ℚ) : ℕ → ℚ
  | 0 => k
  | d + 1 => lewisOdds a k d * ((1 + (d + 1) * a) / (1 + d * a + 2 * a))

/-- The daily factor of `lewisOdds` is the one of `odds_alts_ssa`, with `m = 1 + (d+1) a` and
`M = 1 + d a + 2a`. -/
theorem lewisOdds_step {q : ℚ} (q0 : 0 < q) (q1 : q < 1) (a d : ℕ) :
    (ssa (strange q) (alts (1 + d * a + 2 * a))).world (alts (1 + (d + 1) * a)) true /
        (1 - (ssa (strange q) (alts (1 + d * a + 2 * a))).world (alts (1 + (d + 1) * a)) true) =
      q / (1 - q) * ((1 + (d + 1) * a) / (1 + d * a + 2 * a)) := by
  rw [odds_alts_ssa q0 q1 (by omega) (by nlinarith)]
  push_cast
  rfl

/-- **Up-and-Down on Lewis's account**: the daily factors telescope. After `d` days the odds of
tails are `k (1 + a) / (1 + (d + 1) a)`. -/
theorem upDown_lewis (a : ℕ) (k : ℚ) (d : ℕ) :
    lewisOdds a k d = k * (1 + a) / (1 + (d + 1) * a) := by
  induction d with
  | zero => simp only [lewisOdds, Nat.cast_zero, zero_add, one_mul]
            rw [mul_div_assoc, div_self (by positivity), mul_one]
  | succ d ih =>
    rw [lewisOdds, ih]
    have h1 : (1 : ℚ) + (d + 1) * a ≠ 0 := by positivity
    have h2 : (1 : ℚ) + d * a + 2 * a ≠ 0 := by positivity
    have h3 : (1 : ℚ) + ((d + 1 : ℕ) + 1) * a ≠ 0 := by positivity
    push_cast at h3 ⊢
    field_simp
    ring

/-- "Your credence that the coin came up heads will converge to 1": the odds of tails tend to
zero. -/
theorem upDown_lewis_tendsto {a : ℕ} (ha : 0 < a) (k : ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, lewisOdds a k d < ε := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  obtain ⟨D, hD⟩ := exists_nat_gt (k * (1 + a) / (ε * a))
  refine ⟨D, fun d hd => ?_⟩
  have hdq : (D : ℚ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by positivity)] at hD
  rw [upDown_lewis, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε haq]

end Alternatives

/-! ## The black and white rooms -/

section Rooms

/-- The colour of the room (`false` is black): on tails Monday is black and Tuesday white; on
heads a second fair coin `t` decides. -/
def roomCol : Coin → Bool → Bool → Bool := fun c t s =>
  match c with
  | .H => t
  | .T => s

private theorem card_room (c : Coin) (t col : Bool) :
    ((awake c).filter fun s => roomCol c t s = col).card =
      match c with
      | .H => if t = col then 1 else 0
      | .T => 1 := by
  revert c t col; decide

/-- The rooms are a tagging of the awakenings at rate `1/2`. -/
theorem room_tagging : Tagging (fun _ : Bool => (1 / 2 : ℚ)) awake roomCol (1 / 2) where
  pos _ := by norm_num
  sum_eq_one := by rw [Fintype.sum_bool]; norm_num
  rate_pos := by norm_num
  inj c t := by
    cases c
    · simp [awake]
    · intro a _ b _ h; exact h
  rate c col := by
    rw [Fintype.sum_bool]
    simp only [card_room, card_awake]
    cases c <;> cases col <;> norm_num

variable {θ : ℚ}

/-- **Compartmentalized conditionalization in the rooms**: with eyes closed the credence in
heads is `θ`; after seeing either colour it is `θ / (2 - θ)`: "your credence in heads/tails
will become 1/3 / 2/3". -/
theorem room_comp (c : Bool) :
    ∑ t, (ht (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world (untagged awake) (.H, t) = θ ∧
      ∑ t, (ht (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world
        (tagged awake roomCol c) (.H, t) = θ / (2 - θ) := by
  refine ⟨?_, ?_⟩
  · rw [ht_untagged room_tagging.sum_eq_one, ht_awake]
  · rw [ht_tagged room_tagging, elga_awake]

/-- **Elga's account in the rooms**: `θ / (2 - θ)` before and after. -/
theorem room_elga (c : Bool) :
    ∑ t, (elga (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world (untagged awake) (.H, t) =
        θ / (2 - θ) ∧
      ∑ t, (elga (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world
        (tagged awake roomCol c) (.H, t) = θ / (2 - θ) := by
  refine ⟨?_, ?_⟩
  · rw [elga_untagged room_tagging.sum_eq_one, elga_awake]
  · rw [world_tagged_of_sync (elga_sync _) room_tagging, elga_awake]

/-- **Lewis's account in the rooms**: with the awakenings as reference class the credence in
heads is `θ` before and after the room is seen. -/
theorem room_lewis (h0 : 0 < θ) (h1 : θ < 1) (c : Bool) :
    ∑ t, (ssa (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ)) (untagged awake)).world
      (tagged awake roomCol c) (.H, t) = θ := by
  have hle : (tagged awake roomCol c : Evidence (Coin × Bool) Bool) ≤ untagged awake :=
    fun x => Finset.filter_subset _ _
  simp only [ssa_world _ hle, Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool]
  simp only [tagged, untagged, tagPrior, coin, card_room, card_awake]
  have : (2 : ℚ) - 2 * θ + 2 * θ ≠ 0 := by norm_num
  cases c <;> norm_num <;> field_simp <;> ring

end Rooms

end SOA.Papers.Meacham
