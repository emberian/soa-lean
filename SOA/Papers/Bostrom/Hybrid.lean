import SOA.Papers.Meacham.Compartmentalized

/-!
# Bostrom (2007): the hybrid model

N. Bostrom, *Sleeping Beauty and self-location: a hybrid model*, Synthese 157 (2007) 59–78,
doi:10.1007/s11229-006-9010-7 (`source/dese/bostrom2007.pdf`, the author's preprint).

## The model

Bostrom divides "one's credence in being any one particular duplicate with the total number of
duplicates", the duplicates being the agent-parts "in the same subjective evidential state as
her current agent-part". With the agent-parts of an evidential state as information set this is
the rule `DeSe.ht`: self-sampling whose reference class is the present information set
(`DeSe.ht_eq_ssa_self`). Its two constraints:

* **Constraint P**: on waking `P(H1) = 1/2`, `P(T1) = P(T2) = 1/4`, so
  `P(HEADS | H1 ∨ T1) = 2/3` (`constraint_P`, for a coin of chance `θ`).
* **Constraint P+ (corrected)**: `P+(HEADS | H1M ∨ T1M) = 1/2`, where `h1m`, `t1m` are the
  agent-parts that know that it is Monday (`constraint_Pplus`). These are other stages than
  `h1`, `t1`; on waking `P(H1M ∨ T1M) = 0` and the conditional credence is undefined
  (`mass_told_eq_zero`).

## Main results

* `mass_centres_eq_zero`: in the temporal model the information sets of two different histories
  are disjoint, so a rule supported on its information set gives the later information set
  credence zero. Conditionalization from one remembered history to the next is never
  applicable as it stands (Bostrom's point about `α⁻` and `α⁺`; Halpern §4.4: "these spaces are
  either disjoint or identical"). Elga and Lewis conditionalize by identifying the told stages
  with the waking ones (`ElgaLewis.CommonGround.told`); the hybrid model declines to.
* `extreme_lewis`, `extreme_elga`, `extreme_hybrid`: Extreme Sleeping Beauty with `N`
  awakenings on tails: `N θ / (N θ + 1 - θ)` after "Monday" on Lewis's view, `θ / (θ + N (1 - θ))`
  on waking on Elga's, `θ` throughout on the hybrid model. `highRoller`: Beauty the High Roller.
* `twoFold_heads`, `twoFold_monday`, `twoFold_told`: the hybrid model on the 2-fold problem:
  `P(HEADS) = 5/12`, `P(HEADS | MONDAY) = 10/17`, and `1/2` once told.
* **The hybrid model as a stream theory.** `doubleHalfer_iff`: a bridge on Lewis's experiment
  (weights on stages, read by `credAll`) has credence `θ` in heads on Sunday, on waking and
  after "Monday" iff its heads and tails weights balance at each of the three histories.
  `hybridBridge` is such a bridge (`hybrid_values`), with Bostrom's waking credences
  (`hybrid_centred`). `halting_ge_tuesday`: every such bridge stops, at the heads-Monday
  awakening and before she is told, at least as much weight as it gives Tuesday's awakening; so
  a bridge that never stops early gives Tuesday no weight (`leafOnly_doubleHalfer`).
  `hybrid_told_prob`: on waking, `hybridBridge` expects "it is Monday" to follow with
  probability `1/2`; `told_prob_le_half`: no double-halfer bridge with Constraint P's weight
  on Tuesday does better. The bridge is this file's construction. Bostrom's model assigns no
  probability on waking to being told next (`P(H1M ∨ T1M) = 0` is a credence about the present
  agent-part), so the `1/2` is a cost of realising his three credences in the stream framework
  and not a claim of his.

## Fidelity

* **Constraint P.** Source: "`P(H1) = 1/2`, `P(T1) = P(T2) = 1/4` … `P(HEADS | H1 ∨ T1) = 2/3`".
  Proved for chance `θ`: `θ`, `(1-θ)/2`, `(1-θ)/2`, `2θ / (1 + θ)`.
* **Corrected Constraint P+.** Source: "at that point Beauty knows that her current agent-part
  is either `h1m` or `t1m`. The information she has just obtained is therefore not `(H1 ∨ T1)`,
  but rather `(H1M ∨ T1M)`" and "`P(H1M ∨ T1M) = 0`, this expression is undefined". Proved on
  `ElgaLewis.lewisExp θ`, whose stages `monWake`, `monTold`, `tueWake` are `h1/t1`, `h1m/t1m`,
  `t2`. What the model gives up is `DeSe.Rule.CC` for hypothetical stronger evidence
  (`DeSe.ht_not_CC`); between remembered histories that principle is vacuous for it.
* **Extreme Sleeping Beauty.** Source: `P+(HEADS) = 1,000,001/1,000,002` for "a million
  subsequent days", that is `N = 1,000,001` awakenings on tails; and `1/1,000,002` for the
  Doppelganger version on the 1/3 view. Both are the instances `extreme_lewis_million`,
  `extreme_elga_million`.
* **Beauty the High Roller.** Source (note 13): "With `P(H*) = 2^{-10}` …, `P(M | H*) = 1`, and
  `P(M | ¬H*) = 2/1,000,002`", giving the ghost "99.8%" and an expected value of about `$798`.
  The story has "this procedure will be repeated for a total of one million days" if she loses.
  Read as a million awakenings in all, `P(M | ¬H*) = 1/1,000,000` and Lewis's credence is
  `1000000/1001023 ≈ 0.99898` (`highRoller`); read as a million days after Monday (the wording
  of Extreme Sleeping Beauty), `1/1,000,001` and `1000001/1001024` (`highRoller_subsequent`).
  Neither is the note's `2/1,000,002 = 1/500,001`, which gives `500001/501024 ≈ 0.99796`
  (`highRoller_source`). A slip of a factor two in the note; all three values are `99.8%` or
  `99.9%` to three figures, the expected value is `≈ $798` or `≈ $897`, and the conclusion drawn,
  that the bet has positive expected value on the 1/2 view, holds in each case. (The paragraph
  before the story also has the outcomes the other way round: a million awakenings if all ten
  land heads. The note follows the story.)
* **2-fold.** Source: `P(HEADS) = 5/12`, `P(HEADS | MONDAY) = (5/12)/(17/24) = 10/17`, and
  `1/2` for the agent-parts that know it is Monday. Proved by evaluation.
* **Stream theory.** Not in the source, which has no weights on streams and no probability of
  a next observation. Non-vacuity of `doubleHalfer_iff`: `hybrid_values`.
  Negative test: `ElgaLewis.forwardAddress` does not balance at waking and is Elga's
  (`ElgaLewis.elga_forward`).
* Excluded: the Presumptuous Philosopher and cosmological applications; Three Thousand Weeks
  (one world, so every rule here is the uniform distribution over its agent-parts).

## References

* N. Bostrom, as above.
* N. Bostrom, *Anthropic Bias*, Routledge 2002 (`source/bostrom`; the Self-Sampling Assumption).
-/

open Finset

namespace SOA.Papers.Bostrom.Hybrid

open SOA.Problems SOA.Papers.DeSe

/-! ## The two constraints -/

section Constraints

variable {θ : ℚ}

/-- **Constraint P**, for a coin of chance `θ`: on waking `P(H1) = θ`,
`P(T1) = P(T2) = (1 - θ) / 2`, and `P(HEADS | H1 ∨ T1) = 2θ / (1 + θ)`. -/
theorem constraint_P (h0 : 0 < θ) :
    ht (coin θ) awake .H false = θ ∧ ht (coin θ) awake .T false = (1 - θ) / 2 ∧
      ht (coin θ) awake .T true = (1 - θ) / 2 ∧
      ht (coin θ) awake .H false / (ht (coin θ) awake .H false + ht (coin θ) awake .T false) =
        2 * θ / (1 + θ) := by
  have hV : htMass (coin θ) awake = 1 := by
    rw [htMass, worlds_awake, Coin.sum_eq]; simp only [coin]; ring
  have a : ht (coin θ) awake .H false = θ := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  have b : ht (coin θ) awake .T false = (1 - θ) / 2 := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  have c : ht (coin θ) awake .T true = (1 - θ) / 2 := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  refine ⟨a, b, c, ?_⟩
  rw [a, b, div_eq_div_iff (by linarith) (by linarith)]
  ring

open ElgaLewis Halpern in
/-- **Constraint P+, corrected**: among the agent-parts that know it is Monday the credence in
heads is its chance. -/
theorem constraint_Pplus (θ : ℚ) : htCred (lewisExp θ) {.H} hTold = θ := (htCred_lewis θ).2.2

end Constraints

section Disjoint

variable {W S α : Type*} [DecidableEq S] [DecidableEq α] [Fintype W] (X : Experiment W S α)

open Halpern

omit [DecidableEq S] in
/-- **Different remembered histories have disjoint information sets**, so a rule supported on
its information set gives a later one credence zero: there is nothing to conditionalize on. -/
theorem mass_centres_eq_zero {P : Rule W S} (hP : ∀ K w s, s ∉ K w → P K w s = 0)
    {h h' : List α} (hne : h ≠ h') : P.mass (centres X h) (centres X h') = 0 := by
  unfold Rule.mass
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun s hs => hP _ w s fun hs' => ?_
  rw [centres, Finset.mem_filter] at hs hs'
  exact hne (hs'.2.symm.trans hs.2)

open ElgaLewis in
/-- "`P(H1M ∨ T1M) = 0`": on waking the hybrid model gives no credence to the agent-parts that
know it is Monday. -/
theorem mass_told_eq_zero (θ : ℚ) :
    (ht (lewisExp θ).prior).mass (centres (lewisExp θ) hWake) (centres (lewisExp θ) hTold) = 0 :=
  mass_centres_eq_zero _ (fun K w s hs => by rw [ht, comp, ite_eq_right hs]) (by decide)

end Disjoint

/-! ## Extreme Sleeping Beauty -/

section Extreme

open Meacham

variable {θ : ℚ}

/-- **Extreme Sleeping Beauty on Lewis's view**: `N` awakenings on tails, then "it is Monday":
the credence in heads is `N θ / (N θ + 1 - θ)`. (`strange (1 - θ)` puts the tails world at
`true`.) -/
theorem extreme_lewis (h0 : 0 < θ) (N : ℕ) (hN : 0 < N) :
    1 - (ssa (strange (1 - θ)) (alts N)).world (alts 1) true = N * θ / (N * θ + 1 - θ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hnθ : 0 ≤ n * θ := mul_nonneg hn h0.le
  have hd : (0 : ℚ) < 1 - θ + (1 - (1 - θ)) * (n + 1) := by nlinarith
  have hd' : ((n + 1 : ℕ) : ℚ) * θ + 1 - θ ≠ 0 := by push_cast; nlinarith
  rw [sadisticScientists, eq_div_iff hd', one_sub_div hd.ne', div_mul_eq_mul_div,
    div_eq_iff hd.ne']
  push_cast
  ring

/-- **Extreme Sleeping Beauty on Elga's view**: on waking the credence in heads is
`θ / (θ + N (1 - θ))`. -/
theorem extreme_elga (N : ℕ) (hN : 0 < N) (h0 : 0 < θ) (h1 : θ < 1) :
    1 - (elga (strange (1 - θ))).world (alts N) true = θ / (θ + N * (1 - θ)) := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hd : (0 : ℚ) < (1 - θ) * N + (1 - (1 - θ)) := by nlinarith
  have hd' : (0 : ℚ) < θ + N * (1 - θ) := by nlinarith
  rw [alts_elga, one_sub_div hd.ne', div_eq_div_iff hd.ne' hd'.ne']
  ring

/-- **Extreme Sleeping Beauty on the hybrid model**: the chance of tails, whatever `N`. -/
theorem extreme_hybrid (N : ℕ) (hN : 0 < N) :
    (ht (strange (1 - θ))).world (alts N) true = 1 - θ ∧
      (ht (strange (1 - θ))).world (alts 1) true = 1 - θ :=
  ⟨alts_ht _ hN, alts_ht _ one_pos⟩

/-- "`P+(HEADS) = 1,000,001/1,000,002`." -/
theorem extreme_lewis_million :
    1 - (ssa (strange (1 - 1 / 2 : ℚ)) (alts 1000001)).world (alts 1) true =
      1000001 / 1000002 := by
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- "`P(HEADS) = 1/1,000,002`." -/
theorem extreme_elga_million :
    1 - (elga (strange (1 - 1 / 2 : ℚ))).world (alts 1000001) true = 1 / 1000002 := by
  rw [extreme_elga _ (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- **Beauty the High Roller.** `H*` (ten heads) has chance `2⁻¹⁰`; if it fails there are a
million awakenings. On Lewis's view, told that it is the first awakening, the credence in `H*`
is `1000000/1001023`, and the bet (win `1000` on `H*`, lose `100000` otherwise) has positive
expectation. -/
theorem highRoller :
    1 - (ssa (strange (1 - 1 / 1024 : ℚ)) (alts 1000000)).world (alts 1) true =
        1000000 / 1001023 ∧
      (0 : ℚ) < 1000000 / 1001023 * 1000 + (1 - 1000000 / 1001023) * (-100000) := by
  refine ⟨?_, by norm_num⟩
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- The other reading of the story, a million awakenings after Monday's: `1000001/1001024`. -/
theorem highRoller_subsequent :
    1 - (ssa (strange (1 - 1 / 1024 : ℚ)) (alts 1000001)).world (alts 1) true =
      1000001 / 1001024 := by
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- The figures of the source's note 13: with `P(M | ¬H*) = 2/1,000,002` the posterior is
`500001/501024 ≈ 0.998`. -/
theorem highRoller_source :
    (1 / 1024 : ℚ) / (1 / 1024 + 2 / 1000002 * (1 - 1 / 1024)) = 500001 / 501024 ∧
      (997 / 1000 : ℚ) < 500001 / 501024 ∧ (500001 / 501024 : ℚ) < 999 / 1000 := by
  norm_num

end Extreme

/-! ## The 2-fold problem -/

section TwoFold

/-- The 2-fold problem. A world is the pair of coins of week 1 and week 2 (`true` is heads); an
agent-part is a week (`false` is week 1) and a day (`false` is Monday). She is awake on Monday,
and on Tuesday when the coin of that week fell tails. -/
def twoFold : Evidence (Bool × Bool) (Bool × Bool) :=
  fun c => univ.filter fun s => s.2 = false ∨ (if s.1 then c.2 else c.1) = false

/-- The agent-parts that know it is Monday: one per week, in every world. -/
def twoFoldTold : Evidence (Bool × Bool) (Bool × Bool) :=
  fun _ => univ.filter fun s => s.2 = false

/-- The hybrid credence of a centred proposition `A` at the information set `K`. -/
def centred (K : Evidence (Bool × Bool) (Bool × Bool))
    (A : Bool × Bool → Bool × Bool → Bool) : ℚ :=
  ∑ c, ∑ s ∈ K c, if A c s then ht (fun _ => (1 / 4 : ℚ)) K c s else 0

/-- "My current awakening is in a trial where the coin fell heads." -/
def inHeads : Bool × Bool → Bool × Bool → Bool := fun c s => if s.1 then c.2 else c.1

/-- **`P(HEADS) = 5/12`.** -/
theorem twoFold_heads : centred twoFold inHeads = 5 / 12 := by decide +kernel

/-- **`P(HEADS | MONDAY) = (5/12) / (17/24) = 10/17`.** -/
theorem twoFold_monday :
    centred twoFold (fun _ s => !s.2) = 17 / 24 ∧
      centred twoFold (fun c s => inHeads c s && !s.2) / centred twoFold (fun _ s => !s.2) =
        10 / 17 := by
  have a : centred twoFold (fun _ s => !s.2) = 17 / 24 := by decide +kernel
  have b : centred twoFold (fun c s => inHeads c s && !s.2) = 5 / 12 := by decide +kernel
  exact ⟨a, by rw [a, b]; norm_num⟩

/-- **Told that it is Monday, `1/2`.** -/
theorem twoFold_told : centred twoFoldTold inHeads = 1 / 2 := by decide +kernel

end TwoFold

/-! ## The hybrid model as a stream theory -/

section Stream

open ElgaLewis

variable (θ : ℚ)

/-- The weight of a bridge, in world `c`, on the streams beginning with `h`; it does not depend
on the chance. -/
def inner (b : Bridge Coin Stage) (c : Coin) (h : List Obs) : ℚ :=
  ∑ s ∈ ElgaLewis.stages c,
    if h <+: stream (lewisExp 0) (lewisExp 0).memory c s then b.sel c s else 0

theorem rhoAll_eq (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    rhoAll (lewisExp θ) (lewisExp θ).memory b E h =
      ∑ c ∈ E, (lewisExp θ).prior c * inner b c h := rfl

/-- The six weights. -/
theorem inner_values (b : Bridge Coin Stage) :
    (inner b .H hSun = b.sel .H .sun + b.sel .H .monWake + b.sel .H .monTold ∧
      inner b .T hSun = b.sel .T .sun + b.sel .T .monWake + b.sel .T .monTold +
        b.sel .T .tueWake) ∧
    (inner b .H hWake = b.sel .H .monWake + b.sel .H .monTold ∧
      inner b .T hWake = b.sel .T .monWake + b.sel .T .monTold + b.sel .T .tueWake) ∧
    (inner b .H hTold = b.sel .H .monTold ∧ inner b .T hTold = b.sel .T .monTold) := by
  have hT : (ElgaLewis.stages .T) = {.sun, .monWake, .monTold, .tueWake} := rfl
  have hH : (ElgaLewis.stages .H) = {.sun, .monWake, .monTold} := rfl
  have s1 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .sun = hSun := fun _ => rfl
  have s2 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .monWake = hWake := fun _ => rfl
  have s3 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .monTold = hTold := fun _ => rfl
  have s4 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .tueWake = hWake := fun _ => rfl
  have p1 : hSun <+: hSun := by decide
  have p2 : hSun <+: hWake := by decide
  have p3 : hSun <+: hTold := by decide
  have p4 : ¬ hWake <+: hSun := by decide
  have p5 : hWake <+: hWake := by decide
  have p6 : hWake <+: hTold := by decide
  have p7 : ¬ hTold <+: hSun := by decide
  have p8 : ¬ hTold <+: hWake := by decide
  have p9 : hTold <+: hTold := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_left p1, ite_eq_left p2, ite_eq_left p3]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_left p1, ite_eq_left p2,
      ite_eq_left p3, ite_eq_left p2]; ring
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_right p4, ite_eq_left p5, ite_eq_left p6]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_right p4, ite_eq_left p5,
      ite_eq_left p6, ite_eq_left p5]; ring
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_right p7, ite_eq_right p8, ite_eq_left p9]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_right p7, ite_eq_right p8,
      ite_eq_left p9, ite_eq_right p8]; ring

variable {θ}

/-- The credence in heads of a bridge at a history, by its heads and tails weights. -/
theorem credAll_heads (b : Bridge Coin Stage) (h : List Obs) :
    credAll (lewisExp θ) (lewisExp θ).memory b {.H} h =
      θ * inner b .H h / (θ * inner b .H h + (1 - θ) * inner b .T h) := by
  rw [credAll, rhoAll_eq, rhoAll_eq, Finset.sum_singleton, Coin.sum_eq, prior_heads,
    prior_tails]

/-- A bridge has the chance of heads as its credence at `h` iff its heads and tails weights on
the streams through `h` are equal. -/
theorem credAll_heads_eq_iff (h0 : 0 < θ) (h1 : θ < 1) (b : Bridge Coin Stage) {h : List Obs}
    (hH : 0 < inner b .H h) (hT : 0 ≤ inner b .T h) :
    credAll (lewisExp θ) (lewisExp θ).memory b {.H} h = θ ↔ inner b .H h = inner b .T h := by
  have hd : 0 < θ * inner b .H h + (1 - θ) * inner b .T h := by
    have := mul_pos h0 hH
    have := mul_nonneg (sub_pos.2 h1).le hT
    linarith
  rw [credAll_heads, div_eq_iff hd.ne']
  constructor
  · intro e
    have : θ * (1 - θ) * (inner b .H h - inner b .T h) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos h0 (sub_pos.2 h1)).ne'
    · linarith
  · intro e; rw [e]; ring

/-- **The double halfers among the bridges.** A nonnegative bridge with weight on the heads
stream through "Monday" has credence `θ` in heads on Sunday, on waking and after "it is Monday"
iff its heads and tails weights balance at each of the three histories. -/
theorem doubleHalfer_iff (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold) :
    (credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
        credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
        credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) ↔
      b.sel .H .sun = b.sel .T .sun ∧
        b.sel .H .monWake = b.sel .T .monWake + b.sel .T .tueWake ∧
        b.sel .H .monTold = b.sel .T .monTold := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values b
  have n := hb
  have i1 : 0 < inner b .H hSun := by rw [a1]; linarith [n .H .sun, n .H .monWake]
  have i2 : 0 ≤ inner b .T hSun := by
    rw [a2]; linarith [n .T .sun, n .T .monWake, n .T .monTold, n .T .tueWake]
  have i3 : 0 < inner b .H hWake := by rw [b1]; linarith [n .H .monWake]
  have i4 : 0 ≤ inner b .T hWake := by
    rw [b2]; linarith [n .T .monWake, n .T .monTold, n .T .tueWake]
  have i5 : 0 < inner b .H hTold := by rw [c1]; exact hpos
  have i6 : 0 ≤ inner b .T hTold := by rw [c2]; exact n .T .monTold
  rw [credAll_heads_eq_iff h0 h1 b i1 i2, credAll_heads_eq_iff h0 h1 b i3 i4,
    credAll_heads_eq_iff h0 h1 b i5 i6, a1, a2, b1, b2, c1, c2]
  constructor
  · rintro ⟨e1, e2, e3⟩; exact ⟨by linarith, by linarith, e3⟩
  · rintro ⟨e1, e2, e3⟩; exact ⟨by linarith, by linarith, e3⟩

/-- **What a double-halfer bridge gives up.** It stops, at the heads-Monday awakening and before
"it is Monday", at least the weight it gives to Tuesday's awakening. -/
theorem halting_ge_tuesday (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) :
    b.sel .T .tueWake ≤ b.sel .H .monWake := by
  have := ((doubleHalfer_iff h0 h1 hb hpos).1 hd).2.1
  linarith [hb .T .monWake]

/-- **A double halfer that never stops early is sure that it is Monday.** For a leaf-only
bridge the three credences are `θ` only if Tuesday's awakening has weight zero: Arntzenius's
option of updating to "it is now Monday". -/
theorem leafOnly_doubleHalfer (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold) (hl : b.LeafOnly (lewisExp θ) (lewisExp θ).memory)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) :
    b.sel .T .tueWake = 0 := by
  have hw : b.sel .H .monWake = 0 :=
    hl .H .monWake (show Stage.monWake ∈ ElgaLewis.stages .H by decide)
      (by rw [threads_memory]; decide)
  have := halting_ge_tuesday h0 h1 hb hpos hd
  exact le_antisymm (by linarith) (hb .T .tueWake)

/-- **The hybrid bridge.** Two programs. One follows Beauty from Sunday through Monday's
awakening until she is told that it is Monday. The other outputs the awakening at which she
has not been told the day: Tuesday's on tails, and on heads Monday's, where it stops. -/
def hybridBridge : Bridge Coin Stage :=
  ⟨fun c s =>
    match c, s with
    | .H, .monWake => 1
    | .H, .monTold => 1
    | .T, .monTold => 1
    | .T, .tueWake => 1
    | _, _ => 0⟩

theorem hybridBridge_nonneg : hybridBridge.Nonneg := by
  intro c s; cases c <;> cases s <;> simp [hybridBridge]

/-- **The hybrid model is a stream theory**: `hybridBridge` has credence `θ` in heads on
Sunday, on waking and after "it is Monday". -/
theorem hybrid_values (h0 : 0 < θ) (h1 : θ < 1) :
    credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hTold = θ :=
  (doubleHalfer_iff h0 h1 hybridBridge_nonneg (by simp [hybridBridge])).2
    ⟨rfl, by simp [hybridBridge], rfl⟩

/-- **Constraint P for the hybrid bridge**: of the weight through an awakening, the share of
the heads world is `θ` and the share of Tuesday's awakening is `(1 - θ) / 2`. -/
theorem hybrid_centred :
    rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = θ ∧
      (lewisExp θ).prior .T * hybridBridge.sel .T .tueWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = (1 - θ) / 2 := by
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := inner_values hybridBridge
  have e1 : inner hybridBridge .H hWake = 2 := by rw [b1]; simp [hybridBridge]; norm_num
  have e2 : inner hybridBridge .T hWake = 2 := by rw [b2]; simp [hybridBridge]; norm_num
  rw [rhoAll_eq, rhoAll_eq, Finset.sum_singleton, Coin.sum_eq, e1, e2, prior_heads,
    prior_tails, show θ * 2 + (1 - θ) * 2 = 2 by ring]
  constructor
  · ring
  · simp [hybridBridge]

/-- **The price.** On waking, the hybrid bridge gives probability `1/2` to being told next that
it is Monday: half of the weight at an awakening ends there. A sure-to-continue bridge gives
`1 - (1 - θ) tT / (θ hM + (1 - θ)(tM + tT))`, and `1` only by ignoring Tuesday. -/
theorem hybrid_told_prob :
    rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hTold /
      rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = 1 / 2 := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values hybridBridge
  have e1 : inner hybridBridge .H hWake = 2 := by rw [b1]; simp [hybridBridge]; norm_num
  have e2 : inner hybridBridge .T hWake = 2 := by rw [b2]; simp [hybridBridge]; norm_num
  have e3 : inner hybridBridge .H hTold = 1 := by rw [c1]; simp [hybridBridge]
  have e4 : inner hybridBridge .T hTold = 1 := by rw [c2]; simp [hybridBridge]
  rw [rhoAll_eq, rhoAll_eq, Coin.sum_eq, Coin.sum_eq, e1, e2, e3, e4, prior_heads, prior_tails,
    show θ * 2 + (1 - θ) * 2 = 2 by ring, show θ * 1 + (1 - θ) * 1 = 1 by ring]

/-- **`1/2` is the most any such bridge can give.** A double-halfer bridge that gives Tuesday's
awakening the share `(1 - θ) / 2` of Constraint P expects "it is Monday" to follow an awakening
with probability at most `1/2`. So the price paid by `hybridBridge` does not come from the
choice of that bridge. -/
theorem told_prob_le_half (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ)
    (hP : (lewisExp θ).prior .T * b.sel .T .tueWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake = (1 - θ) / 2) :
    rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold /
      rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake ≤ 1 / 2 := by
  obtain ⟨-, e2, e3⟩ := (doubleHalfer_iff h0 h1 hb hpos).1 hd
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values b
  have hW : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake =
      b.sel .H .monWake + b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, b1, b2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e2 - (1 - θ) * e3
  have hT : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold = b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, c1, c2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e3
  have hWpos : 0 < b.sel .H .monWake + b.sel .H .monTold := by linarith [hb .H .monWake]
  rw [hW, prior_tails, div_eq_iff hWpos.ne'] at hP
  have h1' : 0 < 1 - θ := by linarith
  have hTue : b.sel .T .tueWake = (b.sel .H .monWake + b.sel .H .monTold) / 2 := by
    have : (1 - θ) * (b.sel .T .tueWake - (b.sel .H .monWake + b.sel .H .monTold) / 2) = 0 := by
      linear_combination hP
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1'.ne'
    · linarith
  have hle : b.sel .T .tueWake ≤ b.sel .H .monWake := by rw [e2]; linarith [hb .T .monWake]
  rw [hT, hW, div_le_iff₀ hWpos]
  linarith

/-- The hybrid bridge is certain on Sunday of waking (unlike `ElgaLewis.forwardAddress`). -/
theorem hybrid_certain_wake :
    CertainFor (lewisExp θ) (lewisExp θ).memory hybridBridge hSun .wake := by
  have key : ∀ c s, hybridBridge.sel c s ≠ 0 →
      hWake <+: stream (lewisExp 0) (lewisExp 0).memory c s := by decide +kernel
  exact fun c s _ hne _ => key c s hne

end Stream

end SOA.Papers.Bostrom.Hybrid
