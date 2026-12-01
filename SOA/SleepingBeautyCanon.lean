import SOA.Forgetful
import SOA.Duplication

/-!
# Elga (2000) and Lewis (2001) as bridge statements

A. Elga, *Self-locating belief and the Sleeping Beauty problem*, Analysis 60 (2000) 143–147;
D. Lewis, *Sleeping Beauty: reply to Elga*, Analysis 61 (2001) 171–176. Both read in full
(`source/canon/elga2000.txt`, `source/canon/lewis2001.txt`).

## Setting

The three awakenings `H1 = (H, Mon)`, `T1 = (T, Mon)`, `T2 = (T, Tue)` of `SOA.Forgetful`.
SOA's stream semimeasure gives awakening `a` a weight `w a` (coin prior times bridge weight,
`Forgetful.censusWeights`, `Forgetful.slotWeights`). Each awakening's stream is Lewis's: she
wakes (`wake`), and on Monday she is later told that it is Monday (`monday`); Tuesday is
different (`tuesday`). So

* `P = credAfter w [wake]` is her credence on waking (Lewis's `P`, Elga's `P`);
* `P+ = credAfter w [wake, monday]` is her credence after being told it is Monday.

`P+` is a genuine SOA posterior on a longer stream, and **Lewis's agreed common ground (2)–(4)**
(update by conditioning on the centred evidence `H1 ∨ T1`) is a theorem (`credAfter_monday`,
`credAfter_wake`), not an assumption. The in-experiment credence agrees with
`Forgetful.post` under either Wednesday reading (`credAfter_wake_eq_forgetful`).

## The premises

* `Indifference w`: Elga's "highly restricted principle of indifference",
  `P(T1 | T1 ∨ T2) = P(T2 | T1 ∨ T2)`; Lewis accepts it (his (1)).
* `ElgaPremise w`: (E1) `P+(HEADS) = 1/2`.
* `LewisPremise w`: (L2) `P(HEADS) = 1/2 = P-(HEADS)`, Lewis's consequence of (L1) with (5), (6):
  the centred evidence of waking is irrelevant to the coin.

## Main results

* `elga_argument`: indifference and (E1) give `P(H1) = P(T1) = P(T2) = 1/3` (E4), hence
  `P(HEADS) = 1/3` (E5) and `P+(HEADS) = P(HEADS) + 1/6` (E6).
* `lewis_argument`: indifference and (L2) give `P(T1) = P(T2) = 1/4` (L4),
  `P+(HEADS) = 2/3` (L5, L6) and `P+(HEADS) = P(HEADS) + 1/6` (L7).
* `not_elgaPremise_and_lewisPremise`: given indifference, (E1) and (L2) cannot both hold
  (Lewis §5: "we end up with an antinomy").
* `jump_eq_sixth_iff`: given indifference, `P+(HEADS) - P(HEADS) = 1/6` holds **exactly** when
  (E1) or (L2) holds. That both sides find `1/6` is not a coincidence of the two numbers.
* Bridges (`slotWeights_premises`, `censusWeights_premises`): the slot bridge (SIA) satisfies
  indifference and (E1) and violates (L2); the census bridge (SSA) satisfies indifference and
  (L2) and violates (E1). In the stream model of `SOA.Duplication` these are
  `post_slot_heads_of_shared/_exclusive` (`1/3`, `1/2`) and
  `post_census_heads_of_shared/_exclusive` (`1/2`, `2/3`): `elga_is_slot`, `lewis_is_census`.
* `elga_lewis_disagreement`: **the point of disagreement as one theorem.** Under indifference
  the premises are jointly inconsistent; Elga's bridge (slot) violates exactly the premise Elga
  rejects, (L2), and Lewis's bridge (census) violates exactly the premise Lewis rejects, (E1).
* `mix_premises`: any mixture `a · census + c · slot` with `a, c > 0` (what `P_L` contains)
  satisfies indifference and violates **both** premises: SOA sides with neither paper.
* `lewisPlus_eq_wednesday_death`: under indifference Lewis's Monday credence `P+(HEADS)` equals
  SOA's Wednesday credence under stream death (`Forgetful.post_wednesday_death`); with census
  weights both are the "two-thirder" `2/3`.

## What is not formalised

Elga's justification of (E1) (toss the coin after the Monday awakening; credence in a future
fair toss is `1/2`) and Lewis's reply (the chance–credence principle has a proviso that fails
for centred evidence about the future) are arguments about which premise to accept; here they
appear only as the premises themselves. The weights are free: nothing here says which bridge
`P_L` weights more.
-/

namespace SOA.SleepingBeautyCanon

open SOA.Forgetful (Awakening)

/-- What Beauty observes in the experiment. -/
inductive Obs
  /-- An awakening, indistinguishable between the three. -/
  | wake
  /-- Being told "it is Monday". -/
  | monday
  /-- What she sees later on Tuesday (anything but "Monday"). -/
  | tuesday
  deriving DecidableEq

/-- Lewis's experiment: each awakening's stream. -/
def life : Awakening → List Obs
  | .hMon => [.wake, .monday]
  | .tMon => [.wake, .monday]
  | .tTue => [.wake, .tuesday]

/-- SOA weight of the streams in `S` that begin with `h`, with awakening weights `w`. -/
def rhoOn (S : Finset Awakening) (w : Awakening → ℚ) (h : List Obs) : ℚ :=
  ∑ a ∈ S, if h <+: life a then w a else 0

/-- Credence in the centred proposition `S` after the stream `h`. -/
def credAfter (w : Awakening → ℚ) (h : List Obs) (S : Finset Awakening) : ℚ :=
  rhoOn S w h / rhoOn Finset.univ w h

/-- Conditional credence `P(S | T)` after the stream `h`. -/
def condAfter (w : Awakening → ℚ) (h : List Obs) (S T : Finset Awakening) : ℚ :=
  rhoOn (S ∩ T) w h / rhoOn T w h

/-- `HEADS`, i.e. `H1`. -/
def heads : Finset Awakening := {.hMon}
/-- `TAILS = T1 ∨ T2`. -/
def tails : Finset Awakening := {.tMon, .tTue}
/-- "It is Monday": `H1 ∨ T1`. -/
def monday : Finset Awakening := {.hMon, .tMon}

/-- All three awakenings have positive weight. -/
def Positive (w : Awakening → ℚ) : Prop := ∀ a, 0 < w a

/-- Elga's restricted indifference: `P(T1 | T1 ∨ T2) = P(T2 | T1 ∨ T2)` on waking. -/
def Indifference (w : Awakening → ℚ) : Prop :=
  condAfter w [.wake] {.tMon} tails = condAfter w [.wake] {.tTue} tails

/-- Elga's premise (E1): after being told it is Monday, `P+(HEADS) = 1/2`. -/
def ElgaPremise (w : Awakening → ℚ) : Prop := credAfter w [.wake, .monday] heads = 1 / 2

/-- Lewis's (L2): on waking, `P(HEADS) = 1/2`, the Sunday credence `P-(HEADS)`. -/
def LewisPremise (w : Awakening → ℚ) : Prop := credAfter w [.wake] heads = 1 / 2

/-! ### Common ground -/

theorem rhoOn_wake (S : Finset Awakening) (w : Awakening → ℚ) :
    rhoOn S w [.wake] = ∑ a ∈ S, w a :=
  Finset.sum_congr rfl fun a _ => by cases a <;> simp [life]

theorem rhoOn_monday (S : Finset Awakening) (w : Awakening → ℚ) :
    rhoOn S w [.wake, .monday] = ∑ a ∈ S ∩ monday, w a := by
  rw [← Finset.sum_ite_mem, rhoOn]
  exact Finset.sum_congr rfl fun a _ => by cases a <;> simp [life, monday]

/-- Lewis (4): `P(S) = Σ_S w / Σ w`. -/
theorem credAfter_wake (w : Awakening → ℚ) (S : Finset Awakening) :
    credAfter w [.wake] S = (∑ a ∈ S, w a) / (w .hMon + w .tMon + w .tTue) := by
  rw [credAfter, rhoOn_wake, rhoOn_wake, Forgetful.Awakening.sum_eq]

/-- Lewis (2), (3): being told "Monday" is conditioning on the centred evidence `H1 ∨ T1`. -/
theorem credAfter_monday (w : Awakening → ℚ) (S : Finset Awakening) :
    credAfter w [.wake, .monday] S = condAfter w [.wake] S monday := by
  rw [credAfter, condAfter, rhoOn_monday, rhoOn_monday, rhoOn_wake, rhoOn_wake,
    Finset.univ_inter]

theorem credAfter_monday_heads (w : Awakening → ℚ) :
    credAfter w [.wake, .monday] heads = w .hMon / (w .hMon + w .tMon) := by
  rw [credAfter_monday, condAfter, rhoOn_wake, rhoOn_wake]
  simp [heads, monday]

theorem credAfter_wake_heads (w : Awakening → ℚ) :
    credAfter w [.wake] heads = w .hMon / (w .hMon + w .tMon + w .tTue) := by
  rw [credAfter_wake]; simp [heads]

/-- The in-experiment credence is `Forgetful.post` on an awakening, under either reading. -/
theorem credAfter_wake_eq_forgetful {α : Type} [Fintype α] [DecidableEq α]
    (r : Forgetful.Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α) (he : Kw e ≠ 0)
    (hKd : ∑ f, Kd f = 1) :
    Forgetful.post r w Kw Kd [e] = credAfter w [.wake] heads := by
  rw [Forgetful.post_awake r w Kw Kd e he hKd, credAfter_wake_heads]

/-- Indifference is `w T1 = w T2`. -/
theorem indifference_iff {w : Awakening → ℚ} (hw : Positive w) :
    Indifference w ↔ w .tMon = w .tTue := by
  have ht : w .tMon + w .tTue ≠ 0 := (add_pos (hw _) (hw _)).ne'
  simp only [Indifference, condAfter, rhoOn_wake, tails]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
    Finset.singleton_inter_of_mem, or_true, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  exact div_left_inj₀ ht

theorem elgaPremise_iff {w : Awakening → ℚ} (hw : Positive w) :
    ElgaPremise w ↔ w .hMon = w .tMon := by
  have h0 : w .hMon + w .tMon ≠ 0 := (add_pos (hw _) (hw _)).ne'
  rw [ElgaPremise, credAfter_monday_heads, div_eq_iff h0]
  constructor <;> intro h <;> linarith

theorem lewisPremise_iff {w : Awakening → ℚ} (hw : Positive w) :
    LewisPremise w ↔ w .hMon = w .tMon + w .tTue := by
  have h0 : w .hMon + w .tMon + w .tTue ≠ 0 := (add_pos (add_pos (hw _) (hw _)) (hw _)).ne'
  rw [LewisPremise, credAfter_wake_heads, div_eq_iff h0]
  constructor <;> intro h <;> linarith

/-! ### Elga's argument and Lewis's argument -/

/-- **Elga.** (E4) `P(H1) = P(T1) = P(T2) = 1/3`, (E5) `P(HEADS) = 1/3`,
(E6) `P+(HEADS) = P(HEADS) + 1/6`. -/
theorem elga_argument {w : Awakening → ℚ} (hw : Positive w) (hI : Indifference w)
    (hE : ElgaPremise w) :
    credAfter w [.wake] {.hMon} = 1 / 3 ∧ credAfter w [.wake] {.tMon} = 1 / 3 ∧
      credAfter w [.wake] {.tTue} = 1 / 3 ∧ credAfter w [.wake] heads = 1 / 3 ∧
      credAfter w [.wake, .monday] heads = credAfter w [.wake] heads + 1 / 6 := by
  have h1 := (indifference_iff hw).1 hI
  have h2 := (elgaPremise_iff hw).1 hE
  have ht := hw .tTue
  rw [credAfter_monday_heads]
  simp only [credAfter_wake, heads, Finset.sum_singleton]
  rw [h2, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Lewis.** (L4) `P(T1) = P(T2) = 1/4`, (L3) `P(H1) = 1/2`, (L6) `P+(HEADS) = 2/3`,
(L7) `P+(HEADS) = P(HEADS) + 1/6`. -/
theorem lewis_argument {w : Awakening → ℚ} (hw : Positive w) (hI : Indifference w)
    (hL : LewisPremise w) :
    credAfter w [.wake] {.hMon} = 1 / 2 ∧ credAfter w [.wake] {.tMon} = 1 / 4 ∧
      credAfter w [.wake] {.tTue} = 1 / 4 ∧ credAfter w [.wake, .monday] heads = 2 / 3 ∧
      credAfter w [.wake, .monday] heads = credAfter w [.wake] heads + 1 / 6 := by
  have h1 := (indifference_iff hw).1 hI
  have h2 := (lewisPremise_iff hw).1 hL
  have ht := hw .tTue
  rw [credAfter_monday_heads]
  simp only [credAfter_wake, heads, Finset.sum_singleton]
  rw [h2, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The antinomy** (Lewis §5): given indifference, (E1) and (L2) are inconsistent. -/
theorem not_elgaPremise_and_lewisPremise {w : Awakening → ℚ} (hw : Positive w)
    (hI : Indifference w) : ¬ (ElgaPremise w ∧ LewisPremise w) := by
  rintro ⟨hE, hL⟩
  have h1 := (indifference_iff hw).1 hI
  have h2 := (elgaPremise_iff hw).1 hE
  have h3 := (lewisPremise_iff hw).1 hL
  have := hw .tTue
  linarith

/-- **Why both sides find `1/6`.** Given indifference, `P+(HEADS) - P(HEADS) = 1/6` exactly when
(E1) or (L2) holds: with `h = w H1`, `t = w T1 = w T2`, the jump is `h t / ((h + t)(h + 2t))`,
and `6 h t = (h + t)(h + 2t)` iff `(h - t)(h - 2t) = 0`. -/
theorem jump_eq_sixth_iff {w : Awakening → ℚ} (hw : Positive w) (hI : Indifference w) :
    credAfter w [.wake, .monday] heads - credAfter w [.wake] heads = 1 / 6 ↔
      ElgaPremise w ∨ LewisPremise w := by
  have h1 := (indifference_iff hw).1 hI
  rw [elgaPremise_iff hw, lewisPremise_iff hw, credAfter_monday_heads, credAfter_wake_heads, ← h1]
  have hh := hw .hMon
  have ht := hw .tMon
  have e : w .hMon / (w .hMon + w .tMon) - w .hMon / (w .hMon + w .tMon + w .tMon) = 1 / 6 ↔
      (w .hMon - w .tMon) * (w .hMon - 2 * w .tMon) = 0 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
      (by norm_num)]
    constructor <;> intro h <;> nlinarith [h]
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero, two_mul]

/-! ### Bridges -/

theorem positive_censusWeights : Positive Forgetful.censusWeights := by
  intro a; cases a <;> norm_num [Forgetful.censusWeights, SOA.census]

theorem positive_slotWeights : Positive Forgetful.slotWeights := by
  intro a; cases a <;> norm_num [Forgetful.slotWeights, SOA.slot]

/-- **The slot bridge (SIA) is Elga's**: indifference and (E1) hold, (L2) fails. -/
theorem slotWeights_premises :
    Indifference Forgetful.slotWeights ∧ ElgaPremise Forgetful.slotWeights ∧
      ¬ LewisPremise Forgetful.slotWeights := by
  rw [indifference_iff positive_slotWeights, elgaPremise_iff positive_slotWeights,
    lewisPremise_iff positive_slotWeights]
  norm_num [Forgetful.slotWeights, SOA.slot]

/-- **The census bridge (SSA) is Lewis's**: indifference and (L2) hold, (E1) fails. -/
theorem censusWeights_premises :
    Indifference Forgetful.censusWeights ∧ LewisPremise Forgetful.censusWeights ∧
      ¬ ElgaPremise Forgetful.censusWeights := by
  rw [indifference_iff positive_censusWeights, elgaPremise_iff positive_censusWeights,
    lewisPremise_iff positive_censusWeights]
  norm_num [Forgetful.censusWeights, SOA.census]

/-- **The point of disagreement.** Under indifference (which both accept) the two premises are
jointly inconsistent; the slot bridge, which yields Elga's `1/3`, satisfies (E1) and violates
exactly (L2), the premise Elga rejects (his (E7) against Lewis's (L1)); the census bridge, which
yields Lewis's `1/2`, satisfies (L2) and violates exactly (E1), the premise Lewis rejects (his
(L6) against Elga's (E1)). -/
theorem elga_lewis_disagreement :
    (∀ w, Positive w → Indifference w → ¬ (ElgaPremise w ∧ LewisPremise w)) ∧
      (Indifference Forgetful.slotWeights ∧ ElgaPremise Forgetful.slotWeights ∧
        ¬ LewisPremise Forgetful.slotWeights ∧
        credAfter Forgetful.slotWeights [.wake] heads = 1 / 3) ∧
      (Indifference Forgetful.censusWeights ∧ LewisPremise Forgetful.censusWeights ∧
        ¬ ElgaPremise Forgetful.censusWeights ∧
        credAfter Forgetful.censusWeights [.wake, .monday] heads = 2 / 3) := by
  obtain ⟨sI, sE, sL⟩ := slotWeights_premises
  obtain ⟨cI, cL, cE⟩ := censusWeights_premises
  exact ⟨fun w hw hI => not_elgaPremise_and_lewisPremise hw hI,
    ⟨sI, sE, sL, (elga_argument positive_slotWeights sI sE).2.2.2.1⟩,
    ⟨cI, cL, cE, (lewis_argument positive_censusWeights cI cL).2.2.2.1⟩⟩

/-- The mixture `a · census + c · slot` of awakening weights. -/
def mixWeights (a c : ℚ) (w : Awakening) : ℚ :=
  a * Forgetful.censusWeights w + c * Forgetful.slotWeights w

/-- **SOA sides with neither.** A mixture with both weights positive satisfies indifference and
violates both (E1) and (L2): its `P(HEADS)` lies strictly between `1/3` and `1/2`. -/
theorem mix_premises {a c : ℚ} (ha : 0 < a) (hc : 0 < c) :
    Indifference (mixWeights a c) ∧ ¬ ElgaPremise (mixWeights a c) ∧
      ¬ LewisPremise (mixWeights a c) := by
  have hp : Positive (mixWeights a c) := fun x => by
    have := positive_censusWeights x
    have := positive_slotWeights x
    unfold mixWeights; positivity
  rw [indifference_iff hp, elgaPremise_iff hp, lewisPremise_iff hp]
  norm_num [mixWeights, Forgetful.censusWeights, Forgetful.slotWeights, SOA.census, SOA.slot]
  constructor <;> intro h <;> linarith

/-- **Lewis's Monday credence is SOA's Wednesday credence under stream death.** Telling her
"Monday" removes `T2`; on Wednesday stream death removes `T1`. Under indifference the two
agree, for every bridge. -/
theorem lewisPlus_eq_wednesday_death {α : Type} [Fintype α] [DecidableEq α]
    {w : Awakening → ℚ} (hw : Positive w) (hI : Indifference w) (Kw Kd : α → ℚ) (e f : α)
    (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    credAfter w [.wake, .monday] heads = Forgetful.post .death w Kw Kd [e, f] := by
  rw [credAfter_monday_heads, Forgetful.post_wednesday_death w Kw Kd e f he hf,
    (indifference_iff hw).1 hI]

/-! ### The same verdicts in `SOA.General` (`SOA.Duplication`, rooms `A`, `B` as days)

`Duplication.census` and `Duplication.slot` are the census and slot bridges on worlds `Coin`
with observers `Side`; reading `A` as Monday and `B` as Tuesday, a history both awakenings share
is waking, and a history only the Monday awakening can have is being told "Monday". -/

open MeasureTheory in
/-- Elga's numbers from the slot bridge: `P(HEADS) = 1/3` on waking, `1/2` after "Monday". -/
theorem elga_is_slot {H : Type*} (K : Side → H → ENNReal) {hw hm : H} {k : ENNReal}
    (hk : ∀ r, K r hw = k) (hk0 : k ≠ 0) (hkt : k ≠ ⊤) (hx : General.Exclusive K .A hm) :
    General.post Duplication.prior Duplication.slot K hw Duplication.heads = 3⁻¹ ∧
      General.post Duplication.prior Duplication.slot K hm Duplication.heads = 2⁻¹ :=
  ⟨Duplication.post_slot_heads_of_shared K hw hk hk0 hkt,
    Duplication.post_slot_heads_of_exclusive K hm hx⟩

/-- Lewis's numbers from the census bridge: `P(HEADS) = 1/2` on waking, `2/3` after "Monday". -/
theorem lewis_is_census {H : Type*} (K : Side → H → ENNReal) {hw hm : H} {k : ENNReal}
    (hk : ∀ r, K r hw = k) (hk0 : k ≠ 0) (hkt : k ≠ ⊤) (hx : General.Exclusive K .A hm) :
    General.post Duplication.prior Duplication.census K hw Duplication.heads = 2⁻¹ ∧
      General.post Duplication.prior Duplication.census K hm Duplication.heads = 2 / 3 :=
  ⟨Duplication.post_census_heads_of_shared K hw hk hk0 hkt,
    Duplication.post_census_heads_of_exclusive K hm hx⟩

/-- The hypotheses of `elga_is_slot` and `lewis_is_census` are met by `Duplication.roomLife`. -/
example : General.post Duplication.prior Duplication.census Duplication.roomLife none
      Duplication.heads = 2⁻¹ ∧
    General.post Duplication.prior Duplication.census Duplication.roomLife (some .A)
      Duplication.heads = 2 / 3 :=
  lewis_is_census Duplication.roomLife Duplication.roomLife_shared one_ne_zero ENNReal.one_ne_top
    Duplication.exclusive_roomLife_A

end SOA.SleepingBeautyCanon
