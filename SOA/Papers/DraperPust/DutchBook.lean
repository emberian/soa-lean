import SOA.Papers.DeSe.Instances

set_option autoImplicit false

/-!
# Draper and Pust (2008): diachronic Dutch books and Sleeping Beauty

K. Draper and J. Pust, *Diachronic Dutch Books and Sleeping Beauty*, Synthese 164 (2008)
281–287, doi:10.1007/s11229-007-9226-1 (`source/dese/draperpust2008.pdf`, the authors'
penultimate version).

## The paper

1. Hitchcock's book against the waking halfer: Sunday, `$15` for `$30` on tails; each awakening,
   `$10` for `$20` on heads.
2. Against Bradley and Leitgeb: the halfer with indifference has `P(HEADS | MON) = 2/3` and
   `P(MON) = 3/4`, so the expected utility of a waking bet is `(3/4)(10/3) + (1/4)(-10) = 0`.
3. But that is causal decision theory. For the evidential theorist "the expected utility of BET
   TODAY given MON is `(2/3)(+10) + (1/3)(-20) = 0`" and the whole is negative: "the success of
   Hitchcock's DDB requires the failure of evidential decision theory".
4. A new book: Sunday as before; on Monday afternoon, when the halfer's credence in heads is
   `2/3`, `$20` for `$30` on heads. Net `-5`, `-5`. "Our DDB can be generalized so that it
   applies to any value other than `1/3`."
5. Note 5: against a halfer who does not conditionalize on "Monday", sell at each awakening a
   bet on heads **conditional on Monday**; "at most one of the bets can be lost and so, as in
   our DDB above, accepting one bet does not provide Beauty with evidence that she accepts two
   losing bets".

## Main results

* `halfer_monday`, `causal_value`, `evidential_value`: the computations of §§2–3 for a coin of
  chance `θ` and the centred credence `θ, (1-θ)/2, (1-θ)/2`.
* `draperPust_book`: the book of §4, literally.
* `ddb_iff`: a Sunday credence `p` and a Monday-afternoon credence `q` can be booked iff
  `p ≠ q`: one bet at each time in every world, so the decision theory does not matter.
* `told_eq_iff`, `ddb_iff_not_thirder`: **"the thirder is in the unique position"**: on the
  common ground of Elga and Lewis, with the chance on Sunday, the book exists iff the waking
  credence is not `θ / (2 - θ)`.
* `conditional_causal_iff`, `conditional_evidential_iff`, `footnote5_table`: **the conditional
  bets of note 5.** Valued causally (today's bet alone) they are accepted at the odds of
  `P(HEADS | MON)`; valued evidentially (the acceptance at the other awakening counted) at the
  odds of `P(HEADS)`, because on Tuesday the acceptance is evidence of Monday's lost bet. So
  the modified book takes the causal halfer and the evidential thirder, and leaves the
  evidential halfer and the causal thirder alone: the same table as Hitchcock's book
  (`Betting.canonical_oneBody`).

## Fidelity

* **§4.** Source: "the expected utility of the second bet is zero on either evidential or causal
  decision theory" and the book "can be generalized so that it applies to any value other than
  `1/3`". Proved: `ddb_iff` for all credences, and `ddb_iff_not_thirder` under
  `ElgaLewis.CommonGround` (conditionalization on "Monday" and indifference) and the chance on
  Sunday. Those hypotheses are needed and the source uses them ("assuming as Lewis does"): the
  double halfer of `SOA.Papers.Bostrom.Hybrid` (`SOA/Papers/DeSe/Instances.lean`) has `q = p = θ` after being told and is not
  booked by §4 (`doubleHalfer_not_booked`).
* **Note 5.** Source: the reply of not updating to `2/3` "can be forestalled by modifying our
  DDB so that instead of the unconditional bet on HEADS on Monday afternoon, the bookie sells
  Beauty a conditional bet on (HEADS/MON) each morning … Each bet costs $20 and pays $30 …
  because the bets are conditional on MON, at most one of the bets can be lost and so, as in our
  DDB above, accepting one bet does not provide Beauty with evidence that she accepts two losing
  bets." The note does not say "whatever the decision theory"; "as in our DDB above" refers to
  the book whose merit (§4) is that it is "telling no matter what decision theory is endorsed".
  **Read that way the claim fails for the evidential valuation of the source's own §3**, where
  Beauty's choice at one awakening is "conclusive evidence that she will make the same choice on
  any other". With conditional bets, an acceptance on Tuesday is evidence that Monday's bet was
  accepted and lost; exactly one bet is live in each world, and its value is
  `P(HEADS) u_H + P(TAILS) u_T`. The source's own bet is then worth `-5` to the halfer
  (`footnote5_bet`) and is refused; the bets she does accept are those of the Sunday valuation
  and no book exists (`footnote5_table`). Note 5 is right that she does not get evidence of
  *two* losing bets; one is enough. The claim holds for the causal valuation. What this rests
  on: the evidential agent treats her acceptances at the two awakenings as one policy, which
  is §3's premise.
* The book of §4 is stated with `Halpern.FairBook` (fair bets, sure loss); the criteria use
  `Betting.Book` (strict acceptance), as elsewhere in the project.

## References

* K. Draper and J. Pust, as above.
* C. Hitchcock, *Beauty and the bets*, Synthese 139 (2004) 405–420 (`source/canon`).
* D. Bradley and H. Leitgeb, *When betting odds and credences come apart*, Analysis 66 (2006)
  119–127 (cited through Draper and Pust, not read).
-/

namespace SOA.Papers.DraperPust

open SOA.Problems SOA.Problems.Betting SOA.Problems.ElgaLewis

/-! ## §§2–3: is the waking bet fair? -/

section Value

/-- The value of a bet offered at every awakening, counting today's bet alone. -/
def causalValue (P : Centre → ℚ) (u : Bet) : ℚ := P .H1 * u .H + (P .T1 + P .T2) * u .T

/-- Its value when the acceptance at the other tails awakening is counted as well. -/
def evidentialValue (P : Centre → ℚ) (u : Bet) : ℚ :=
  P .H1 * u .H + (P .T1 + P .T2) * (2 * u .T)

/-- The halfer's waking credence with indifference: `θ, (1 - θ) / 2, (1 - θ) / 2`. -/
def halferP (θ : ℚ) : Centre → ℚ
  | .H1 => θ
  | .T1 => (1 - θ) / 2
  | .T2 => (1 - θ) / 2

/-- The thirder's: `θ / (2 - θ)` and twice `(1 - θ) / (2 - θ)`. -/
def thirderP (θ : ℚ) : Centre → ℚ
  | .H1 => θ / (2 - θ)
  | .T1 => (1 - θ) / (2 - θ)
  | .T2 => (1 - θ) / (2 - θ)

variable {θ : ℚ}

/-- **"The halfer … must hold that `P(HEADS/MON) = 2/3`"**, and `P(MON) = 3/4`: for chance `θ`,
`2θ / (1 + θ)` and `(1 + θ) / 2`. -/
theorem halfer_monday (h0 : 0 < θ) :
    halferP θ .H1 / (halferP θ .H1 + halferP θ .T1) = 2 * θ / (1 + θ) ∧
      halferP θ .H1 + halferP θ .T1 = (1 + θ) / 2 := by
  simp only [halferP]
  refine ⟨?_, by ring⟩
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

/-- **§2**: at the halfer's credence, Hitchcock's waking bet (win `10` on heads, lose `10` on
tails) has causal value `(3/4)(10/3) + (1/4)(-10) = 0`. -/
theorem causal_value :
    causalValue (halferP (1 / 2)) (fun c => match c with | .H => 10 | .T => -10) = 0 ∧
      (3 / 4 : ℚ) * (10 / 3) + 1 / 4 * (-10) = 0 := by
  constructor <;> norm_num [causalValue, halferP]

/-- **§3**: its evidential value is negative; given Monday it is `(2/3)(10) + (1/3)(-20) = 0`. -/
theorem evidential_value :
    evidentialValue (halferP (1 / 2)) (fun c => match c with | .H => 10 | .T => -10) = -5 ∧
      (2 / 3 : ℚ) * 10 + 1 / 3 * (-20) = 0 := by
  constructor <;> norm_num [evidentialValue, halferP]

end Value

/-! ## §4: the new book -/

section Book

/-- **The Draper–Pust book.** Sunday: `$15` for `$30` on tails. Monday afternoon, told that it
is Monday, at credence `2/3` in heads: `$20` for `$30` on heads. One bet at each time in each
world; a loss of `5` whatever the coin. -/
theorem draperPust_book :
    Halpern.FairBook Wallet.selfish (1 / 2) (2 / 3)
      (fun c => match c with | .H => -15 | .T => 15)
      (fun c => match c with | .H => 10 | .T => -20) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [utility, Wallet.selfish]

/-- **The book exists iff the two credences differ.** `p` is the Sunday credence in heads, `q`
the credence on Monday afternoon; each bet is made once in each world. -/
theorem ddb_iff {p q : ℚ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∃ u₀ u₁, Book Wallet.selfish p (1 - p) q (1 - q) u₀ u₁) ↔ p ≠ q := by
  rw [exists_book_iff (m := Wallet.selfish)
    ⟨by norm_num [Wallet.selfish], by norm_num [Wallet.selfish]⟩
    hp0.le (by linarith) hq0 (by linarith) (by linarith) (by linarith)]
  simp only [Wallet.selfish, mul_one]
  constructor
  · intro h e; apply h; rw [e]
  · intro h e; apply h; linear_combination e

variable {θ : ℚ} {R : Rule} {P : Centre → ℚ}

/-- On the common ground with the chance on Sunday, the credence after "Monday" is the Sunday
credence iff the waking credence is `θ / (2 - θ)`. -/
theorem told_eq_iff (h1 : θ < 1) (cg : CommonGround R P) :
    R {.H} hTold = θ ↔ R {.H} hWake = θ / (2 - θ) := by
  have hx := cg.pos .H1
  have hy := cg.pos .T1
  have s := cg.sum_eq_one
  rw [← cg.indifference] at s
  rw [cg.told, cg.waking, div_eq_iff (by positivity), eq_div_iff (by linarith)]
  constructor
  · intro e; linear_combination 2 * e + θ * s
  · intro e; linear_combination (1 / 2 : ℚ) * e - θ / 2 * s

/-- **"The thirder is in the unique position of having no reason to suppose that Beauty's Sunday
credence in HEADS differs from her Monday afternoon credence."** On the common ground, with the
chance on Sunday, the Draper–Pust book exists iff the waking credence is not `θ / (2 - θ)`. -/
theorem ddb_iff_not_thirder (h0 : 0 < θ) (h1 : θ < 1) (cg : CommonGround R P)
    (pp : SundayPP θ R) :
    (∃ u₀ u₁, Book Wallet.selfish (R {.H} hSun) (1 - R {.H} hSun) (R {.H} hTold)
        (1 - R {.H} hTold) u₀ u₁) ↔ R {.H} hWake ≠ θ / (2 - θ) := by
  have hx := cg.pos .H1
  have hy := cg.pos .T1
  have hq0 : 0 ≤ R {.H} hTold := by rw [cg.told]; positivity
  have hq1 : R {.H} hTold ≤ 1 := by
    rw [cg.told, div_le_one (by positivity)]; linarith
  rw [pp, ddb_iff h0 h1 hq0 hq1, ne_comm, Ne, Ne, told_eq_iff h1 cg]

/-- **The book of §4 does not reach the double halfer**: with credence `θ` on Sunday and `θ`
after "it is Monday" there is no book. -/
theorem doubleHalfer_not_booked (h0 : 0 < θ) (h1 : θ < 1) :
    ¬ ∃ u₀ u₁, Book Wallet.selfish θ (1 - θ) θ (1 - θ) u₀ u₁ := by
  rw [ddb_iff h0 h1 h0.le h1.le]; exact fun h => h rfl

end Book

/-! ## Note 5: bets on heads conditional on Monday -/

section Conditional

variable {p : ℚ} {P : Centre → ℚ}

/-- **The conditional bets, valued causally.** A bet conditional on Monday pays `u H` at `H1`,
`u T` at `T1` and nothing at `T2`; the agent accepts it iff `P(H1) u_H + P(T1) u_T > 0`. With
one live bet per world, a book with a Sunday bet at credence `p` exists iff
`P(HEADS | MON) ≠ p`. -/
theorem conditional_causal_iff (hp0 : 0 < p) (hp1 : p < 1) (hpos : ∀ c, 0 < P c) :
    (∃ u₀ u₁, Book Wallet.selfish p (1 - p) (P .H1) (P .T1) u₀ u₁) ↔
      P .H1 / (P .H1 + P .T1) ≠ p := by
  have hx := hpos .H1
  have hy := hpos .T1
  rw [exists_book_iff (m := Wallet.selfish)
    ⟨by norm_num [Wallet.selfish], by norm_num [Wallet.selfish]⟩
    hp0.le (by linarith) hx.le hy.le (by linarith) (by linarith)]
  simp only [Wallet.selfish, mul_one]
  rw [Ne, Ne, div_eq_iff (by positivity)]
  constructor
  · intro h e; apply h; linear_combination -e
  · intro h e; apply h; linear_combination -e

/-- **The conditional bets, valued evidentially.** At `T2` today's bet is void, and the
acceptance is evidence that Monday's bet was accepted and lost: the agent accepts iff
`P(H1) u_H + (P(T1) + P(T2)) u_T > 0`. A book exists iff `P(HEADS) ≠ p`. -/
theorem conditional_evidential_iff (hp0 : 0 < p) (hp1 : p < 1) (hpos : ∀ c, 0 < P c)
    (hsum : P .H1 + P .T1 + P .T2 = 1) :
    (∃ u₀ u₁, Book Wallet.selfish p (1 - p) (P .H1) (P .T1 + P .T2) u₀ u₁) ↔ P .H1 ≠ p := by
  have hx := hpos .H1
  have hy := hpos .T1
  have hz := hpos .T2
  rw [exists_book_iff (m := Wallet.selfish)
    ⟨by norm_num [Wallet.selfish], by norm_num [Wallet.selfish]⟩
    hp0.le (by linarith) hx.le (by linarith) (by linarith) (by linarith)]
  simp only [Wallet.selfish, mul_one]
  constructor
  · intro h e; apply h; linear_combination p * hsum - e
  · intro h e; apply h; linear_combination -e + p * hsum

variable {θ : ℚ}

theorem halferP_pos (h0 : 0 < θ) (h1 : θ < 1) (c : Centre) : 0 < halferP θ c := by
  cases c <;> simp only [halferP] <;> linarith

theorem thirderP_pos (h0 : 0 < θ) (h1 : θ < 1) (c : Centre) : 0 < thirderP θ c := by
  have : (0 : ℚ) < 2 - θ := by linarith
  have : (0 : ℚ) < 1 - θ := by linarith
  cases c <;> simp only [thirderP] <;> positivity

/-- **The bet of note 5 at the halfer's waking credences** `1/2, 1/4, 1/4`: `$20` for `$30` on
heads, conditional on Monday. Counting today's bet alone it is fair; counting Monday's lost bet
at the Tuesday awakening it is worth `-5`. -/
theorem footnote5_bet :
    halferP (1 / 2) .H1 * 10 + halferP (1 / 2) .T1 * (-20) = 0 ∧
      halferP (1 / 2) .H1 * 10 + (halferP (1 / 2) .T1 + halferP (1 / 2) .T2) * (-20) = -5 := by
  constructor <;> norm_num [halferP]

/-- **Note 5, the table.** With the chance on Sunday, the book of conditional bets exists
against the causal halfer and the evidential thirder, and against neither the evidential halfer
nor the causal thirder. -/
theorem footnote5_table (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ u₀ u₁, Book Wallet.selfish θ (1 - θ) (halferP θ .H1) (halferP θ .T1) u₀ u₁) ∧
      (¬ ∃ u₀ u₁, Book Wallet.selfish θ (1 - θ) (halferP θ .H1)
        (halferP θ .T1 + halferP θ .T2) u₀ u₁) ∧
      (¬ ∃ u₀ u₁, Book Wallet.selfish θ (1 - θ) (thirderP θ .H1) (thirderP θ .T1) u₀ u₁) ∧
      ∃ u₀ u₁, Book Wallet.selfish θ (1 - θ) (thirderP θ .H1)
        (thirderP θ .T1 + thirderP θ .T2) u₀ u₁ := by
  have h2 : (0 : ℚ) < 2 - θ := by linarith
  have sH : halferP θ .H1 + halferP θ .T1 + halferP θ .T2 = 1 := by simp only [halferP]; ring
  have sT : thirderP θ .H1 + thirderP θ .T1 + thirderP θ .T2 = 1 := by
    simp only [thirderP]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conditional_causal_iff h0 h1 (halferP_pos h0 h1), (halfer_monday h0).1, Ne,
      div_eq_iff (by linarith)]
    intro h; nlinarith
  · rw [conditional_evidential_iff h0 h1 (halferP_pos h0 h1) sH]
    exact fun h => h rfl
  · rw [conditional_causal_iff h0 h1 (thirderP_pos h0 h1)]
    simp only [thirderP]
    rw [not_not, ← add_div, div_div_div_cancel_right₀ h2.ne', div_eq_iff (by linarith)]
    ring
  · rw [conditional_evidential_iff h0 h1 (thirderP_pos h0 h1) sT]
    simp only [thirderP]
    rw [Ne, div_eq_iff h2.ne']
    intro h; nlinarith

end Conditional

end SOA.Papers.DraperPust
