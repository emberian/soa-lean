import SOA.Problems.Duplication
import SOA.Problems.Forgetful
import SOA.Problems.BeautySailor
import SOA.DutchBooks

/-!
# Dutch books with a consistent Sunday and one wallet per person

`SOA/DutchBooks.lean` proves the bookability criterion for Hitchcock's protocol with every
agent pricing the Sunday bet at `1/2` and all the money in one wallet. Here the Sunday credence
is the agent's own and the wallet is a parameter.

## The protocol

A bet is a payoff `Coin → ℚ`. The bookie sells one bet `u₀` on Sunday and one bet `u₁` at every
awakening (Hitchcock 2004, §6). A `Wallet` says how often each payoff reaches the utility the
agent cares about when the coin lands tails:

* `Wallet.oneBody` (forgetful Beauty): the Sunday bet once, the awakening bet twice. The `2` is
  the number of awakenings on her body's thread (`oneBody_waking`).
* `Wallet.selfish` (duplication, each copy for herself; also the mean over the copies, whose
  payoffs are equal): once and once (`selfish_waking`).
* `Wallet.total` (duplication, the sum over the copies): twice and twice.

The Sunday multiplier cancels in every criterion, so only two cases exist: the awakening bet
reaches the utility once on tails (`selfish`) or twice (`oneBody`, `total`).

An `Agent` has a Sunday credence, an awakening credence and a decision rule. Every agent
accepts a bet iff its expected utility is positive. A `causal` agent values the awakening bet
as one payoff; an `evidential` one counts every linked acceptance her utility receives
(Briggs 2010, §3). A book (`Book`) is a pair of accepted bets after which **her own utility**
is negative whatever the coin.

## Main results

* `exists_book_iff`: for linear acceptance rules `(a₀, b₀)` on Sunday and `(a₁, b₁)` at
  awakenings, a book exists iff `a₀ b₁ m₀ ≠ a₁ b₀ m₁`. `book_of_ne` gives it explicitly.
* `bookable_evidential_iff`: **an evidential agent can be booked iff her awakening credence
  differs from her Sunday credence**, in every wallet.
* `bookable_causal_iff`: **a causal agent can be booked iff `q (1 - p) ≠ p (1 - q) m₁`**: her
  Sunday odds are not `m₁` times her awakening odds. How the Sunday bet is inherited (`m₀`)
  never matters.
* Steady agents (`p = q`, `Agent.Steady`): `not_bookable_evidential_of_steady`: never bookable
  with linked decisions; `bookable_causal_of_steady_iff`: with causal decisions, bookable iff
  the wallet is paid a number of times other than once. **A stream theory is steady when its
  bridge is sure to wake** (`forgetfulAgent_steady`, `duplicationAgent_steady`: the agents
  built with `cred`), not in general.
* `forgetful_table`, `duplication_table`: the verdicts for sure-to-wake bridges.
* `forwardAgent_eq_thirder`, `forwardAgent_oneBody`: **the forward slot bridge**
  (`Forgetful.forwardAddress`: halt at the empty slot) is Elga's `thirder`: `1/2` on Sunday,
  `1/3` on waking. In one wallet it is safe with causal decisions and booked with evidential
  ones, like every thirder (`canonical_oneBody`).
* Hitchcock's and Briggs's literal books are `hitchcock_book`, `briggs_book`; the book against
  the backward slot bridge's own Sunday price is `address_book`.
* `not_book_without_sunday`: one accepted bet is never a sure loss, and the incubator has no
  stage before the fork (`incubator_no_shared_stage`), so an incubator observer cannot be
  booked by this protocol at all.

## Against the toy

* `DutchBooks.soa_dutchBook_iff` ("only the pure slot bridge is safe for the causal egoist") is
  right for the forward slot bridge (`forwardAgent_oneBody`) and wrong for the backward one,
  which prices Sunday at `1/3` (`address_causal_bookable`). Census-weighted sure-to-wake
  bridges are steady: booked causally in one wallet, never booked evidentially.
* `toy_book_iff` identifies the toy's `DutchBook` with `Book` at Sunday credence `1/2` in
  `Wallet.oneBody`; the toy's criterion `exists_dutchBook_linear_iff` is that case of
  `exists_book_iff`.

References: C. Hitchcock, *Beauty and the bets*, Synthese 139 (2004); R. Briggs, *Putting a
value on Beauty*, Oxford Studies in Epistemology 3 (2010); S. Armstrong, *Anthropic decision
theory*, arXiv:1110.6437 (the selfish / total / average utilities).
-/

open Finset

namespace SOA.Problems.Betting

/-- A bet: the payoff on each outcome of the coin. -/
abbrev Bet := Coin → ℚ

/-- How often the utility the agent cares about is paid on tails: the Sunday bet `sunday` times,
the awakening bet `waking` times. On heads each is paid once. -/
structure Wallet where
  /-- Units of the Sunday bet's tails payoff that reach the utility. -/
  sunday : ℚ
  /-- Units of the awakening bet's tails payoff that reach the utility. -/
  waking : ℚ

namespace Wallet

/-- Forgetful Beauty: one person, who pays the awakening bet at both awakenings. -/
def oneBody : Wallet := ⟨1, 2⟩
/-- A copy who counts only her own money: she inherits Sunday's bet and bets once. The mean
over the copies is the same wallet, their payoffs being equal. -/
def selfish : Wallet := ⟨1, 1⟩
/-- The sum over the copies: both inherit Sunday's bet and both bet. -/
def total : Wallet := ⟨2, 2⟩

/-- A wallet that is paid a positive number of times. -/
def Pos (m : Wallet) : Prop := 0 < m.sunday ∧ 0 < m.waking

end Wallet

/-- A consistency check on the constant: the `2` of `oneBody` is the number of awakenings on
forgetful Beauty's body thread. -/
theorem oneBody_waking : (Wallet.oneBody.waking : ℚ) =
    occurrences Forgetful.forgetful Forgetful.forgetful.body .T .wed Forgetful.hWake := by
  rw [Forgetful.occurrences_body_wake.2]; rfl

/-- The `1` of `selfish` is the number of awakenings on a copy's body thread. -/
theorem selfish_waking (r : Side) : (Wallet.selfish.waking : ℚ) =
    occurrences Duplication.dup Duplication.dup.body .T (.tue r) Duplication.hMon := by
  have : occurrences Duplication.dup Duplication.dup.body .T (.tue r) Duplication.hMon = 1 := by
    cases r <;> decide
  rw [this]; rfl

/-- The agent's utility after accepting `u₀` on Sunday and `u₁` at every awakening. -/
def utility (m : Wallet) (u₀ u₁ : Bet) : Coin → ℚ
  | .H => u₀ .H + u₁ .H
  | .T => m.sunday * u₀ .T + m.waking * u₁ .T

/-- A linear acceptance rule: accept `u` iff `dH * u H + dT * u T > 0`. -/
def Accepts (dH dT : ℚ) (u : Bet) : Prop := 0 < dH * u .H + dT * u .T

/-- A book against the acceptance rules `(a₀, b₀)` (Sunday) and `(a₁, b₁)` (awakenings): both
bets are accepted and the agent's utility is negative whatever the coin. -/
def Book (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) (u₀ u₁ : Bet) : Prop :=
  Accepts a₀ b₀ u₀ ∧ Accepts a₁ b₁ u₁ ∧ utility m u₀ u₁ .H < 0 ∧ utility m u₀ u₁ .T < 0

/-! ### The criterion -/

/-- Parallel rules cannot be booked. -/
theorem not_book_of_eq {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁)
    (he : a₀ * b₁ * m.sunday = a₁ * b₀ * m.waking) (u₀ u₁ : Bet) :
    ¬ Book m a₀ b₀ a₁ b₁ u₀ u₁ := by
  rintro ⟨h0, h1, hH, hT⟩
  obtain ⟨hm₀, hm₁⟩ := hm
  simp only [Accepts, utility] at h0 h1 hH hT
  rcases hb₀.eq_or_lt with hb₀' | hb₀'
  · -- `b₀ = 0`, so `b₁ = 0`: both rules look at heads only
    have ha₀' : 0 < a₀ := by linarith
    have hb₁' : b₁ = 0 := by
      have : a₀ * m.sunday * b₁ = 0 := by rw [← hb₀'] at he; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_pos ha₀' hm₀).ne'
      · exact h
    have ha₁' : 0 < a₁ := by linarith
    rw [← hb₀', zero_mul, add_zero] at h0
    rw [hb₁', zero_mul, add_zero] at h1
    have hx₀ : 0 < u₀ .H := by
      by_contra hc
      exact absurd h0 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha₀ (not_lt.1 hc)))
    have hx₁ : 0 < u₁ .H := by
      by_contra hc
      exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha₁ (not_lt.1 hc)))
    linarith
  · rcases hb₁.eq_or_lt with hb₁' | hb₁'
    · have ha₁' : 0 < a₁ := by linarith
      have : a₁ * m.waking * b₀ = 0 := by rw [← hb₁'] at he; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_pos ha₁' hm₁).ne'
      · exact absurd h hb₀'.ne'
    · have e : b₁ * m.sunday * (a₀ * u₀ .H + b₀ * u₀ .T) +
          b₀ * m.waking * (a₁ * u₁ .H + b₁ * u₁ .T) =
          a₀ * b₁ * m.sunday * (u₀ .H + u₁ .H) +
            b₀ * b₁ * (m.sunday * u₀ .T + m.waking * u₁ .T) := by
        linear_combination (-u₁ .H) * he
      have l1 : 0 < b₁ * m.sunday * (a₀ * u₀ .H + b₀ * u₀ .T) :=
        mul_pos (mul_pos hb₁' hm₀) h0
      have l2 : 0 < b₀ * m.waking * (a₁ * u₁ .H + b₁ * u₁ .T) :=
        mul_pos (mul_pos hb₀' hm₁) h1
      have r1 : a₀ * b₁ * m.sunday * (u₀ .H + u₁ .H) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hH.le
      have r2 : b₀ * b₁ * (m.sunday * u₀ .T + m.waking * u₁ .T) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hb₀' hb₁') hT
      linarith

/-- The Sunday bet of the explicit book against non-parallel rules. -/
def bookSunday (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) : Bet
  | .H => (b₁ * m.sunday + (a₁ * m.waking + b₁ + m.waking) * b₀) /
      (a₀ * b₁ * m.sunday - a₁ * b₀ * m.waking)
  | .T => -((a₁ * m.waking + b₁ + m.waking) * a₀ + a₁ * m.waking) /
      (a₀ * b₁ * m.sunday - a₁ * b₀ * m.waking)

/-- The awakening bet of the explicit book: whatever makes the utility `-1` on both outcomes. -/
def bookWaking (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) : Bet
  | .H => -1 - bookSunday m a₀ b₀ a₁ b₁ .H
  | .T => (-1 - m.sunday * bookSunday m a₀ b₀ a₁ b₁ .T) / m.waking

/-- **The explicit book.** Against non-parallel rules, `bookSunday` and `bookWaking` are each
accepted with expected value `1` and leave the utility at `-1` whatever the coin. -/
theorem book_of_ne {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ}
    (hne : a₀ * b₁ * m.sunday ≠ a₁ * b₀ * m.waking) :
    Book m a₀ b₀ a₁ b₁ (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) ∧
      utility m (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) = fun _ => -1 := by
  obtain ⟨hm₀, hm₁⟩ := hm
  have hD : a₀ * b₁ * m.sunday - a₁ * b₀ * m.waking ≠ 0 := sub_ne_zero.2 hne
  have hw : m.waking ≠ 0 := hm₁.ne'
  have key : ∀ x y N₁ N₂ D : ℚ, x * (N₁ / D) + y * (N₂ / D) = (x * N₁ + y * N₂) / D := by
    intros; ring
  have e0 : a₀ * bookSunday m a₀ b₀ a₁ b₁ .H + b₀ * bookSunday m a₀ b₀ a₁ b₁ .T = 1 := by
    simp only [bookSunday]
    rw [key, div_eq_one_iff_eq hD]
    ring
  have e0' : a₁ * m.waking * bookSunday m a₀ b₀ a₁ b₁ .H +
      b₁ * m.sunday * bookSunday m a₀ b₀ a₁ b₁ .T = -(a₁ * m.waking + b₁ + m.waking) := by
    simp only [bookSunday]
    rw [key, div_eq_iff hD]
    ring
  have e1 : a₁ * bookWaking m a₀ b₀ a₁ b₁ .H + b₁ * bookWaking m a₀ b₀ a₁ b₁ .T = 1 := by
    simp only [bookWaking]
    rw [← mul_div_assoc, ← eq_sub_iff_add_eq', div_eq_iff hw]
    linear_combination (-1) * e0'
  have eH : utility m (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) .H = -1 := by
    simp only [utility, bookWaking]; ring
  have eT : utility m (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) .T = -1 := by
    simp only [utility, bookWaking]
    rw [mul_div_cancel₀ _ hw]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Accepts, e0]; norm_num
  · rw [Accepts, e1]; norm_num
  · rw [eH]; norm_num
  · rw [eT]; norm_num
  · funext c; cases c <;> assumption

/-- **The bookability criterion.** Sunday rule `(a₀, b₀)`, awakening rule `(a₁, b₁)`, wallet
`m`: a book exists iff the rules, read in the wallet's currency, are not parallel. -/
theorem exists_book_iff {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ} (ha₀ : 0 ≤ a₀)
    (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) :
    (∃ u₀ u₁, Book m a₀ b₀ a₁ b₁ u₀ u₁) ↔ a₀ * b₁ * m.sunday ≠ a₁ * b₀ * m.waking :=
  ⟨fun ⟨u₀, u₁, hb⟩ he => not_book_of_eq hm ha₀ hb₀ ha₁ hb₁ h₀ h₁ he u₀ u₁ hb,
    fun hne => ⟨_, _, (book_of_ne hm hne).1⟩⟩

/-- **No Sunday, no book.** A single accepted bet is not a sure loss, in any wallet. -/
theorem not_book_without_sunday {dH dT w : ℚ} (hH : 0 ≤ dH) (hT : 0 ≤ dT) (hw : 0 < w)
    (u : Bet) : ¬ (Accepts dH dT u ∧ u .H < 0 ∧ w * u .T < 0) := by
  rintro ⟨h, h1, h2⟩
  have h3 : u .T < 0 := by
    by_contra h3
    exact absurd h2 (not_lt.2 (mul_nonneg hw.le (not_lt.1 h3)))
  have : dH * u .H ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH h1.le
  have : dT * u .T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT h3.le
  rw [Accepts] at h
  linarith

/-- The incubator has no stage before the fork: on tails the two observers' chains share no
stage, so there is nobody for a Sunday bet to be sold to. Compare
`Duplication.sun_mem_chain`. -/
theorem incubator_no_shared_stage (o : BeautySailor.Stage → BeautySailor.Obs)
    (s : BeautySailor.Stage) :
    ¬ (s ∈ ((BeautySailor.beauty o).body .tails).chain (.late .A) ∧
      s ∈ ((BeautySailor.beauty o).body .tails).chain (.late .B)) := by
  change ¬ (s ∈ BeautySailor.lineage.chain (.late .A) ∧ s ∈ BeautySailor.lineage.chain (.late .B))
  revert s; decide

/-! ### Agents -/

/-- How the awakening bet is valued. -/
inductive Decision
  /-- Causal: this acceptance brings one payoff. -/
  | causal
  /-- Evidential: the acceptances at the other awakenings are linked and counted. -/
  | evidential
  deriving DecidableEq

/-- An agent: a Sunday credence in heads, an awakening credence in heads, a decision rule. -/
structure Agent where
  /-- Credence in heads on Sunday. -/
  sunday : ℚ
  /-- Credence in heads at an awakening. -/
  waking : ℚ
  /-- How the awakening bet is valued. -/
  rule : Decision

namespace Agent

/-- Both credences are probabilities. -/
def Proper (G : Agent) : Prop := 0 ≤ G.sunday ∧ G.sunday ≤ 1 ∧ 0 ≤ G.waking ∧ G.waking ≤ 1

/-- The awakening credence is the Sunday credence, as for a stream theory whose bridge is sure
to wake. -/
def Steady (G : Agent) : Prop := G.waking = G.sunday

/-- The weight the awakening rule puts on the tails payoff. -/
def wakingTails (m : Wallet) (G : Agent) : ℚ :=
  match G.rule with
  | .causal => 1 - G.waking
  | .evidential => (1 - G.waking) * m.waking

/-- The agent can be booked in wallet `m`: Sunday bets are valued at expected utility, the
awakening bet by the decision rule. -/
def Bookable (m : Wallet) (G : Agent) : Prop :=
  ∃ u₀ u₁, Book m G.sunday ((1 - G.sunday) * m.sunday) G.waking (G.wakingTails m) u₀ u₁

theorem bookable_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper) :
    G.Bookable m ↔ G.sunday * G.wakingTails m * m.sunday ≠
      G.waking * ((1 - G.sunday) * m.sunday) * m.waking := by
  obtain ⟨hm₀, hm₁⟩ := hm
  obtain ⟨h1, h2, h3, h4⟩ := hG
  have hw : 0 ≤ G.wakingTails m := by
    unfold wakingTails; split
    · linarith
    · exact mul_nonneg (by linarith) hm₁.le
  have hw' : 0 < G.waking + G.wakingTails m := by
    unfold wakingTails; split
    · linarith
    · rcases h3.eq_or_lt with h | h
      · rw [← h]; simpa using hm₁
      · have := mul_nonneg (by linarith : 0 ≤ 1 - G.waking) hm₁.le; linarith
  have hs' : 0 < G.sunday + (1 - G.sunday) * m.sunday := by
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simpa using hm₀
    · have := mul_nonneg (by linarith : 0 ≤ 1 - G.sunday) hm₀.le; linarith
  exact exists_book_iff ⟨hm₀, hm₁⟩ h1 (mul_nonneg (by linarith) hm₀.le) h3 hw hs' hw'

/-- **Evidential agents: booked iff the awakening credence is not the Sunday credence**, in
every wallet. -/
theorem bookable_evidential_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .evidential) : G.Bookable m ↔ G.waking ≠ G.sunday := by
  rw [bookable_iff hm hG]
  have hpos : 0 < m.sunday * m.waking := mul_pos hm.1 hm.2
  simp only [wakingTails, hr]
  constructor
  · intro h he; apply h; rw [he]; ring
  · intro h he; apply h
    have : (G.sunday - G.waking) * (m.sunday * m.waking) = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hpos.ne'

/-- **Causal agents: booked iff the Sunday odds are not `m₁` times the awakening odds.** -/
theorem bookable_causal_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .causal) :
    G.Bookable m ↔ G.sunday * (1 - G.waking) ≠ G.waking * (1 - G.sunday) * m.waking := by
  rw [bookable_iff hm hG]
  simp only [wakingTails, hr]
  constructor
  · intro h he; apply h; linear_combination m.sunday * he
  · intro h he; apply h
    have : (G.sunday * (1 - G.waking) - G.waking * (1 - G.sunday) * m.waking) * m.sunday = 0 := by
      linear_combination he
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hm.1.ne'

/-- **A steady agent with linked decisions cannot be booked**, whatever the wallet. -/
theorem not_bookable_evidential_of_steady {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .evidential) (hs : G.Steady) : ¬ G.Bookable m := by
  rw [bookable_evidential_iff hm hG hr]; exact fun h => h hs

/-- **A steady agent with causal decisions is booked iff its wallet is not paid exactly
once.** -/
theorem bookable_causal_of_steady_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .causal) (hs : G.Steady) (h0 : 0 < G.sunday) (h1 : G.sunday < 1) :
    G.Bookable m ↔ m.waking ≠ 1 := by
  rw [bookable_causal_iff hm hG hr, hs]
  have hpos : 0 < G.sunday * (1 - G.sunday) := mul_pos h0 (by linarith)
  constructor
  · intro h he; apply h; rw [he]; ring
  · intro h he; apply h
    have : G.sunday * (1 - G.sunday) * (1 - m.waking) = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hpos.ne'
    · linarith

/-- With one wallet per copy, no steady causal agent is booked. -/
theorem not_bookable_causal_selfish_of_steady {G : Agent} (hG : G.Proper) (hr : G.rule = .causal)
    (hs : G.Steady) : ¬ G.Bookable Wallet.selfish := by
  rw [bookable_causal_iff ⟨by norm_num [Wallet.selfish], by norm_num [Wallet.selfish]⟩ hG hr, hs]
  simp [Wallet.selfish]

end Agent

/-! ### Agents from bridges -/

/-- The agent of a sure-to-wake bridge on forgetful Beauty's memory threads (`cred` reads the
bridge on threads only). -/
def forgetfulAgent (b : Bridge Coin Forgetful.Stage) (r : Decision) : Agent :=
  ⟨cred Forgetful.forgetful Forgetful.forgetful.memory b {.H} Forgetful.hSun,
    cred Forgetful.forgetful Forgetful.forgetful.memory b {.H} Forgetful.hWake, r⟩

/-- The agent of a sure-to-wake bridge on the duplication problem. -/
def duplicationAgent (b : Bridge Coin Duplication.Stage) (r : Decision) : Agent :=
  ⟨cred Duplication.dup Duplication.dup.memory b {.H} Duplication.hSun,
    cred Duplication.dup Duplication.dup.memory b {.H} Duplication.hMon, r⟩

theorem forgetfulAgent_steady (b : Bridge Coin Forgetful.Stage) (r : Decision) :
    (forgetfulAgent b r).Steady := Forgetful.cred_wake_eq_cred_sun b _

theorem duplicationAgent_steady (b : Bridge Coin Duplication.Stage) (r : Decision) :
    (duplicationAgent b r).Steady := Duplication.cred_mon_eq_cred_sun b _

theorem forgetfulAgent_proper {b : Bridge Coin Forgetful.Stage}
    (hb : b.PosOn Forgetful.forgetful Forgetful.forgetful.memory) (r : Decision) :
    (forgetfulAgent b r).Proper ∧ 0 < (forgetfulAgent b r).sunday ∧
      (forgetfulAgent b r).sunday < 1 := by
  obtain ⟨h1, h2, h3⟩ := (Forgetful.posOn_memory_iff b).1 hb
  have hs : (forgetfulAgent b r).sunday =
      Forgetful.hW b / (Forgetful.hW b + Forgetful.tW b + Forgetful.tM b) := Forgetful.cred_sun b
  have hw : (forgetfulAgent b r).waking = (forgetfulAgent b r).sunday :=
    forgetfulAgent_steady b r
  have hd : 0 < Forgetful.hW b + Forgetful.tW b + Forgetful.tM b := by linarith
  have l0 : 0 < (forgetfulAgent b r).sunday := by rw [hs]; exact div_pos h1 hd
  have l1 : (forgetfulAgent b r).sunday < 1 := by rw [hs, div_lt_one hd]; linarith
  exact ⟨⟨l0.le, l1.le, hw ▸ l0.le, hw ▸ l1.le⟩, l0, l1⟩

theorem duplicationAgent_proper {b : Bridge Coin Duplication.Stage}
    (hb : b.PosOn Duplication.dup Duplication.dup.memory) (r : Decision) :
    (duplicationAgent b r).Proper ∧ 0 < (duplicationAgent b r).sunday ∧
      (duplicationAgent b r).sunday < 1 := by
  obtain ⟨h1, h2, h3⟩ := (Duplication.posOn_iff b).1 hb
  have hs : (duplicationAgent b r).sunday =
      Duplication.hA b / (Duplication.hA b + Duplication.tA b + Duplication.tB b) :=
    Duplication.cred_sun b
  have hw : (duplicationAgent b r).waking = (duplicationAgent b r).sunday :=
    duplicationAgent_steady b r
  have hd : 0 < Duplication.hA b + Duplication.tA b + Duplication.tB b := by linarith
  have l0 : 0 < (duplicationAgent b r).sunday := by rw [hs]; exact div_pos h1 hd
  have l1 : (duplicationAgent b r).sunday < 1 := by rw [hs, div_lt_one hd]; linarith
  exact ⟨⟨l0.le, l1.le, hw ▸ l0.le, hw ▸ l1.le⟩, l0, l1⟩

/-- **Forgetful Beauty, every sure-to-wake bridge with positive weights.** With linked decisions she cannot
be booked. With causal decisions she can: she is one person and pays twice on tails. -/
theorem forgetful_table {b : Bridge Coin Forgetful.Stage}
    (hb : b.PosOn Forgetful.forgetful Forgetful.forgetful.memory) :
    ¬ (forgetfulAgent b .evidential).Bookable Wallet.oneBody ∧
      (forgetfulAgent b .causal).Bookable Wallet.oneBody := by
  have hm : Wallet.oneBody.Pos := ⟨by norm_num [Wallet.oneBody], by norm_num [Wallet.oneBody]⟩
  refine ⟨Agent.not_bookable_evidential_of_steady hm (forgetfulAgent_proper hb _).1 rfl
    (forgetfulAgent_steady b _), ?_⟩
  obtain ⟨hp, h0, h1⟩ := forgetfulAgent_proper hb .causal
  rw [Agent.bookable_causal_of_steady_iff hm hp rfl (forgetfulAgent_steady b _) h0 h1]
  norm_num [Wallet.oneBody]

/-- **Duplication, every sure-to-wake bridge with positive weights.** With linked decisions
no wallet can be booked. With causal decisions a copy counting her own money cannot be booked,
and the sum over the copies can. -/
theorem duplication_table {b : Bridge Coin Duplication.Stage}
    (hb : b.PosOn Duplication.dup Duplication.dup.memory) :
    (∀ m : Wallet, m.Pos → ¬ (duplicationAgent b .evidential).Bookable m) ∧
      ¬ (duplicationAgent b .causal).Bookable Wallet.selfish ∧
      (duplicationAgent b .causal).Bookable Wallet.total := by
  obtain ⟨hp, h0, h1⟩ := duplicationAgent_proper hb .causal
  refine ⟨fun m hm => Agent.not_bookable_evidential_of_steady hm
    (duplicationAgent_proper hb _).1 rfl (duplicationAgent_steady b _),
    Agent.not_bookable_causal_selfish_of_steady hp rfl (duplicationAgent_steady b _), ?_⟩
  rw [Agent.bookable_causal_of_steady_iff ⟨by norm_num [Wallet.total], by norm_num [Wallet.total]⟩
    hp rfl (duplicationAgent_steady b _) h0 h1]
  norm_num [Wallet.total]

/-- The tables are not vacuous: the census bridges have positive weights. -/
example :
    ¬ (forgetfulAgent (census Forgetful.forgetful Forgetful.forgetful.memory) .evidential).Bookable
        Wallet.oneBody ∧
      (forgetfulAgent (census Forgetful.forgetful Forgetful.forgetful.memory) .causal).Bookable
        Wallet.oneBody :=
  forgetful_table Forgetful.census_memory_calibrated.1

example :
    ¬ (duplicationAgent (census Duplication.dup Duplication.dup.memory) .causal).Bookable
        Wallet.selfish ∧
      (duplicationAgent (census Duplication.dup Duplication.dup.memory) .causal).Bookable
        Wallet.total :=
  ⟨(duplication_table Duplication.census_calibrated.1).2.1,
    (duplication_table Duplication.census_calibrated.1).2.2⟩

/-! ### The canonical agents -/

/-- Lewis's halfer: `1/2` on Sunday and on waking. It is the agent of every calibrated bridge
(`Forgetful.cred_wake_of_calibrated`). -/
def halfer (r : Decision) : Agent := ⟨1 / 2, 1 / 2, r⟩

/-- Elga's thirder: `1/2` on Sunday, `1/3` on waking. No sure-to-wake bridge has these
credences; the forward slot bridge does (`forwardAgent_eq_thirder`), and so does SIA over
stages (`Forgetful.credC_body_count_of_calibrated`). -/
def thirder (r : Decision) : Agent := ⟨1 / 2, 1 / 3, r⟩

theorem forgetfulAgent_eq_halfer {b : Bridge Coin Forgetful.Stage} (hc : Forgetful.Calibrated b)
    (r : Decision) : forgetfulAgent b r = halfer r := by
  simp only [forgetfulAgent, halfer, Agent.mk.injEq, and_true]
  exact ⟨hc, Forgetful.cred_wake_of_calibrated hc⟩

/-- **The four canonical verdicts in one wallet** (Hitchcock 2004; Briggs 2010): the causal
thirder and the evidential halfer are safe, the causal halfer and the evidential thirder are
booked. -/
theorem canonical_oneBody :
    ¬ (thirder .causal).Bookable Wallet.oneBody ∧
      (thirder .evidential).Bookable Wallet.oneBody ∧
      (halfer .causal).Bookable Wallet.oneBody ∧
      ¬ (halfer .evidential).Bookable Wallet.oneBody := by
  have hm : Wallet.oneBody.Pos := ⟨by norm_num [Wallet.oneBody], by norm_num [Wallet.oneBody]⟩
  have ht : ∀ r, (thirder r).Proper := fun r => by norm_num [Agent.Proper, thirder]
  have hh : ∀ r, (halfer r).Proper := fun r => by norm_num [Agent.Proper, halfer]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Agent.bookable_causal_iff hm (ht _) rfl]; norm_num [thirder, Wallet.oneBody]
  · rw [Agent.bookable_evidential_iff hm (ht _) rfl]; norm_num [thirder]
  · rw [Agent.bookable_causal_iff hm (hh _) rfl]; norm_num [halfer, Wallet.oneBody]
  · rw [Agent.bookable_evidential_iff hm (hh _) rfl]; norm_num [halfer]

/-- **With one wallet per copy the causal verdicts swap**: the causal halfer is safe and the
causal thirder is booked. -/
theorem canonical_selfish :
    (thirder .causal).Bookable Wallet.selfish ∧ ¬ (halfer .causal).Bookable Wallet.selfish := by
  have hm : Wallet.selfish.Pos := ⟨by norm_num [Wallet.selfish], by norm_num [Wallet.selfish]⟩
  constructor
  · rw [Agent.bookable_causal_iff hm (by norm_num [Agent.Proper, thirder]) rfl]
    norm_num [thirder, Wallet.selfish]
  · rw [Agent.bookable_causal_iff hm (by norm_num [Agent.Proper, halfer]) rfl]
    norm_num [halfer, Wallet.selfish]

/-! ### The literal books -/

/-- **Hitchcock's book** (Briggs's bets (9), (10), `ε = 1`) against the causal halfer in one
wallet: she loses `2` whatever the coin. -/
theorem hitchcock_book :
    Book Wallet.oneBody (1 / 2) (1 / 2) (1 / 2) (1 / 2) SOA.DutchBooks.hitchcockSunday
        SOA.DutchBooks.hitchcockWake ∧
      utility Wallet.oneBody SOA.DutchBooks.hitchcockSunday SOA.DutchBooks.hitchcockWake =
        fun _ => -2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | (funext c; cases c <;>
        norm_num [utility, Wallet.oneBody, SOA.DutchBooks.hitchcockSunday,
          SOA.DutchBooks.hitchcockWake])
    | norm_num [Accepts, utility, Wallet.oneBody, SOA.DutchBooks.hitchcockSunday,
        SOA.DutchBooks.hitchcockWake]

/-- **Briggs's book** (bets (11), (12), `ε = 1`) against the evidential thirder in one wallet. -/
theorem briggs_book :
    Book Wallet.oneBody (1 / 2) (1 / 2) (1 / 3) (2 / 3 * 2) SOA.DutchBooks.briggsSunday
        SOA.DutchBooks.briggsWake ∧
      utility Wallet.oneBody SOA.DutchBooks.briggsSunday SOA.DutchBooks.briggsWake =
        fun _ => -2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | (funext c; cases c <;>
        norm_num [utility, Wallet.oneBody, SOA.DutchBooks.briggsSunday,
          SOA.DutchBooks.briggsWake])
    | norm_num [Accepts, utility, Wallet.oneBody, SOA.DutchBooks.briggsSunday,
        SOA.DutchBooks.briggsWake]

/-- The backward slot bridge on forgetful Beauty (sure to wake, weight one per stream): `1/3`
on Sunday and on waking. -/
theorem forgetfulAgent_address (r : Decision) :
    forgetfulAgent address r = ⟨1 / 3, 1 / 3, r⟩ := by
  have h : cred Forgetful.forgetful Forgetful.forgetful.memory address {.H} Forgetful.hSun
      = 1 / 3 := by rw [Forgetful.cred_sun]; norm_num [address]
  simp only [forgetfulAgent, Agent.mk.injEq, and_true, Forgetful.cred_wake_eq_cred_sun]
  exact ⟨h, h⟩

/-- **A book against the backward slot bridge at its own prices**: Sunday `-6` on heads and `7/2` on
tails, each awakening `5` on heads and `-2` on tails. She accepts both at credence `1/3` and
loses `1` on heads and `1/2` on tails. -/
theorem address_book :
    Book Wallet.oneBody (1 / 3) (2 / 3) (1 / 3) (2 / 3)
      (fun c => match c with | .H => -6 | .T => 7 / 2)
      (fun c => match c with | .H => 5 | .T => -2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Accepts, utility, Wallet.oneBody]

/-- **The backward slot bridge is not safe.** The toy's verdict that the causal slot agent
cannot be booked is about an agent who buys the Sunday bet at `1/2`: that is the forward slot
bridge (`forwardAgent_oneBody`). -/
theorem address_causal_bookable : (forgetfulAgent address .causal).Bookable Wallet.oneBody := by
  rw [forgetfulAgent_address]
  refine ⟨fun c => match c with | .H => -6 | .T => 7 / 2,
    fun c => match c with | .H => 5 | .T => -2, ?_⟩
  change Book Wallet.oneBody (1 / 3) ((1 - 1 / 3) * 1) (1 / 3) (1 - 1 / 3) _ _
  rw [show ((1 : ℚ) - 1 / 3) * 1 = 2 / 3 by norm_num, show (1 : ℚ) - 1 / 3 = 2 / 3 by norm_num]
  exact address_book

/-! ### The forward slot bridge is the thirder -/

/-- The agent of the forward slot bridge on forgetful Beauty (`credAll`: the bridge may
halt). -/
def forwardAgent (r : Decision) : Agent :=
  ⟨credAll Forgetful.forgetful Forgetful.forgetful.memory Forgetful.forwardAddress {.H}
      Forgetful.hSun,
    credAll Forgetful.forgetful Forgetful.forgetful.memory Forgetful.forwardAddress {.H}
      Forgetful.hWake, r⟩

/-- **The forward slot bridge is Elga's thirder.** -/
theorem forwardAgent_eq_thirder (r : Decision) : forwardAgent r = thirder r := by
  simp only [forwardAgent, thirder, Agent.mk.injEq, and_true]
  exact ⟨Forgetful.credAll_forwardAddress.1, Forgetful.credAll_forwardAddress.2.1⟩

/-- **The forward slot bridge in one wallet**: safe with causal decisions, booked with
evidential ones. -/
theorem forwardAgent_oneBody :
    ¬ (forwardAgent .causal).Bookable Wallet.oneBody ∧
      (forwardAgent .evidential).Bookable Wallet.oneBody := by
  rw [forwardAgent_eq_thirder, forwardAgent_eq_thirder]
  exact ⟨canonical_oneBody.1, canonical_oneBody.2.1⟩

/-! ### The toy protocol is one case -/

/-- The toy's Dutch book is a `Book` in one wallet against an agent who prices Sunday's bet at
`1/2` whatever her awakening rule. -/
theorem toy_book_iff (dH dT : ℚ) (u₀ u₁ : Bet) :
    SOA.DutchBooks.DutchBook (SOA.DutchBooks.LinAccepts dH dT) u₀ u₁ ↔
      Book Wallet.oneBody (1 / 2) (1 / 2) dH dT u₀ u₁ := by
  simp only [SOA.DutchBooks.DutchBook, SOA.DutchBooks.SundayAccepts, SOA.DutchBooks.LinAccepts,
    SOA.DutchBooks.net, Book, Accepts, utility, Wallet.oneBody, one_mul]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨by linarith, h1, h2, h3⟩

/-- The thirder is not steady, so it is not the agent of any sure-to-wake bridge. -/
theorem thirder_not_steady (r : Decision) : ¬ (thirder r).Steady := by
  norm_num [Agent.Steady, thirder]

end SOA.Problems.Betting
