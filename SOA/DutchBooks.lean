import SOA.Decision
import SOA.SleepingBeautyCanon

/-!
# Dutch books for Sleeping Beauty: Hitchcock (2004) and Briggs (2010)

C. Hitchcock, *Beauty and the bets*, Synthese 139 (2004) 405–420; R. Briggs, *Putting a value
on Beauty*, Oxford Studies in Epistemology 3 (2010) 3–34. Both read (`source/canon/
hitchcock2004.txt`; `source/canon/briggs2010.txt` is an OCR of a scanned copy, read for parts
1–3: the Halfer and Thirder Rules, §3.2 Hitchcock's book, §3.3 the new book, §3.4–3.5 thirder
odds).

## The protocol

Hitchcock §6: the bookie sleeps with Beauty and is woken under the same protocol, so he sells a
**Sunday bet** `u₀` once and the **same awakening bet** `u₁` at every awakening: once on heads,
twice on tails. A bet is Beauty's net payoff `Coin → ℚ`. Her net result is
`u₀ H + u₁ H` on heads and `u₀ T + 2 u₁ T` on tails (`net`). On Sunday she bets at the fair
coin, accepting `u₀` iff `(u₀ H + u₀ T)/2 > 0` (Lewis's agreed (5); Hitchcock's Principal
Principle). A `DutchBook accepts u₀ u₁` is a pair she accepts with a sure loss.

Briggs (§3.2–3.5): a credence `p = P(HEADS)` on waking does not fix the betting odds.

* A **causal** decision theorist at one awakening values `u₁` at `p u₁ H + (1-p) u₁ T`
  (`cdtEV`): her acceptance does not cause the other awakening's.
* An **evidential** one counts the linked acceptance at the other awakening:
  `p u₁ H + (1-p) · 2 u₁ T` (`edtEV`).
* **Thirder odds**: accept `u₁` iff `u₁ H + 2 u₁ T > 0`, i.e. iff the prior expectation of the
  payoff summed over awakenings is positive (`Decision`'s `totalEV`).

## Main results

* `not_dutchBook_of_thirderOdds`: an agent whose awakening acceptances all have positive total
  expected value cannot be booked (Briggs §3.4, in this protocol; Hitchcock's Table III).
* `exists_dutchBook_of_accepts`: conversely, any accepted awakening bet with negative total
  expected value completes to a Dutch book.
* `exists_dutchBook_linear_iff`: an agent accepting `u₁` iff `d_H u₁ H + d_T u₁ T > 0`
  (nonnegative `d`, not both zero) can be booked **iff** `d_T ≠ 2 d_H`.
* `exists_dutchBook_cdt_iff`: a causal agent can be booked iff `p ≠ 1/3` (Hitchcock: thirding);
  `exists_dutchBook_edt_iff`: an evidential agent iff `p ≠ 1/2` (Briggs §3.3, §3.5).
* `hitchcock_book` (Briggs's bets (9), (10) with `ε = 1`) books the causal halfer;
  `briggs_book` (bets (11), (12), `ε = 1`) books the evidential thirder. Both lose `2`.
* **Correspondence with `SOA.Decision`** (`cdtEV_third`, `cdtEV_half`, `edtEV_half`,
  `postEV_slot_eq_cdtEV`, `postEV_census_eq_cdtEV`): SOA's egoist (`Decision.postEV`) is a
  causal agent with its bridge's credence. Slot egoist = causal thirder = total utilitarian
  (thirder odds); census egoist = causal halfer = average utilitarian; Briggs's evidential
  halfer = total utilitarian, *not* the census egoist. `edtEV_third_not_total_not_average`:
  the evidential thirder's odds are neither total nor average.
* **SOA's mixtures** (`soa_dutchBook_iff`): the egoistic SOA agent under the `P_L` mixture
  `a · slot + c · census` (the rule of `Decision.postEV`) can be booked **iff** `c ≠ 0`: only the
  pure slot bridge is safe. A hypothetical evidential agent with the mixture's credence can be
  booked iff `a ≠ 0` (`soa_edt_dutchBook_iff`). No mixture with both weights positive is safe
  under either decision rule (`soa_mix_dutchBook`).

## Differences from Briggs

Briggs proves immunity for all bet structures and any finite world space (via Teller's
theorem); here it is proved for Hitchcock's protocol (one Sunday bet, one repeated awakening
bet), with the converse (bookability) exact. Her assumptions that Beauty bets alike at
indistinguishable awakenings and that accepting is no evidence about the coin are built into
`edtEV` and the protocol. Halpern's book and Draper–Pust's are not formalised.
-/

namespace SOA.DutchBooks

/-- A bet: Beauty's net payoff on each outcome. -/
abbrev BetQ := Coin → ℚ

/-- Sunday acceptance: positive expectation at the fair coin. -/
def SundayAccepts (u : BetQ) : Prop := 0 < (u .H + u .T) / 2

/-- Net payoff of Hitchcock's protocol: `u₀` once, `u₁` at every awakening. -/
def net (u₀ u₁ : BetQ) : Coin → ℚ
  | .H => u₀ .H + u₁ .H
  | .T => u₀ .T + 2 * u₁ .T

/-- A Dutch book against the awakening acceptance rule `accepts`. -/
def DutchBook (accepts : BetQ → Prop) (u₀ u₁ : BetQ) : Prop :=
  SundayAccepts u₀ ∧ accepts u₁ ∧ net u₀ u₁ .H < 0 ∧ net u₀ u₁ .T < 0

/-- Thirder odds: positive expected payoff summed over awakenings (`= SOA.totalEV`). -/
def ThirderOdds (u : BetQ) : Prop := 0 < u .H + 2 * u .T

theorem thirderOdds_iff_totalEV (u : BetQ) : ThirderOdds u ↔ 0 < SOA.totalEV u := by
  rw [ThirderOdds, SOA.totalEV_eq]
  constructor <;> intro h <;> linarith

/-- **Thirder odds are immune** (Briggs §3.4; Hitchcock's Table III). -/
theorem not_dutchBook_of_thirderOdds {accepts : BetQ → Prop}
    (h : ∀ u, accepts u → ThirderOdds u) (u₀ u₁ : BetQ) : ¬ DutchBook accepts u₀ u₁ := by
  rintro ⟨h0, h1, hH, hT⟩
  have := h u₁ h1
  simp only [SundayAccepts, ThirderOdds, net] at *
  linarith

/-- **Any accepted awakening bet with negative total value completes to a Dutch book.** -/
theorem exists_dutchBook_of_accepts {accepts : BetQ → Prop} {u₁ : BetQ} (h1 : accepts u₁)
    (ht : u₁ .H + 2 * u₁ .T < 0) : ∃ u₀, DutchBook accepts u₀ u₁ := by
  set t := u₁ .H + 2 * u₁ .T
  refine ⟨fun c => match c with | .H => -u₁ .H + t / 4 | .T => -t / 2 + u₁ .H - t / 4,
    ?_, h1, ?_, ?_⟩
  · simp only [SundayAccepts]; linarith
  · simp only [net]; linarith
  · simp only [net, t]; linarith

/-- **Linear acceptance rules.** Accepting `u₁` iff `d_H u₁ H + d_T u₁ T > 0`. -/
def LinAccepts (dH dT : ℚ) (u : BetQ) : Prop := 0 < dH * u .H + dT * u .T

/-- **A linear rule can be booked iff its odds are not thirder odds**, `d_T ≠ 2 d_H`. -/
theorem exists_dutchBook_linear_iff {dH dT : ℚ} (hH : 0 ≤ dH) (hT : 0 ≤ dT) (h : 0 < dH + dT) :
    (∃ u₀ u₁, DutchBook (LinAccepts dH dT) u₀ u₁) ↔ dT ≠ 2 * dH := by
  constructor
  · rintro ⟨u₀, u₁, hb⟩ heq
    refine not_dutchBook_of_thirderOdds (fun u hu => ?_) u₀ u₁ hb
    simp only [LinAccepts, heq, ThirderOdds] at hu ⊢
    have hdH : 0 < dH := by linarith
    nlinarith
  · intro hne
    set s := 2 * dH - dT
    have hs : s ≠ 0 := fun h0 => hne (by linarith)
    have hs2 : 0 < s ^ 2 := by positivity
    have hde : 0 < dH + 2 * dT := by linarith
    set κ := s ^ 2 / (2 * (dH + 2 * dT))
    have hκ : 0 < κ := by positivity
    have hκd : κ * (dH + 2 * dT) = s ^ 2 / 2 := by
      simp only [κ]; field_simp
    let u₁ : BetQ := fun c => match c with | .H => 2 * s - κ | .T => -s - 2 * κ
    obtain ⟨u₀, hb⟩ := exists_dutchBook_of_accepts (accepts := LinAccepts dH dT) (u₁ := u₁)
      (by simp only [LinAccepts, u₁]; nlinarith) (by simp only [u₁]; linarith)
    exact ⟨u₀, u₁, hb⟩

/-! ### Causal and evidential agents -/

/-- Causal expected value at one awakening, with credence `p` in heads. -/
def cdtEV (p : ℚ) (u : BetQ) : ℚ := p * u .H + (1 - p) * u .T

/-- Evidential expected value: the acceptance at the other awakening (on tails) is linked. -/
def edtEV (p : ℚ) (u : BetQ) : ℚ := p * u .H + (1 - p) * (2 * u .T)

/-- **Causal agents can be booked iff `p ≠ 1/3`** (Hitchcock §6; Briggs §3.2, §3.5). -/
theorem exists_dutchBook_cdt_iff {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∃ u₀ u₁, DutchBook (fun u => 0 < cdtEV p u) u₀ u₁) ↔ p ≠ 1 / 3 := by
  have e := exists_dutchBook_linear_iff (dH := p) (dT := 1 - p) h0 (by linarith) (by linarith)
  rw [show (fun u => 0 < cdtEV p u) = LinAccepts p (1 - p) from rfl, e]
  constructor <;> intro h hc <;> apply h <;> linarith

/-- **Evidential agents can be booked iff `p ≠ 1/2`** (Briggs §3.3, §3.5). -/
theorem exists_dutchBook_edt_iff {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∃ u₀ u₁, DutchBook (fun u => 0 < edtEV p u) u₀ u₁) ↔ p ≠ 1 / 2 := by
  have hl : (fun u => 0 < edtEV p u) = LinAccepts p (2 * (1 - p)) := by
    funext u; simp only [edtEV, LinAccepts]; ring_nf
  rw [hl, exists_dutchBook_linear_iff h0 (by linarith) (by linarith)]
  constructor <;> intro h hc <;> apply h <;> linarith

/-- Briggs's bet (9) with `ε = 1`: Sunday, `-13` on heads, `16` on tails. -/
def hitchcockSunday : BetQ := fun c => match c with | .H => -13 | .T => 16
/-- Briggs's bet (10) with `ε = 1`: each awakening, `11` on heads, `-9` on tails. -/
def hitchcockWake : BetQ := fun c => match c with | .H => 11 | .T => -9

/-- **Hitchcock's book** against the causal halfer: she loses `2` whatever the coin. -/
theorem hitchcock_book :
    DutchBook (fun u => 0 < cdtEV (1 / 2) u) hitchcockSunday hitchcockWake ∧
      net hitchcockSunday hitchcockWake .H = -2 ∧ net hitchcockSunday hitchcockWake .T = -2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [SundayAccepts, cdtEV, net, hitchcockSunday, hitchcockWake]

/-- Briggs's bet (11) with `ε = 1`: Sunday, `17` on heads, `-14` on tails. -/
def briggsSunday : BetQ := fun c => match c with | .H => 17 | .T => -14
/-- Briggs's bet (12) with `ε = 1`: each awakening, `-19` on heads, `6` on tails. -/
def briggsWake : BetQ := fun c => match c with | .H => -19 | .T => 6

/-- **Briggs's book** against the evidential thirder: she loses `2` whatever the coin. -/
theorem briggs_book :
    DutchBook (fun u => 0 < edtEV (1 / 3) u) briggsSunday briggsWake ∧
      net briggsSunday briggsWake .H = -2 ∧ net briggsSunday briggsWake .T = -2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [SundayAccepts, edtEV, net, briggsSunday, briggsWake]

/-- The causal halfer refuses Briggs's awakening bet and the evidential thirder refuses
Hitchcock's: each book catches exactly one of the two. -/
theorem books_are_specific :
    ¬ 0 < edtEV (1 / 3) hitchcockWake ∧ ¬ 0 < cdtEV (1 / 2) briggsWake := by
  constructor <;> norm_num [edtEV, cdtEV, hitchcockWake, briggsWake]

/-! ### Briggs's correspondence and `SOA.Decision`'s -/

/-- Causal thirder: two thirds of the expected total. -/
theorem cdtEV_third (u : BetQ) : cdtEV (1 / 3) u = 2 / 3 * SOA.totalEV u := by
  rw [cdtEV, SOA.totalEV_eq]; ring

/-- Causal halfer: the expected average. -/
theorem cdtEV_half (u : BetQ) : cdtEV (1 / 2) u = SOA.averageEV u := by
  rw [cdtEV, SOA.averageEV_eq]; ring

/-- Evidential halfer: the expected total. -/
theorem edtEV_half (u : BetQ) : edtEV (1 / 2) u = SOA.totalEV u := by
  rw [edtEV, SOA.totalEV_eq]; ring

/-- The evidential thirder's odds are neither the total's nor the average's: there are bets
it accepts that each of them refuses. -/
theorem edtEV_third_not_total_not_average :
    (0 < edtEV (1 / 3) briggsWake ∧ SOA.totalEV briggsWake < 0) ∧
      (0 < edtEV (1 / 3) briggsWake ∧ SOA.averageEV briggsWake < 0) := by
  rw [SOA.totalEV_eq, SOA.averageEV_eq]
  norm_num [edtEV, briggsWake]

variable {Hist : Type}

/-- **SOA's slot egoist is a causal thirder** (`Decision.postEV_slot_of_shared`). -/
theorem postEV_slot_eq_cdtEV (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : BetQ) : SOA.postEV SOA.slot K h u = cdtEV (1 / 3) u := by
  rw [SOA.postEV_slot_of_shared K h hAB hA, cdtEV_third]

/-- **SOA's census egoist is a causal halfer** (`Decision.postEV_census_of_shared`). -/
theorem postEV_census_eq_cdtEV (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : BetQ) : SOA.postEV SOA.census K h u = cdtEV (1 / 2) u := by
  rw [SOA.postEV_census_of_shared K h hAB hA, cdtEV_half]

/-! ### SOA's mixtures -/

theorem mix_symmetric (a c : ℚ) : (SOA.mix a c SOA.slot SOA.census).Symmetric :=
  fun _ _ _ => rfl

/-- Every symmetric SOA bridge's egoist is a causal agent with the bridge's credence. -/
theorem postEV_eq_cdtEV (b : SOA.Bridge) (hs : b.Symmetric) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) (hpos : SOA.sHA b + SOA.sTA b + SOA.sTB b ≠ 0)
    (u : BetQ) : SOA.postEV b K h u = cdtEV (SOA.labelPost b) u :=
  SOA.postEV_eq_of_shared b hs K h hAB hA hpos u

/-- **Sure loss for SOA's mixtures.** The egoistic agent of the mixture `a · slot + c · census`
(`c ≥ 0`, `a + c > 0`), betting at every awakening by `Decision.postEV` with a shared
history, can be Dutch-booked iff `c ≠ 0`. -/
theorem soa_dutchBook_iff {a c : ℚ} (hc : 0 ≤ c) (hac : 0 < a + c)
    (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    (∃ u₀ u₁, DutchBook (fun u => 0 < SOA.postEV (SOA.mix a c SOA.slot SOA.census) K h u)
      u₀ u₁) ↔ c ≠ 0 := by
  have hpos : SOA.sHA (SOA.mix a c SOA.slot SOA.census) + SOA.sTA (SOA.mix a c SOA.slot SOA.census)
      + SOA.sTB (SOA.mix a c SOA.slot SOA.census) ≠ 0 := by
    simp only [SOA.sHA, SOA.sTA, SOA.sTB, SOA.mix, SOA.slot, SOA.census]
    intro h0; linarith
  have hp := SOA.labelPost_mix_slot_census a c hc hac
  have hd : 0 < 3 * a + 4 * c := by linarith
  have e : (fun u => 0 < SOA.postEV (SOA.mix a c SOA.slot SOA.census) K h u) =
      fun u => 0 < cdtEV ((a + 2 * c) / (3 * a + 4 * c)) u := by
    funext u
    rw [postEV_eq_cdtEV _ (mix_symmetric a c) K h hAB hA hpos, hp]
  rw [e, exists_dutchBook_cdt_iff (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).2 (by linarith))]
  rw [ne_eq, div_eq_iff hd.ne']
  constructor <;> intro h1 h2 <;> apply h1 <;> linarith

/-- An evidential agent with the mixture's credence can be booked iff `a ≠ 0`. -/
theorem soa_edt_dutchBook_iff {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : 0 < a + c) :
    (∃ u₀ u₁, DutchBook
      (fun u => 0 < edtEV (SOA.labelPost (SOA.mix a c SOA.slot SOA.census)) u) u₀ u₁) ↔
      a ≠ 0 := by
  have hd : 0 < 3 * a + 4 * c := by linarith
  rw [SOA.labelPost_mix_slot_census a c hc hac, exists_dutchBook_edt_iff
    (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith)), ne_eq,
    div_eq_iff hd.ne']
  constructor <;> intro h1 h2 <;> apply h1 <;> linarith

/-- **No proper mixture is safe.** With `a, c > 0`, both the egoistic (causal) SOA agent and an
evidential agent with the mixture's credence can be Dutch-booked. -/
theorem soa_mix_dutchBook {a c : ℚ} (ha : 0 < a) (hc : 0 < c) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    (∃ u₀ u₁, DutchBook (fun u => 0 < SOA.postEV (SOA.mix a c SOA.slot SOA.census) K h u)
      u₀ u₁) ∧
    (∃ u₀ u₁, DutchBook
      (fun u => 0 < edtEV (SOA.labelPost (SOA.mix a c SOA.slot SOA.census)) u) u₀ u₁) :=
  ⟨(soa_dutchBook_iff hc.le (by linarith) K h hAB hA).2 hc.ne',
    (soa_edt_dutchBook_iff ha.le hc.le (by linarith)).2 ha.ne'⟩

/-- The SOA mixture's credence is the in-experiment credence of `SleepingBeautyCanon` with the
corresponding awakening weights (census weight `c`, slot weight `a`). -/
theorem labelPost_mix_eq_credAfter {a c : ℚ} (hc : 0 ≤ c) (hac : 0 < a + c) :
    SOA.labelPost (SOA.mix a c SOA.slot SOA.census) =
      SleepingBeautyCanon.credAfter (SleepingBeautyCanon.mixWeights c a) [.wake]
        SleepingBeautyCanon.heads := by
  rw [SOA.labelPost_mix_slot_census a c hc hac, SleepingBeautyCanon.credAfter_wake_heads]
  have hd : 3 * a + 4 * c ≠ 0 := by intro h0; linarith
  have hd' : c * (1 / 2) + a * (1 / 4) + (c * (1 / 4) + a * (1 / 4)) +
      (c * (1 / 4) + a * (1 / 4)) ≠ 0 := by intro h0; linarith
  norm_num [SleepingBeautyCanon.mixWeights, Forgetful.censusWeights, Forgetful.slotWeights,
    SOA.census, SOA.slot]
  rw [div_eq_div_iff hd (by intro h0; linarith)]
  ring

/-- The non-vacuity instance for `soa_dutchBook_iff`: Beauty's waking history is shared. -/
example : ∃ u₀ u₁, DutchBook (fun u => 0 < SOA.postEV SOA.census
    (fun (_ : Side) (_ : Unit) => (1 : ℚ)) () u) u₀ u₁ :=
  (soa_dutchBook_iff (a := 0) (c := 1) zero_le_one (by norm_num)
    (fun (_ : Side) (_ : Unit) => (1 : ℚ)) () rfl one_ne_zero).2 one_ne_zero |>.elim
    fun u₀ ⟨u₁, hb⟩ => ⟨u₀, u₁, by
      have e : SOA.mix 0 1 SOA.slot SOA.census = SOA.census := by
        simp only [SOA.mix, SOA.slot, SOA.census, zero_mul, one_mul, zero_add]
      rwa [e] at hb⟩

end SOA.DutchBooks
