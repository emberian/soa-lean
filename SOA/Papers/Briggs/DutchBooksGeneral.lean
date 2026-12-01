import Mathlib

/-!
# Dutch books at thirder odds for any finite world space

Dutch books beyond Hitchcock's two-world protocol (`SOA.Problems.Betting`), following
R. Briggs, *Putting a value on Beauty* (2010), §3.4–3.5. Briggs proves immunity at thirder odds
and exhibits specific books;
the exact characterisation `exists_dutchBook_iff` (its `⇐` direction in particular) is this
file's addition.

## Setting

* finitely many uncentred worlds `W` with a prior `cr` (nonnegative, positive total). `cr` must
  be the agent's **actual Sunday credence**: Sunday bets are priced by it, and the thirder value
  is computed from it. The results say nothing about a credence `cr` the agent does not hold on
  Sunday. Fed the slot theory's Sunday credence `1/3` in heads, an agent who keeps `1/3` at
  awakenings is bookable (`bookable_of_sunday_third`); the immune causal awakening credence is
  then `1/5` (`thirderRule_sunday_third`);
* information states `S` an awakening can be in; `n w s` is the number of awakenings in world `w`
  in state `s` (subjectively indistinguishable centres);
* a book (`Book`): finitely many Sunday bets, and finitely many awakening bets, each tied to a
  state `s` and offered at **every** awakening in state `s` (Hitchcock's and Briggs's
  individuation of bets). Different states may get different bets; a state may get several.
* the net payoff `Book.net` is **one agent's wallet**, summed over all her awakenings. That is
  right for Hitchcock's and Briggs's single Beauty; it is not a model of many distinct observers
  (an SOA population or an incubator) each with their own wallet, and nothing here is claimed
  about those.
* Sunday bets are accepted at positive prior expectation; awakening bets by an arbitrary rule
  `accepts s u`. A Dutch book (`IsDutchBook`) is a book she accepts that loses in every world.

## Main results

* `exists_dutchBook_iff`: **a Dutch book exists iff she accepts, in some state `s`, a bet `u`
  with negative thirder value** `Σ_w cr w · n w s · u w`. The `⇒` direction is immunity at
  thirder odds (Briggs §3.4, `not_isDutchBook_of_thirderOdds`); the `⇐` direction (every such
  accepted bet completes to a book with one Sunday bet) is this file's addition, not Briggs's.
* `not_isDutchBook_cdt_thirderRule`: a causal agent with Thirder-Rule credences
  `cr w · n w s / Σ` is immune; `not_isDutchBook_edt_halferRule`: an evidential agent with
  Halfer-Rule credences (prior conditioned on the worlds containing state `s`), whose decision
  counts the `n w s` linked acceptances, is immune (Briggs §3.5).
* `lewis_told_monday_bookable`: an instance with two states. After being told "Monday" there is
  one centre per world, thirder odds are the prior's, and Lewis's `P+(HEADS) = 2/3` is bookable
  (the result Briggs §2.1 attributes to Draper and Pust 2008).

The proof needs no separate diachronic theorem: the prior expectation of the net payoff is the
sum of the Sunday expectations and the thirder values of the awakening bets
(`sum_cr_mul_net`), which is the content of Teller's argument in this setting.

## Where this stops

The characterisation is in terms of the accepted bets and is exact. Translating it into "the
credence must be the Thirder Rule's" (causal) or "the Halfer Rule's" (evidential) needs a
Farkas-type lemma (a linear acceptance rule `d · u > 0` lies inside `{e · u ≥ 0}` only if `d` is
a nonnegative multiple of `e`); that converse is proved only for two worlds and one state
(`SOA.Problems.Betting.exists_book_iff`). Bets whose acceptance is evidence about the
world, and bets that differ between indistinguishable awakenings, are outside the setting, as
in Briggs.
-/

namespace SOA.DutchBooksGeneral

variable {W S : Type*} [Fintype W]

/-- Prior expectation of a bet. -/
def priorEV (cr : W → ℚ) (u : W → ℚ) : ℚ := ∑ w, cr w * u w

/-- Thirder value of a bet offered at every awakening in state `s`. -/
def thirderValue (cr : W → ℚ) (n : W → S → ℕ) (s : S) (u : W → ℚ) : ℚ :=
  ∑ w, cr w * n w s * u w

/-- A book: `a` Sunday bets and `b` awakening bets, the `k`-th offered in state `st k`. -/
structure Book (W S : Type*) (a b : ℕ) where
  /-- Sunday bets. -/
  sun : Fin a → W → ℚ
  /-- The state in which each awakening bet is offered. -/
  st : Fin b → S
  /-- Awakening bets. -/
  wake : Fin b → W → ℚ

/-- Net payoff in world `w`: each awakening bet is paid once per awakening in its state. -/
def Book.net {a b : ℕ} (n : W → S → ℕ) (B : Book W S a b) (w : W) : ℚ :=
  ∑ i, B.sun i w + ∑ k, (n w (B.st k) : ℚ) * B.wake k w

/-- A Dutch book against the awakening acceptance rule `accepts`. -/
def IsDutchBook {a b : ℕ} (cr : W → ℚ) (n : W → S → ℕ) (accepts : S → (W → ℚ) → Prop)
    (B : Book W S a b) : Prop :=
  (∀ i, 0 < priorEV cr (B.sun i)) ∧ (∀ k, accepts (B.st k) (B.wake k)) ∧ ∀ w, B.net n w < 0

/-- The prior expectation of the net payoff splits into Sunday expectations and thirder
values. -/
theorem sum_cr_mul_net {a b : ℕ} (cr : W → ℚ) (n : W → S → ℕ) (B : Book W S a b) :
    ∑ w, cr w * B.net n w =
      ∑ i, priorEV cr (B.sun i) + ∑ k, thirderValue cr n (B.st k) (B.wake k) := by
  simp only [Book.net, mul_add, Finset.mul_sum, Finset.sum_add_distrib, priorEV, thirderValue]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w k => cr w * (↑(n w (B.st k)) * B.wake k w))]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Dutch books are exactly accepted bets of negative thirder value.** A Dutch book exists iff
some accepted awakening bet has negative thirder value. The `⇒` direction is Briggs's immunity
at thirder odds (§3.4); the `⇐` direction is this file's addition. `cr` is the agent's actual
Sunday credence and `Book.net` one agent's wallet (see the module docstring). -/
theorem exists_dutchBook_iff (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w) (hpos : 0 < ∑ w, cr w)
    (n : W → S → ℕ) (accepts : S → (W → ℚ) → Prop) :
    (∃ a b, ∃ B : Book W S a b, IsDutchBook cr n accepts B) ↔
      ∃ s u, accepts s u ∧ thirderValue cr n s u < 0 := by
  constructor
  · rintro ⟨a, b, B, hsun, hwake, hloss⟩
    by_contra hno
    push Not at hno
    have hge : 0 ≤ ∑ w, cr w * B.net n w := by
      rw [sum_cr_mul_net]
      exact add_nonneg (Finset.sum_nonneg fun i _ => (hsun i).le)
        (Finset.sum_nonneg fun k _ => hno _ _ (hwake k))
    obtain ⟨w₀, -, hw₀⟩ := Finset.exists_lt_of_sum_lt
      (by simpa using hpos : ∑ _w : W, (0 : ℚ) < ∑ w, cr w)
    have hlt : ∑ w, cr w * B.net n w < ∑ _w : W, (0 : ℚ) :=
      Finset.sum_lt_sum (fun w _ => mul_nonpos_of_nonneg_of_nonpos (hcr w) (hloss w).le)
        ⟨w₀, Finset.mem_univ _, mul_neg_of_pos_of_neg hw₀ (hloss w₀)⟩
    simp only [Finset.sum_const_zero] at hlt
    linarith
  · rintro ⟨s, u, hacc, ht⟩
    set Z := ∑ w, cr w
    set c := thirderValue cr n s u / (2 * Z)
    have hc : c < 0 := div_neg_of_neg_of_pos ht (by linarith)
    refine ⟨1, 1, ⟨fun _ w => -(n w s : ℚ) * u w + c, fun _ => s, fun _ => u⟩, ?_, ?_, ?_⟩
    · intro _
      have : priorEV cr (fun w => -(n w s : ℚ) * u w + c) = -thirderValue cr n s u + c * Z := by
        simp only [priorEV, thirderValue, mul_add, Finset.sum_add_distrib, Z, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      have : c * Z = thirderValue cr n s u / 2 := by
        simp only [c]; field_simp
      linarith
    · intro _; exact hacc
    · intro w
      simp only [Book.net, Finset.univ_unique, Finset.sum_singleton]
      linarith

/-- **Thirder odds are immune**: accepting only bets with nonnegative thirder value. -/
theorem not_isDutchBook_of_thirderOdds (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {accepts : S → (W → ℚ) → Prop}
    (h : ∀ s u, accepts s u → 0 ≤ thirderValue cr n s u) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n accepts B := fun hB =>
  let ⟨_, _, hacc, hlt⟩ := (exists_dutchBook_iff cr hcr hpos n accepts).1 ⟨a, b, B, hB⟩
  (h _ _ hacc).not_gt hlt

/-- A causal agent: accept iff the credence-weighted payoff at this awakening is positive. -/
def CdtAccepts (q : S → W → ℚ) (s : S) (u : W → ℚ) : Prop := 0 < ∑ w, q s w * u w

/-- An evidential agent: the payoff is collected at all `n w s` linked awakenings. -/
def EdtAccepts (q : S → W → ℚ) (n : W → S → ℕ) (s : S) (u : W → ℚ) : Prop :=
  0 < ∑ w, q s w * n w s * u w

/-- Thirder-Rule credence in world `w` at an awakening in state `s`. -/
def thirderRule (cr : W → ℚ) (n : W → S → ℕ) (s : S) (w : W) : ℚ :=
  cr w * n w s / ∑ w', cr w' * n w' s

/-- Halfer-Rule credence: the prior conditioned on the worlds containing state `s`. -/
def halferRule (cr : W → ℚ) (n : W → S → ℕ) (s : S) (w : W) : ℚ :=
  (if n w s = 0 then 0 else cr w) / ∑ w', (if n w' s = 0 then 0 else cr w')

/-- **Causal + Thirder Rule is immune** (Briggs §3.5). -/
theorem not_isDutchBook_cdt_thirderRule (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n (CdtAccepts (thirderRule cr n)) B := by
  refine not_isDutchBook_of_thirderOdds cr hcr hpos n (fun s u hu => ?_) B
  have hZ : 0 ≤ ∑ w', cr w' * n w' s := Finset.sum_nonneg fun w _ =>
    mul_nonneg (hcr w) (Nat.cast_nonneg _)
  have e : ∑ w, thirderRule cr n s w * u w = thirderValue cr n s u / ∑ w', cr w' * n w' s := by
    simp only [thirderRule, thirderValue, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hu' := hu
  rw [CdtAccepts, e] at hu'
  rcases hZ.eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hu'; exact absurd hu' (lt_irrefl 0)
  · exact ((div_pos_iff_of_pos_right h0).1 hu').le

/-- **Evidential + Halfer Rule is immune** (Briggs §3.5). -/
theorem not_isDutchBook_edt_halferRule (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n (EdtAccepts (halferRule cr n) n) B := by
  refine not_isDutchBook_of_thirderOdds cr hcr hpos n (fun s u hu => ?_) B
  set Z := ∑ w', (if n w' s = 0 then 0 else cr w')
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun w _ => by split_ifs <;> simp [hcr w]
  have e : ∑ w, halferRule cr n s w * n w s * u w = thirderValue cr n s u / Z := by
    simp only [halferRule, thirderValue, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : n w s = 0
    · simp [hw]
    · simp only [hw, ite_false]; ring
  have hu' := hu
  rw [EdtAccepts, e] at hu'
  rcases hZ.eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hu'; exact absurd hu' (lt_irrefl 0)
  · exact ((div_pos_iff_of_pos_right h0).1 hu').le

/-! ### Instance: Lewis after being told "Monday" -/

/-- Two states: an unlabelled awakening, and the moment after being told "Monday". -/
inductive SBState
  | awake
  | toldMonday

/-- Awakenings: heads one, tails two; "told Monday" happens once in either world. Worlds:
`true` = heads. -/
def sbN : Bool → SBState → ℕ
  | true, .awake => 1
  | false, .awake => 2
  | _, .toldMonday => 1

/-- Lewis's causal credences: `1/2` on waking, `2/3` after "Monday". -/
def lewisQ : SBState → Bool → ℚ
  | .awake, w => bif w then 1 / 2 else 1 / 2
  | .toldMonday, w => bif w then 2 / 3 else 1 / 3

/-- **Lewis's `P+(HEADS) = 2/3` is Dutch-bookable** (with a fair-coin prior). -/
theorem lewis_told_monday_bookable :
    ∃ a b, ∃ B : Book Bool SBState a b,
      IsDutchBook (fun _ => (1 : ℚ) / 2) sbN (CdtAccepts lewisQ) B := by
  refine (exists_dutchBook_iff _ (fun _ => by norm_num) (by norm_num) sbN _).2
    ⟨.toldMonday, fun w => bif w then 1 else -3 / 2, ?_, ?_⟩ <;>
    norm_num [CdtAccepts, thirderValue, lewisQ, sbN]

/-! ### `cr` is the Sunday credence

Examples from the Fable audit (2026-11-30): the theorems take the Sunday credence as the
parameter `cr`, so a theory whose Sunday credence is not the fair prior is judged against its own
Sunday credence. -/

/-- One information state; heads (`true`) has one awakening, tails two. -/
def sbN1 : Bool → Unit → ℕ := fun w _ => if w then 1 else 2

/-- The Sunday credence `1/3` in heads (as the slot stream theory assigns). -/
def sundayThird : Bool → ℚ := fun w => if w then 1 / 3 else 2 / 3

/-- **Keeping the Sunday credence `1/3` at awakenings is bookable**: an agent with Sunday
credence `1/3` in heads who keeps it (causally) at her awakenings accepts a bet of negative
thirder value. -/
theorem bookable_of_sunday_third :
    ∃ a b, ∃ B : Book Bool Unit a b,
      IsDutchBook sundayThird sbN1 (CdtAccepts fun _ => sundayThird) B := by
  refine (exists_dutchBook_iff _ (fun w => by unfold sundayThird; split_ifs <;> norm_num)
    (by norm_num [sundayThird]) sbN1 _).2 ⟨(), fun w => if w then 3 else -1, ?_, ?_⟩ <;>
    norm_num [CdtAccepts, thirderValue, sbN1, sundayThird]

/-- With Sunday credence `1/3`, the immune causal awakening credence in heads is `1/5`. -/
theorem thirderRule_sunday_third : thirderRule sundayThird sbN1 () true = 1 / 5 := by
  norm_num [thirderRule, sbN1, sundayThird]

end SOA.DutchBooksGeneral
