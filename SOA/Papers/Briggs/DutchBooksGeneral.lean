import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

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
* `forall_pos_imp_nonneg_iff`: **homogeneous Farkas halfspace lemma** over any linearly ordered
  field (`{u | d · u > 0} ⊆ {u | e · u ≥ 0}` with `d ≠ 0` iff `e = c • d` for some `c ≥ 0`).
* `no_dutchBook_linear_iff_thirder`: **exact causal converse** for any finite world space `W` and
  state space `S`: a normalised linear causal acceptance rule is Dutch-book immune iff it equals
  Briggs's Thirder Rule on every reachable state (`0 < ∑ w, cr w * n w s`).
* `no_dutchBook_evidential_iff_halfer`: **exact evidential converse**: a normalised evidential
  acceptance rule concentrated on compatible worlds (`n w s = 0 → q s w = 0`) is Dutch-book
  immune iff it equals Briggs's Halfer Rule on every reachable state.
* `lewis_told_monday_bookable`: an instance with two states. After being told "Monday" there is
  one centre per world, thirder odds are the prior's, and Lewis's `P+(HEADS) = 2/3` is bookable
  (the result Briggs §2.1 attributes to Draper and Pust 2008).

The proof needs no separate diachronic theorem: the prior expectation of the net payoff is the
sum of the Sunday expectations and the thirder values of the awakening bets
(`sum_cr_mul_net`), which is the content of Teller's argument in this setting.

## Scope and boundaries

The characterisation is exact both at the level of accepted bets (`exists_dutchBook_iff`) and at
the level of normalised credences (`no_dutchBook_linear_iff_thirder`,
`no_dutchBook_evidential_iff_halfer`, generalising the two-world, one-state converse of
`SOA.Problems.Betting.exists_book_iff`). In the evidential case, conditioning out impossible
worlds (`n w s = 0 → q s w = 0`) is sharp: an evidential agent who places all credence on a world
with `n w s = 0` evaluates every awakening bet at `0`, accepts nothing, and is vacuously immune
(`edt_impossible_world_immune_ne_halfer`). Bets whose acceptance is evidence about the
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

Examples on Sunday-credence dependence: the theorems take the Sunday credence as the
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

/-! ### Farkas halfspace converse and exact credence characterisations -/

section FarkasConverse

/-- **Homogeneous Farkas halfspace lemma** over any linearly ordered field (compare
`SOA.Papers.Armstrong.exists_pos_orthogonal_iff` for Stiemke's theorem over `ℝ`): when `d ≠ 0`,
the open halfspace `{u | 0 < ∑ w, d w * u w}` is contained in the closed halfspace
`{u | 0 ≤ ∑ w, e w * u w}` iff `e` is a nonnegative scalar multiple of `d`. -/
theorem forall_pos_imp_nonneg_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d e : W → F} (hd : ∃ w, d w ≠ 0) :
    (∀ u : W → F, 0 < ∑ w, d w * u w → 0 ≤ ∑ w, e w * u w) ↔
      ∃ c : F, 0 ≤ c ∧ e = c • d := by
  classical
  constructor
  · intro h
    obtain ⟨w₀, hw₀⟩ := hd
    let u₀ : W → F := fun w => if w = w₀ then (if 0 < d w₀ then 1 else -1) else 0
    have hδ : ∑ w, d w * u₀ w = |d w₀| := by
      have : ∑ w, d w * u₀ w = d w₀ * (if 0 < d w₀ then 1 else -1) := by
        simp [u₀]
      rw [this]
      rcases lt_or_gt_of_ne hw₀ with hneg | hpos
      · simp [hneg.not_gt, abs_of_neg hneg]
      · simp [hpos, abs_of_pos hpos]
    set δ := ∑ w, d w * u₀ w
    set η := ∑ w, e w * u₀ w
    have hδ_pos : 0 < δ := hδ ▸ abs_pos.2 hw₀
    have hη_nonneg : 0 ≤ η := h u₀ hδ_pos
    -- First show `ker (d · -) ⊆ ker (e · -)`.
    have hker : ∀ v : W → F, ∑ w, d w * v w = 0 → ∑ w, e w * v w = 0 := by
      intro v hv
      by_contra hβ
      set β := ∑ w, e w * v w
      set t : F := -(η + 1) / β
      let u : W → F := fun w => t * v w + u₀ w
      have hdu : ∑ w, d w * u w = δ := by
        calc ∑ w, d w * (t * v w + u₀ w)
            = t * (∑ w, d w * v w) + ∑ w, d w * u₀ w := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = δ := by rw [hv, mul_zero, zero_add]
      have heu : ∑ w, e w * u w = -1 := by
        calc ∑ w, e w * (t * v w + u₀ w)
            = t * β + η := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, β, η]
                congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = -(η + 1) + η := by rw [div_mul_cancel₀ _ hβ]
          _ = -1 := by ring
      have h0le := h u (hdu ▸ hδ_pos)
      rw [heu] at h0le
      linarith
    -- Project every standard basis vector into `ker (d · -)` along `u₀`.
    refine ⟨η / δ, div_nonneg hη_nonneg hδ_pos.le, funext fun w₁ => ?_⟩
    let v : W → F := fun w => (if w = w₁ then 1 else 0) - (d w₁ / δ) * u₀ w
    have hdv : ∑ w, d w * v w = 0 := by
      calc ∑ w, d w * v w
          = (∑ w, if w = w₁ then d w else 0) - (d w₁ / δ) * δ := by
              simp only [v, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, δ]
              congr 1
              · exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
              · exact Finset.sum_congr rfl fun w _ => by ring
        _ = d w₁ - d w₁ := by simp [div_mul_cancel₀ _ hδ_pos.ne']
        _ = 0 := sub_self _
    have hev := hker v hdv
    have hev_eq : ∑ w, e w * v w = e w₁ - (d w₁ / δ) * η := by
      calc ∑ w, e w * v w
          = (∑ w, if w = w₁ then e w else 0) - (d w₁ / δ) * η := by
              simp only [v, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, η]
              congr 1
              · exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
              · exact Finset.sum_congr rfl fun w _ => by ring
        _ = e w₁ - (d w₁ / δ) * η := by simp
    rw [hev_eq, sub_eq_zero] at hev
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hev]
    ring
  · rintro ⟨c, hc, rfl⟩ u hu
    have : ∑ w, (c • d) w * u w = c * ∑ w, d w * u w := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact mul_nonneg hc hu.le

/-- Symmetric positive-multiple form when both `d ≠ 0` and `e ≠ 0`:
`(∀ u, 0 < d · u → 0 ≤ e · u) ↔ ∃ c > 0, d = c • e`. -/
theorem forall_pos_imp_nonneg_iff_pos_smul {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {d e : W → F} (hd : ∃ w, d w ≠ 0) (he : ∃ w, e w ≠ 0) :
    (∀ u : W → F, 0 < ∑ w, d w * u w → 0 ≤ ∑ w, e w * u w) ↔
      ∃ c : F, 0 < c ∧ d = c • e := by
  rw [forall_pos_imp_nonneg_iff hd]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨w₀, hw₀⟩ := he
    have hc0 : c ≠ 0 := fun h0 => hw₀ (by simp [h0])
    have hc_pos : 0 < c := lt_of_le_of_ne hc hc0.symm
    exact ⟨c⁻¹, inv_pos.2 hc_pos, by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c⁻¹, inv_nonneg.2 hc.le, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- **Exact general causal Dutch-book converse (`[Fintype W]`, arbitrary `S`).** For any
normalised credence function `q : S → W → ℚ` (`∀ s, ∑ w, q s w = 1`), the causal agent
`CdtAccepts q` is Dutch-book immune iff on every reachable state `s`
(`0 < ∑ w, cr w * n w s`), `q s` equals Briggs's Thirder Rule `thirderRule cr n s`. -/
theorem no_dutchBook_linear_iff_thirder (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) (q : S → W → ℚ)
    (hq : ∀ s, ∑ w, q s w = 1) :
    (¬ ∃ a b, ∃ B : Book W S a b, IsDutchBook cr n (CdtAccepts q) B) ↔
      ∀ s, 0 < ∑ w, cr w * n w s → q s = thirderRule cr n s := by
  rw [exists_dutchBook_iff cr hcr hpos n (CdtAccepts q)]
  push Not
  constructor
  · intro himm s hs
    have hqs_ne : ∃ w, q s w ≠ 0 := by
      by_contra hall
      push Not at hall
      have := hq s
      simp [hall] at this
    have hstep : ∀ u : W → ℚ, 0 < ∑ w, q s w * u w → 0 ≤ ∑ w, (cr w * n w s) * u w :=
      fun u hu => himm s u hu
    obtain ⟨c, -, hc_eq⟩ := (forall_pos_imp_nonneg_iff hqs_ne).1 hstep
    have hsum_c : ∑ w, cr w * (n w s : ℚ) = c := by
      have := congrArg (fun f : W → ℚ => ∑ w, f w) hc_eq
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq s] using this
    rw [← hsum_c] at hc_eq
    funext w
    have hw := congrFun hc_eq w
    simp only [Pi.smul_apply, smul_eq_mul] at hw
    rw [thirderRule, hw, mul_comm, mul_div_cancel_right₀ _ hs.ne']
  · intro hth s u hu
    have hZ_nonneg : 0 ≤ ∑ w, cr w * (n w s : ℚ) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hcr w) (Nat.cast_nonneg _)
    rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
    · have hall0 : ∀ w ∈ Finset.univ, cr w * (n w s : ℚ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
          mul_nonneg (hcr w) (Nat.cast_nonneg _)).1 hZ0.symm
      have htv0 : thirderValue cr n s u = 0 := by
        unfold thirderValue
        exact Finset.sum_eq_zero fun w hw => by rw [hall0 w hw, zero_mul]
      rw [htv0]
    · rw [CdtAccepts, hth s hZpos] at hu
      have e : ∑ w, thirderRule cr n s w * u w =
          thirderValue cr n s u / ∑ w', cr w' * n w' s := by
        simp only [thirderRule, thirderValue, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e] at hu
      exact ((div_pos_iff_of_pos_right hZpos).1 hu).le

/-- Reachability of state `s` in terms of awakening counts vs indicator mass. -/
theorem sum_cr_mul_nat_pos_iff (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w) (n : W → S → ℕ) (s : S) :
    (0 < ∑ w, cr w * (n w s : ℚ)) ↔ 0 < ∑ w, (if n w s = 0 then (0 : ℚ) else cr w) := by
  have h1 : ∀ w, 0 ≤ cr w * (n w s : ℚ) := fun w => mul_nonneg (hcr w) (Nat.cast_nonneg _)
  have h2 : ∀ w, 0 ≤ (if n w s = 0 then (0 : ℚ) else cr w) := fun w => by
    split_ifs <;> simp [hcr w]
  constructor
  · intro hp
    obtain ⟨w, -, hw⟩ := Finset.exists_lt_of_sum_lt (by simpa using hp : ∑ _w : W, (0 : ℚ) < _)
    have hnw : n w s ≠ 0 := fun h0 => by simp [h0] at hw
    have hcrw : 0 < cr w := by
      by_contra hc
      have : cr w * (n w s : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (Nat.cast_nonneg _)
      linarith
    exact Finset.sum_pos' (fun w' _ => h2 w') ⟨w, Finset.mem_univ w, by simp [hnw, hcrw]⟩
  · intro hp
    obtain ⟨w, -, hw⟩ := Finset.exists_lt_of_sum_lt (by simpa using hp : ∑ _w : W, (0 : ℚ) < _)
    have hnw : n w s ≠ 0 := fun h0 => by simp [h0] at hw
    simp only [hnw, ite_false] at hw
    have hnw_pos : (0 : ℚ) < n w s := by exact_mod_cast Nat.pos_of_ne_zero hnw
    exact Finset.sum_pos' (fun w' _ => h1 w')
      ⟨w, Finset.mem_univ w, mul_pos hw hnw_pos⟩

/-- **Exact general evidential Dutch-book converse (`[Fintype W]`, arbitrary `S`).** For any
normalised credence function `q : S → W → ℚ` (`∀ s, ∑ w, q s w = 1`) supported on worlds
compatible with the awakening (`∀ s w, n w s = 0 → q s w = 0`), the evidential agent
`EdtAccepts q n` is Dutch-book immune iff on every reachable state `s`
(`0 < ∑ w, cr w * n w s`), `q s` equals Briggs's Halfer Rule `halferRule cr n s`. -/
theorem no_dutchBook_evidential_iff_halfer (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) (q : S → W → ℚ)
    (hq : ∀ s, ∑ w, q s w = 1) (hsupp : ∀ s w, n w s = 0 → q s w = 0) :
    (¬ ∃ a b, ∃ B : Book W S a b, IsDutchBook cr n (EdtAccepts q n) B) ↔
      ∀ s, 0 < ∑ w, cr w * n w s → q s = halferRule cr n s := by
  rw [exists_dutchBook_iff cr hcr hpos n (EdtAccepts q n)]
  push Not
  constructor
  · intro himm s hs
    have hd_ne : ∃ w, q s w * (n w s : ℚ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hq0 : ∀ w, q s w = 0 := fun w => by
        by_cases hnw : n w s = 0
        · exact hsupp s w hnw
        · have hcast : (n w s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hnw
          exact (mul_eq_zero.1 (hall w)).resolve_right hcast
      have := hq s
      simp [hq0] at this
    have hstep : ∀ u : W → ℚ, 0 < ∑ w, (q s w * n w s) * u w →
        0 ≤ ∑ w, (cr w * n w s) * u w := fun u hu => himm s u hu
    obtain ⟨c, -, hc_eq⟩ := (forall_pos_imp_nonneg_iff hd_ne).1 hstep
    have hrel : ∀ w, (if n w s = 0 then (0 : ℚ) else cr w) = c * q s w := fun w => by
      by_cases hnw : n w s = 0
      · simp [hnw, hsupp s w hnw]
      · simp only [hnw, ite_false]
        have hw := congrFun hc_eq w
        simp only [Pi.smul_apply, smul_eq_mul] at hw
        have hcast : (n w s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hnw
        apply mul_right_cancel₀ hcast
        calc cr w * (n w s : ℚ) = c * (q s w * (n w s : ℚ)) := hw
          _ = c * q s w * (n w s : ℚ) := by ring
    have hZ_eq : ∑ w, (if n w s = 0 then (0 : ℚ) else cr w) = c := by
      calc ∑ w, (if n w s = 0 then (0 : ℚ) else cr w)
          = ∑ w, c * q s w := Finset.sum_congr rfl fun w _ => hrel w
        _ = c := by rw [← Finset.mul_sum, hq s, mul_one]
    have hZ_pos : 0 < ∑ w, (if n w s = 0 then (0 : ℚ) else cr w) :=
      (sum_cr_mul_nat_pos_iff cr hcr n s).1 hs
    have hc_ne : c ≠ 0 := hZ_eq ▸ hZ_pos.ne'
    funext w
    rw [halferRule, hrel w, hZ_eq, mul_comm]
    exact (mul_div_cancel_right₀ _ hc_ne).symm
  · intro hha s u hu
    have hZ_nonneg : 0 ≤ ∑ w, cr w * (n w s : ℚ) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hcr w) (Nat.cast_nonneg _)
    rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
    · have hall0 : ∀ w ∈ Finset.univ, cr w * (n w s : ℚ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
          mul_nonneg (hcr w) (Nat.cast_nonneg _)).1 hZ0.symm
      have htv0 : thirderValue cr n s u = 0 := by
        unfold thirderValue
        exact Finset.sum_eq_zero fun w hw => by rw [hall0 w hw, zero_mul]
      rw [htv0]
    · rw [EdtAccepts, hha s hZpos] at hu
      set Z := ∑ w', (if n w' s = 0 then (0 : ℚ) else cr w')
      have hZ_pos' : 0 < Z := (sum_cr_mul_nat_pos_iff cr hcr n s).1 hZpos
      have e : ∑ w, halferRule cr n s w * n w s * u w = thirderValue cr n s u / Z := by
        simp only [halferRule, thirderValue, Finset.sum_div, Z]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : n w s = 0
        · simp [hw]
        · simp only [hw, ite_false]; ring
      rw [e] at hu
      exact ((div_pos_iff_of_pos_right hZ_pos').1 hu).le

/-- **Sharpness / negative test for `hsupp` in `no_dutchBook_evidential_iff_halfer`**: if state
`()` occurs once in `true` and zero times in `false`, an evidential agent who places credence `1`
on the impossible world `false` (`q () false = 1`, violating `hsupp`) accepts no awakening bets at
all and is vacuously Dutch-book immune even though `q () ≠ halferRule`. -/
theorem edt_impossible_world_immune_ne_halfer :
    let cr : Bool → ℚ := fun _ => 1 / 2
    let n : Bool → Unit → ℕ := fun w _ => if w then 1 else 0
    let q : Unit → Bool → ℚ := fun _ w => if w then 0 else 1
    (∑ w, q () w = 1) ∧
      (0 < ∑ w, cr w * n w ()) ∧
      (¬ ∃ a b, ∃ B : Book Bool Unit a b, IsDutchBook cr n (EdtAccepts q n) B) ∧
      q () ≠ halferRule cr n () := by
  dsimp only
  refine ⟨by norm_num [Fintype.sum_bool], by norm_num [Fintype.sum_bool], ?_, ?_⟩
  · rw [exists_dutchBook_iff _ (fun _ => by norm_num) (by norm_num) _ _]
    rintro ⟨⟨⟩, u, hu, -⟩
    simp [EdtAccepts] at hu
  · intro heq
    have := congrFun heq true
    norm_num [halferRule] at this

end FarkasConverse

end SOA.DutchBooksGeneral

#print axioms SOA.DutchBooksGeneral.exists_dutchBook_iff
#print axioms SOA.DutchBooksGeneral.forall_pos_imp_nonneg_iff
#print axioms SOA.DutchBooksGeneral.no_dutchBook_linear_iff_thirder
#print axioms SOA.DutchBooksGeneral.no_dutchBook_evidential_iff_halfer
#print axioms SOA.DutchBooksGeneral.edt_impossible_world_immune_ne_halfer
