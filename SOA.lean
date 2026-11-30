import Mathlib

/-!
# Where SOA's halfer/thirder split comes from

A finite model of Stuart Armstrong's *Stream of Observations Assumption* (LessWrong,
2026-11-29) for the incubator Sleeping Beauty / Sailor's Child pair.

`P_L(h) = Σ_{q → h} 2^{-|q|}`. For these problems a program that outputs an observer's
stream has three parts:

1. a **world part**: physics plus the fair coin and Stuart's auxiliary fair variable
   (which room heads-Beauty goes to / which port comes first in the guide). This gives
   the prior `1/4` on each of four worlds;
2. a **bridge part**: code (and maybe index bits) that chooses whose sensory stream goes
   to the output tape. `Bridge.sel w r` is the total program weight of this kind that,
   given world `w`, outputs the stream of the observer in room / city `r`. Any weight
   not given to an experimental observer halts or outputs someone else's stream, and
   conditioning on any experimental history throws that weight away;
3. a **life part**: the observer's history after the world and the observer are fixed.
   It is an arbitrary kernel `K : Side → Hist → ℚ`. The one modelling assumption is the
   one both problems state: the coin decides *whether* the other observer exists and
   does not otherwise affect your life.

Every theorem below quantifies over **all** kernels `K` and, where possible, over **all**
bridges. Stuart's Figures 1, 2 and 3 are three kernels: room label after model validation;
divergent Amsterdam and Boston childhoods; room label before validation. His "shedding of
counterfactual probability" along a history lives entirely in `K`.

Results:

* `post_of_A_history`: given any history only the `A`-observer could have, `P(H | h)`
  is `sHA / (sHA + sTA + sTB)`, a number that depends only on the bridge.
* `history_irrelevant`: so Figures 1, 2 and 3 get the same answer under the same bridge.
  Timing of validation and divergence of lives cannot separate them.
* `post_of_shared_history`, `pre_eq_post_of_symmetric`: before the label, a symmetric bridge
  gives the same number as after it (Stuart's §1.8 "early room information" answer
  needs none of its four extra conditions).
* `halfer_iff`, `thirder_iff`: halfer exactly when `sHA = sTA + sTB` (the bridge
  normalises over who exists), thirder exactly when `2·sHA = sTA + sTB`.
* `slot_post`, `census_post`, `censusAmong_post`, `const_post`: the concrete bridges.
  "Pick a room / a city, halt if empty" is thirder; "pick uniformly among the
  experimental subjects" is halfer; "pick uniformly among `n` bystanders plus the subjects"
  is `(n+2)/(3n+4)`, which goes to `1/3`.
* `bridge_evidence_bounded`, `bridge_evidence_shared`: every experimental history, before
  or after the label, gives the slot bridge exactly `3/4` of the census bridge's likelihood.
  That factor is the evidence from existing at all; nothing observed afterwards changes it.
  "Validation" cannot select the bridge.
* `mix_slot_census_post`: under a mixture of the two (which is what `P_L` is), the answer
  is `(a + 2c)/(3a + 4c)` and moves with the program-length weights `a`, `c` of `L`.
-/

namespace SOA

/-- The fair coin of the experiment. -/
inductive Coin
  /-- Heads: one experimental observer. -/
  | H
  /-- Tails: two experimental observers. -/
  | T
  deriving DecidableEq, Repr

/-- Room `A`/`B` in Sleeping Beauty; Amsterdam/Boston in the Sailor's Child. -/
inductive Side
  /-- Room `A` / Amsterdam. -/
  | A
  /-- Room `B` / Boston. -/
  | B
  deriving DecidableEq, Repr

/-- Exchange the two places. -/
def Side.swap : Side → Side
  | .A => .B
  | .B => .A

/-- A world: the coin, and Stuart's independent fair auxiliary variable
(where heads-Beauty is created / which port comes first in the guide). -/
structure World where
  /-- The coin. -/
  coin : Coin
  /-- The auxiliary fair variable: where heads-Beauty is (which port comes first). -/
  aux : Side
  deriving DecidableEq, Repr

/-- Is there an experimental observer at `r` in world `w`? -/
def occupied (w : World) (r : Side) : Prop :=
  match w.coin with
  | .H => w.aux = r
  | .T => True

instance (w : World) (r : Side) : Decidable (occupied w r) := by
  unfold occupied; cases w.coin <;> infer_instance

/-- A bridge rule: the weight with which programs, having generated world `w`, output the
stream of the observer at `r`. Only its values on occupied places matter. -/
structure Bridge where
  /-- `sel w r`: program weight for "in world `w`, output the stream of the observer at `r`". -/
  sel : World → Side → ℚ

variable {Hist : Type}

/-- Weight of world `w` together with the experimental history `h`. Prior `1/4` per world. -/
def weight (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (w : World) : ℚ :=
  (1 / 4) * ((if occupied w .A then b.sel w .A * K .A h else 0) +
             (if occupied w .B then b.sel w .B * K .B h else 0))

/-- Joint weight of heads and the history `h`. -/
def massH (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  weight b K h ⟨.H, .A⟩ + weight b K h ⟨.H, .B⟩

/-- Joint weight of tails and the history `h`. -/
def massT (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  weight b K h ⟨.T, .A⟩ + weight b K h ⟨.T, .B⟩

/-- `P_L(h)` restricted to this family of programs. -/
def likelihood (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  massH b K h + massT b K h

/-- `P(coin = H | h)`, i.e. `P_L(h · "Heads") / P_L(h)` for a later reveal of the coin. -/
def post (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  massH b K h / likelihood b K h

/-! The three bridge weights that decide everything for the `A`-observer. -/

/-- Bridge weight for the `A`-observer in the heads world where heads-Beauty is at `A`. -/
def sHA (b : Bridge) : ℚ := b.sel ⟨.H, .A⟩ .A
/-- Bridge weight for the `A`-observer in the tails world with auxiliary variable `A`. -/
def sTA (b : Bridge) : ℚ := b.sel ⟨.T, .A⟩ .A
/-- Bridge weight for the `A`-observer in the tails world with auxiliary variable `B`. -/
def sTB (b : Bridge) : ℚ := b.sel ⟨.T, .B⟩ .A

/-- `P(H | "I am the A-observer")`, with no life history at all. -/
def labelPost (b : Bridge) : ℚ := sHA b / (sHA b + sTA b + sTB b)

/-! ## 1. Life history cancels -/

/-- **Master formula.** For any history `h` that only the `A`-observer can have (the room
plaque says `A`; or a whole Amsterdam childhood), under any kernel `K`, the posterior on
heads is fixed by the bridge alone. -/
theorem post_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post b K h = labelPost b := by
  simp only [post, likelihood, massH, massT, weight, labelPost, sHA, sTA, sTB, occupied,
    hB, mul_zero]
  simp only [one_div, ↓reduceIte, reduceCtorEq, add_zero, mul_zero]
  by_cases hs : b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A = 0
  · have : b.sel ⟨.H, .A⟩ .A * K .A h + b.sel ⟨.T, .A⟩ .A * K .A h
        + b.sel ⟨.T, .B⟩ .A * K .A h = 0 := by
      rw [← add_mul, ← add_mul, hs, zero_mul]
    rw [hs, div_zero]
    rw [show 4⁻¹ * (b.sel ⟨.H, .A⟩ .A * K .A h) +
          (4⁻¹ * (b.sel ⟨.T, .A⟩ .A * K .A h) + 4⁻¹ * (b.sel ⟨.T, .B⟩ .A * K .A h))
          = 4⁻¹ * (b.sel ⟨.H, .A⟩ .A * K .A h + b.sel ⟨.T, .A⟩ .A * K .A h
            + b.sel ⟨.T, .B⟩ .A * K .A h) by ring, this, mul_zero, div_zero]
  · rw [div_eq_div_iff _ hs]
    · ring
    · intro h0
      apply hs
      have : (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A) * K .A h = 0 := by
        linear_combination 4 * h0
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd h1 hA

/-- **Figures 1, 2 and 3 are the same problem under any one bridge.** Two `A`-only
histories, under two different life kernels (late room label, early room label, divergent
Amsterdam and Boston childhoods, validation early or late), give the same posterior. -/
theorem history_irrelevant (b : Bridge)
    {H₁ H₂ : Type} (K₁ : Side → H₁ → ℚ) (K₂ : Side → H₂ → ℚ) (h₁ : H₁) (h₂ : H₂)
    (hB₁ : K₁ .B h₁ = 0) (hA₁ : K₁ .A h₁ ≠ 0)
    (hB₂ : K₂ .B h₂ = 0) (hA₂ : K₂ .A h₂ ≠ 0) :
    post b K₁ h₁ = post b K₂ h₂ := by
  rw [post_of_A_history b K₁ h₁ hB₁ hA₁, post_of_A_history b K₂ h₂ hB₂ hA₂]

/-! ## 2. Before the label: shared history -/

/-- Mirror the whole problem: swap the auxiliary variable and the two places. -/
def Bridge.Symmetric (b : Bridge) : Prop :=
  ∀ c s r, b.sel ⟨c, s.swap⟩ r.swap = b.sel ⟨c, s⟩ r

/-- Before the plaque the two observers' histories coincide (`K A h = K B h`). -/
theorem post_of_shared_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h =
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B) /
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .A⟩ .B
        + b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .B⟩ .B) := by
  simp only [post, likelihood, massH, massT, weight, occupied, ← hAB]
  simp only [one_div, ↓reduceIte, reduceCtorEq, add_zero, zero_add]
  set k := K .A h
  rw [show ∀ x y z u v w : ℚ,
      4⁻¹ * (x * k) + 4⁻¹ * (y * k) + (4⁻¹ * (z * k + u * k) + 4⁻¹ * (v * k + w * k))
        = (x + y + z + u + v + w) * (k / 4) by intros; ring]
  rw [show ∀ x y : ℚ, 4⁻¹ * (x * k) + 4⁻¹ * (y * k) = (x + y) * (k / 4) by intros; ring]
  rw [mul_div_mul_right _ _ (div_ne_zero hA four_ne_zero)]

/-- **Stuart's §1.8, done by the formalism.** For a symmetric bridge, learning the room
label (early or late) leaves `P(H)` exactly where it was before the label. -/
theorem pre_eq_post_of_symmetric (b : Bridge) (hs : b.Symmetric)
    (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h = labelPost b := by
  rw [post_of_shared_history b K h hAB hA]
  have e1 : b.sel ⟨.H, .B⟩ .B = b.sel ⟨.H, .A⟩ .A := hs .H .A .A
  have e2 : b.sel ⟨.T, .A⟩ .B = b.sel ⟨.T, .B⟩ .A := hs .T .B .A
  have e3 : b.sel ⟨.T, .B⟩ .B = b.sel ⟨.T, .A⟩ .A := hs .T .A .A
  rw [e1, e2, e3, labelPost, sHA, sTA, sTB]
  rw [show b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A
        + b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .A⟩ .A
        = 2 * (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A) by ring,
      show b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .A⟩ .A = 2 * b.sel ⟨.H, .A⟩ .A by ring,
      mul_div_mul_left _ _ (two_ne_zero)]

/-! ## 3. Which bridges are halfer, which thirder -/

theorem halfer_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 2 ↔ sHA b = sTA b + sTB b := by
  rw [labelPost, div_eq_div_iff hpos.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

theorem thirder_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 3 ↔ 2 * sHA b = sTA b + sTB b := by
  rw [labelPost, div_eq_div_iff hpos.ne' three_ne_zero]
  constructor <;> intro h <;> linarith

/-- Slot bridge: spend one bit naming a room (city); output its occupant, halt if empty.
This is Stuart's §1.7.1 reasoning ("the very existence of the Amsterdam child rules
out `(H,B)`; the remaining pairs are equiprobable"). -/
def slot : Bridge := ⟨fun _ _ => 1 / 2⟩

/-- Census bridge: list the experimental subjects who exist, pick one uniformly. This is
Stuart's §1.6.1 reasoning (`1/4` on each of the four (coin, room) pairs). -/
def census : Bridge := ⟨fun w _ => match w.coin with | .H => 1 | .T => 1 / 2⟩

/-- Census over the subjects plus `n` bystanders who never share the subjects' histories. -/
def censusAmong (n : ℕ) : Bridge :=
  ⟨fun w _ => match w.coin with | .H => 1 / ((n : ℚ) + 1) | .T => 1 / ((n : ℚ) + 2)⟩

/-- Any bridge whose weight does not depend on who exists (fixed addresses, halting when an
address is empty, among any number of addresses) is a thirder. -/
theorem const_post (c : ℚ) (hc : c ≠ 0) : labelPost ⟨fun _ _ => c⟩ = 1 / 3 := by
  simp only [labelPost, sHA, sTA, sTB]
  field_simp
  ring

theorem slot_post : labelPost slot = 1 / 3 := const_post _ (by norm_num)

theorem census_post : labelPost census = 1 / 2 := by
  simp only [labelPost, sHA, sTA, sTB, census]; norm_num

theorem censusAmong_post (n : ℕ) :
    labelPost (censusAmong n) = ((n : ℚ) + 2) / (3 * n + 4) := by
  simp only [labelPost, sHA, sTA, sTB, censusAmong]
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (3 * n + 4 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Its distance from `1/3` is exactly `2 / (3(3n+4))`. At `n = 0` it is `1/2`. -/
theorem censusAmong_gap (n : ℕ) :
    labelPost (censusAmong n) - 1 / 3 = 2 / (3 * (3 * n + 4)) := by
  rw [censusAmong_post]
  have h3 : (3 * n + 4 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem slot_symmetric : slot.Symmetric := fun _ _ _ => rfl
theorem census_symmetric : census.Symmetric := fun _ _ _ => rfl
theorem censusAmong_symmetric (n : ℕ) : (censusAmong n).Symmetric := fun _ _ _ => rfl

/-! ## 4. History cannot pick the bridge -/

/-- **Validation cannot decide between the slot and the census bridge.** For every
`A`-only history under every kernel, the slot bridge's likelihood is exactly `3/4` of the
census bridge's. A lifetime of observation (validation included) multiplies both by the
same factor. -/
theorem bridge_evidence_bounded (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    likelihood slot K h / likelihood census K h = 3 / 4 := by
  simp only [likelihood, massH, massT, weight, occupied, slot, census, hB, mul_zero]
  simp only [one_div, ↓reduceIte, reduceCtorEq, add_zero, mul_zero, one_mul]
  rw [div_eq_div_iff]
  · ring
  · intro h0
    apply hA
    linear_combination 2 * h0
  · norm_num

/-- The same ratio before the label. Both bridges see the same observer's stream; they
differ only in how much weight the slot bridge spends on empty rooms, which is fixed by the
setup. So "validation", however long, never moves the odds between them. -/
theorem bridge_evidence_shared (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    likelihood slot K h / likelihood census K h = 3 / 4 := by
  simp only [likelihood, massH, massT, weight, occupied, slot, census, ← hAB]
  simp only [one_div, ↓reduceIte, reduceCtorEq, add_zero, zero_add, one_mul]
  rw [div_eq_div_iff]
  · ring
  · intro h0
    apply hA
    linear_combination h0
  · norm_num

/-- `P_L` sums over bridges: a mixture with program weights `a` (slot-like code) and `c`
(census-like code) is again a bridge. -/
def mix (a c : ℚ) (b₁ b₂ : Bridge) : Bridge := ⟨fun w r => a * b₁.sel w r + c * b₂.sel w r⟩

/-- **The answer is a property of `L`.** Under the slot/census mixture, `P(H | A)` is
`(a + 2c)/(3a + 4c)`: anything between `1/3` and `1/2`, set by the relative description
lengths of the two kinds of bridge code. -/
theorem mix_slot_census_post (a c : ℚ) (_ha : 0 ≤ a) (hc : 0 ≤ c) (hac : 0 < a + c) :
    labelPost (mix a c slot census) = (a + 2 * c) / (3 * a + 4 * c) := by
  simp only [labelPost, sHA, sTA, sTB, mix, slot, census]
  have h1 : (3 * a + 4 * c) ≠ 0 := by intro h; linarith
  have h2 : a * (1 / 2) + c * 1 + (a * (1 / 2) + c * (1 / 2)) + (a * (1 / 2) + c * (1 / 2))
      ≠ 0 := by intro h; linarith
  rw [div_eq_div_iff h2 h1]
  ring

/-! ## 5. Sanity: the model is not vacuous -/

/-- A concrete kernel in which the histories really diverge: each observer's life is a
`Nat`-coded sequence that only it can produce, with arbitrary positive weights. -/
def divergentLives : Side → ℕ × Side → ℚ
  | r, (n, r') => if r = r' then 1 / ((n : ℚ) + 2) else 0

theorem divergentLives_other (n : ℕ) : divergentLives .B (n, .A) = 0 := rfl

theorem divergentLives_self_ne_zero (r : Side) (n : ℕ) : divergentLives r (n, r) ≠ 0 := by
  simp only [divergentLives, ↓reduceIte]
  positivity

example : post slot divergentLives (17, .A) = 1 / 3 := by
  rw [post_of_A_history _ _ _ (divergentLives_other 17) (divergentLives_self_ne_zero .A 17),
    slot_post]

example : post census divergentLives (17, .A) = 1 / 2 := by
  rw [post_of_A_history _ _ _ (divergentLives_other 17) (divergentLives_self_ne_zero .A 17),
    census_post]

/-- A kernel for the time before the label: both observers share every history. -/
def sharedLife : Side → ℕ → ℚ := fun _ n => 1 / ((n : ℚ) + 2)

/-- The hypotheses of `pre_eq_post_of_symmetric` hold for `sharedLife`: before the label the
census bridge already answers `1/2`. -/
example : post census sharedLife 5 = 1 / 2 := by
  rw [pre_eq_post_of_symmetric census census_symmetric sharedLife 5 rfl (by
    simp only [sharedLife]; positivity), census_post]

/-- And the halfer/thirder claims really disagree. -/
example : labelPost slot ≠ labelPost census := by rw [slot_post, census_post]; norm_num

end SOA
