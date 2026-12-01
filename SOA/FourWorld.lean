import SOA.General

/-!
# Where SOA's halfer/thirder split comes from: the four-world model

A finite model of Stuart Armstrong's *Stream of Observations Assumption* (LessWrong,
2026-11-29) for the incubator Sleeping Beauty / Sailor's Child pair. It is the instance of the
general theory `SOA.General` at four equiprobable worlds `World = Coin × Side` and two
observers `Side`; this file is its readable concrete layer, with rational weights so that every
number can be computed by `norm_num`.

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

## Structure

* `Bridge.toGeneral`, `liftKernel`, `prior`: the embedding into `SOA.General`.
  `ofReal_post` and `ofReal_labelPost` show that this file's `post` and `labelPost` *are*
  `General.post` and `General.labelPost` at the uniform prior, for nonnegative weights.
* Results that hold for every world measure are proved once, in `SOA.General`, and imported
  here through the embedding: `post_eq_labelPost_of_A_history` (life history cancels) from
  `General.post_eq_labelPost_of_exclusive`; `ofReal_labelPost_const` (fixed-address bridges are
  SIA) from `General.labelPost_addressBridge`; `ofReal_labelPost_census` (the census bridge is
  SSA) from `General.labelPost_censusBridge`; `toGeneral_mix` (mixtures are `General.mix`).
* Results specific to these four worlds stay here as rational computations:
  `post_eq_of_shared_history` and `post_eq_labelPost_of_symmetric` (before the label);
  `labelPost_eq_half_iff`, `labelPost_eq_third_iff`; the concrete bridges `labelPost_slot`
  (`1/3`), `labelPost_census` (`1/2`), `labelPost_censusAmong` (`(n+2)/(3n+4)`),
  `labelPost_mix_slot_census` (`(a + 2c)/(3a + 4c)`); and the evidence ratio
  `likelihood_slot_div_census_of_A_history` / `_of_shared` (`3/4` for every history, so
  validation cannot select the bridge).

Every theorem quantifies over **all** kernels `K` and, where possible, over **all** bridges.
Stuart's Figures 1, 2 and 3 are three kernels: room label after model validation; divergent
Amsterdam and Boston childhoods; room label before validation.
-/

open MeasureTheory
open scoped ENNReal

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

/-! ### Finite and measurable structure -/

instance instFintypeCoin : Fintype Coin := ⟨{.H, .T}, fun c => by cases c <;> simp⟩
instance instFintypeSide : Fintype Side := ⟨{.A, .B}, fun c => by cases c <;> simp⟩
instance instMeasurableSpaceCoin : MeasurableSpace Coin := ⊤
instance instMeasurableSpaceSide : MeasurableSpace Side := ⊤
instance : DiscreteMeasurableSpace Coin := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace Side := ⟨fun _ => trivial⟩

instance instFintypeWorld : Fintype World :=
  ⟨{⟨.H, .A⟩, ⟨.H, .B⟩, ⟨.T, .A⟩, ⟨.T, .B⟩}, by rintro ⟨c, s⟩; cases c <;> cases s <;> simp⟩
instance instMeasurableSpaceWorld : MeasurableSpace World := ⊤
instance : DiscreteMeasurableSpace World := ⟨fun _ => trivial⟩
instance : Nonempty World := ⟨⟨.H, .A⟩⟩

theorem Coin.sum_eq {M : Type*} [AddCommMonoid M] (f : Coin → M) : ∑ c, f c = f .H + f .T :=
  Finset.sum_pair (by decide)

theorem Side.sum_eq {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ x, f x = f .A + f .B :=
  Finset.sum_pair (by decide)

theorem World.sum_eq {M : Type*} [AddCommMonoid M] (f : World → M) :
    ∑ w, f w = f ⟨.H, .A⟩ + f ⟨.H, .B⟩ + f ⟨.T, .A⟩ + f ⟨.T, .B⟩ := by
  rw [show (Finset.univ : Finset World) = {⟨.H, .A⟩, ⟨.H, .B⟩, ⟨.T, .A⟩, ⟨.T, .B⟩} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [add_assoc]

theorem World.card_eq : Fintype.card World = 4 := rfl
theorem Side.card_eq : Fintype.card Side = 2 := rfl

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

/-! ## 1. The four-world model is an instance of `SOA.General` -/

/-- The prior: uniform on the four worlds. -/
noncomputable abbrev prior : Measure World := General.uniform World

theorem prior_singleton (w : World) : prior {w} = 4⁻¹ := by
  rw [General.uniform_singleton, World.card_eq, Nat.cast_ofNat]

/-- Program weights are nonnegative. -/
def Bridge.Nonneg (b : Bridge) : Prop := ∀ w r, 0 ≤ b.sel w r

/-- The bridge as a `General.Bridge`: its weight on occupied places (an empty place outputs
no experimental stream). -/
noncomputable def Bridge.toGeneral (b : Bridge) : General.Bridge World Side :=
  ⟨fun w r => if occupied w r then ENNReal.ofReal (b.sel w r) else 0⟩

/-- The life kernel with values in `ℝ≥0∞`. -/
noncomputable def liftKernel (K : Side → Hist → ℚ) : Side → Hist → ℝ≥0∞ :=
  fun r h => ENNReal.ofReal (K r h)

/-- The event "the coin landed heads". -/
def heads : Set World := {w | w.coin = .H}

theorem weight_nonneg {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (w : World) : 0 ≤ weight b K h w := by
  have := hb w .A; have := hb w .B; have := hK .A h; have := hK .B h
  unfold weight
  split_ifs <;> positivity

theorem ofReal_weight {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (w : World) :
    ENNReal.ofReal (weight b K h w) =
      (∑ r, b.toGeneral.sel w r * liftKernel K r h) * prior {w} := by
  have side : ∀ r, ENNReal.ofReal ((if occupied w r then b.sel w r * K r h else 0 : ℚ) : ℝ) =
      b.toGeneral.sel w r * liftKernel K r h := fun r => by
    simp only [Bridge.toGeneral, liftKernel]
    split_ifs
    · rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.2 (hb w r))]
    · rw [Rat.cast_zero, ENNReal.ofReal_zero, zero_mul]
  have nn : ∀ r, (0 : ℝ) ≤ ((if occupied w r then b.sel w r * K r h else 0 : ℚ) : ℝ) :=
    fun r => Rat.cast_nonneg.2 (by have := hb w r; have := hK r h; split_ifs <;> positivity)
  rw [weight, Rat.cast_mul, Rat.cast_add, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (nn _) (nn _), side, side, Side.sum_eq, prior_singleton, mul_comm]
  congr 1
  rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by norm_num), Rat.cast_ofNat,
    ENNReal.ofReal_ofNat]

/-- `General.joint` of the embedded model is the rational weight. -/
theorem joint_toGeneral {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (E : Set World) :
    General.joint prior b.toGeneral (liftKernel K) h E =
      ∑ w, E.indicator (fun w => ENNReal.ofReal (weight b K h w)) w := by
  rw [General.joint, General.lintegral_restrict_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ofReal_weight hb hK]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]

theorem ofReal_massH {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (massH b K h) = General.joint prior b.toGeneral (liftKernel K) h heads := by
  rw [joint_toGeneral hb hK, World.sum_eq, massH, Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.2 (weight_nonneg hb hK h _))
      (Rat.cast_nonneg.2 (weight_nonneg hb hK h _))]
  simp [heads]

theorem ofReal_likelihood {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (likelihood b K h) =
      General.joint prior b.toGeneral (liftKernel K) h Set.univ := by
  have nn : ∀ w, (0 : ℝ) ≤ (weight b K h w : ℝ) := fun w =>
    Rat.cast_nonneg.2 (weight_nonneg hb hK h w)
  rw [joint_toGeneral hb hK, World.sum_eq, likelihood, massH, massT]
  simp only [Set.indicator_univ, Rat.cast_add]
  rw [ENNReal.ofReal_add (add_nonneg (nn _) (nn _)) (add_nonneg (nn _) (nn _)),
    ENNReal.ofReal_add (nn _) (nn _), ENNReal.ofReal_add (nn _) (nn _)]
  simp only [add_assoc]

/-- `ofReal (a / b) = ofReal a / ofReal b` when `0 ≤ a ≤ b` (both sides vanish if `b = 0`). -/
theorem ofReal_div_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b := by
  rcases (ha.trans hab).eq_or_lt with h0 | hpos
  · have : a = 0 := le_antisymm (h0 ▸ hab) ha
    simp [this, ← h0]
  · exact ENNReal.ofReal_div_of_pos hpos

/-- **This file's posterior is `General.post`** at the uniform prior, for the event "heads". -/
theorem ofReal_post {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (post b K h) = General.post prior b.toGeneral (liftKernel K) h heads := by
  have nn := fun w => weight_nonneg hb hK h w
  rw [General.post, ← ofReal_massH hb hK, ← ofReal_likelihood hb hK, post, Rat.cast_div]
  refine ofReal_div_of_le (Rat.cast_nonneg.2 (add_nonneg (nn _) (nn _))) ?_
  rw [Rat.cast_le, likelihood, massT]
  linarith [nn ⟨.T, .A⟩, nn ⟨.T, .B⟩]

theorem labelPost_nonneg {b : Bridge} (hb : b.Nonneg) : 0 ≤ labelPost b := by
  have := hb ⟨.H, .A⟩ .A; have := hb ⟨.T, .A⟩ .A; have := hb ⟨.T, .B⟩ .A
  unfold labelPost sHA sTA sTB
  positivity

/-- **This file's `labelPost` is `General.labelPost`** for the `A`-observer and "heads". -/
theorem ofReal_labelPost {b : Bridge} (hb : b.Nonneg) :
    ENNReal.ofReal (labelPost b) = General.labelPost prior b.toGeneral .A heads := by
  have h1 : (0 : ℝ) ≤ (b.sel ⟨.H, .A⟩ .A : ℝ) := by exact_mod_cast hb ⟨.H, .A⟩ .A
  have h2 : (0 : ℝ) ≤ (b.sel ⟨.T, .A⟩ .A : ℝ) := by exact_mod_cast hb ⟨.T, .A⟩ .A
  have h3 : (0 : ℝ) ≤ (b.sel ⟨.T, .B⟩ .A : ℝ) := by exact_mod_cast hb ⟨.T, .B⟩ .A
  rw [General.labelPost, General.lintegral_restrict_fintype, lintegral_fintype, World.sum_eq,
    World.sum_eq]
  simp only [heads, Bridge.toGeneral, occupied, prior_singleton, Set.indicator, Set.mem_ofPred_eq,
    reduceCtorEq, ite_true, ite_false, zero_mul, add_zero]
  rw [← add_mul, ← add_mul, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num),
    labelPost, sHA, sTA, sTB, Rat.cast_div, Rat.cast_add, Rat.cast_add,
    ofReal_div_of_le h1 (by linarith),
    ENNReal.ofReal_add (by positivity) h3, ENNReal.ofReal_add h1 h2]

/-! ## 2. Life history cancels (from `SOA.General`) -/

/-- **Master formula.** For any history `h` that only the `A`-observer can have (the room
plaque says `A`; or a whole Amsterdam childhood), under any kernel `K`, the posterior on
heads is fixed by the bridge alone. This is `General.post_eq_labelPost_of_exclusive`. -/
theorem post_eq_labelPost_of_A_history {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post b K h = labelPost b := by
  have hx : General.Exclusive (liftKernel K) .A h := by
    refine ⟨fun o ho => ?_, ?_, ENNReal.ofReal_ne_top⟩
    · cases o
      · exact absurd rfl ho
      · simp [liftKernel, hB]
    · simpa [liftKernel] using lt_of_le_of_ne (hK .A h) (Ne.symm hA)
  have e := ofReal_post hb hK h
  rw [General.post_eq_labelPost_of_exclusive _ _ _ _ _ hx, ← ofReal_labelPost hb] at e
  have hpost : (0 : ℝ) ≤ post b K h := by
    rw [post]
    have nn := fun w => weight_nonneg hb hK h w
    exact Rat.cast_nonneg.2 (div_nonneg (add_nonneg (nn _) (nn _))
      (by unfold likelihood massH massT; linarith [nn ⟨.H, .A⟩, nn ⟨.H, .B⟩, nn ⟨.T, .A⟩,
        nn ⟨.T, .B⟩]))
  exact_mod_cast (ENNReal.ofReal_eq_ofReal_iff hpost
    (Rat.cast_nonneg.2 (labelPost_nonneg hb))).1 e

/-- **Figures 1, 2 and 3 are the same problem under any one bridge.** Two `A`-only
histories, under two different life kernels (late room label, early room label, divergent
Amsterdam and Boston childhoods, validation early or late), give the same posterior. -/
theorem post_eq_post_of_A_history {b : Bridge} (hb : b.Nonneg)
    {H₁ H₂ : Type} {K₁ : Side → H₁ → ℚ} {K₂ : Side → H₂ → ℚ} (hK₁ : ∀ r h, 0 ≤ K₁ r h)
    (hK₂ : ∀ r h, 0 ≤ K₂ r h) {h₁ : H₁} {h₂ : H₂}
    (hB₁ : K₁ .B h₁ = 0) (hA₁ : K₁ .A h₁ ≠ 0)
    (hB₂ : K₂ .B h₂ = 0) (hA₂ : K₂ .A h₂ ≠ 0) :
    post b K₁ h₁ = post b K₂ h₂ := by
  rw [post_eq_labelPost_of_A_history hb hK₁ h₁ hB₁ hA₁,
    post_eq_labelPost_of_A_history hb hK₂ h₂ hB₂ hA₂]

/-! ## 3. Before the label: shared history -/

/-- Mirror the whole problem: swap the auxiliary variable and the two places. -/
def Bridge.Symmetric (b : Bridge) : Prop :=
  ∀ c s r, b.sel ⟨c, s.swap⟩ r.swap = b.sel ⟨c, s⟩ r

/-- Before the plaque the two observers' histories coincide (`K A h = K B h`). -/
theorem post_eq_of_shared_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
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
theorem post_eq_labelPost_of_symmetric (b : Bridge) (hs : b.Symmetric)
    (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h = labelPost b := by
  rw [post_eq_of_shared_history b K h hAB hA]
  have e1 : b.sel ⟨.H, .B⟩ .B = b.sel ⟨.H, .A⟩ .A := hs .H .A .A
  have e2 : b.sel ⟨.T, .A⟩ .B = b.sel ⟨.T, .B⟩ .A := hs .T .B .A
  have e3 : b.sel ⟨.T, .B⟩ .B = b.sel ⟨.T, .A⟩ .A := hs .T .A .A
  rw [e1, e2, e3, labelPost, sHA, sTA, sTB]
  rw [show b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A
        + b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .A⟩ .A
        = 2 * (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A) by ring,
      show b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .A⟩ .A = 2 * b.sel ⟨.H, .A⟩ .A by ring,
      mul_div_mul_left _ _ (two_ne_zero)]

/-! ## 4. Which bridges are halfer, which thirder -/

theorem labelPost_eq_half_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 2 ↔ sHA b = sTA b + sTB b := by
  rw [labelPost, div_eq_div_iff hpos.ne' two_ne_zero]
  constructor <;> intro h <;> linarith

theorem labelPost_eq_third_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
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
theorem labelPost_const (c : ℚ) (hc : c ≠ 0) : labelPost ⟨fun _ _ => c⟩ = 1 / 3 := by
  simp only [labelPost, sHA, sTA, sTB]
  field_simp
  ring

theorem labelPost_slot : labelPost slot = 1 / 3 := labelPost_const _ (by norm_num)

theorem labelPost_census : labelPost census = 1 / 2 := by
  simp only [labelPost, sHA, sTA, sTB, census]; norm_num

theorem labelPost_censusAmong (n : ℕ) :
    labelPost (censusAmong n) = ((n : ℚ) + 2) / (3 * n + 4) := by
  simp only [labelPost, sHA, sTA, sTB, censusAmong]
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (3 * n + 4 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Its distance from `1/3` is exactly `2 / (3(3n+4))`. At `n = 0` it is `1/2`. -/
theorem labelPost_censusAmong_sub_third (n : ℕ) :
    labelPost (censusAmong n) - 1 / 3 = 2 / (3 * (3 * n + 4)) := by
  rw [labelPost_censusAmong]
  have h3 : (3 * n + 4 : ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem slot_symmetric : slot.Symmetric := fun _ _ _ => rfl
theorem census_symmetric : census.Symmetric := fun _ _ _ => rfl
theorem censusAmong_symmetric (n : ℕ) : (censusAmong n).Symmetric := fun _ _ _ => rfl


/-! ### The concrete bridges are the classical theories of `SOA.General` -/

theorem slot_nonneg : slot.Nonneg := fun _ _ => by norm_num [slot]

theorem census_nonneg : census.Nonneg := fun w _ => by
  cases h : w.coin <;> norm_num [census, h]

/-- The occupants of a world: the reference class of the census bridge. -/
def occupants (w : World) : Finset Side :=
  match w.coin with
  | .H => {w.aux}
  | .T => Finset.univ

/-- A constant bridge is `General.addressBridge` on the occupants. -/
theorem toGeneral_const (c : ℚ) :
    (⟨fun _ _ => c⟩ : Bridge).toGeneral = General.addressBridge occupied (ENNReal.ofReal c) :=
  rfl

/-- **Fixed-address bridges are SIA** (`General.labelPost_addressBridge`). -/
theorem ofReal_labelPost_const {c : ℚ} (hc : 0 < c) :
    ENNReal.ofReal (labelPost ⟨fun _ _ => c⟩) = General.siaPost prior occupied .A heads := by
  rw [ofReal_labelPost (fun _ _ => hc.le), toGeneral_const]
  exact General.labelPost_addressBridge prior occupied _ (by simpa using hc) ENNReal.ofReal_ne_top
    .A MeasurableSet.of_discrete heads MeasurableSet.of_discrete

/-- The census bridge is `General.censusBridge` on the occupants. -/
theorem toGeneral_census : census.toGeneral = General.censusBridge occupants := by
  unfold Bridge.toGeneral General.censusBridge
  congr 1
  funext w r
  obtain ⟨c, a⟩ := w
  cases c <;> cases a <;> cases r <;>
    simp [census, occupants, occupied, Side.card_eq]

/-- **The census bridge is SSA** with the occupants as reference class
(`General.labelPost_censusBridge`). -/
theorem ofReal_labelPost_census :
    ENNReal.ofReal (labelPost census) = General.ssaPost prior occupants .A heads := by
  rw [ofReal_labelPost census_nonneg, toGeneral_census, General.labelPost_censusBridge]

/-! ## 5. History cannot pick the bridge -/

/-- **Validation cannot decide between the slot and the census bridge.** For every
`A`-only history under every kernel, the slot bridge's likelihood is exactly `3/4` of the
census bridge's. A lifetime of observation (validation included) multiplies both by the
same factor. -/
theorem likelihood_slot_div_census_of_A_history (K : Side → Hist → ℚ) (h : Hist)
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
theorem likelihood_slot_div_census_of_shared (K : Side → Hist → ℚ) (h : Hist)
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
theorem labelPost_mix_slot_census (a c : ℚ) (hc : 0 ≤ c) (hac : 0 < a + c) :
    labelPost (mix a c slot census) = (a + 2 * c) / (3 * a + 4 * c) := by
  simp only [labelPost, sHA, sTA, sTB, mix, slot, census]
  have h1 : (3 * a + 4 * c) ≠ 0 := by intro h; linarith
  have h2 : a * (1 / 2) + c * 1 + (a * (1 / 2) + c * (1 / 2)) + (a * (1 / 2) + c * (1 / 2))
      ≠ 0 := by intro h; linarith
  rw [div_eq_div_iff h2 h1]
  ring

/-- A rational mixture of nonnegative bridges is `General.mix`. -/
theorem toGeneral_mix {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) {b₁ b₂ : Bridge} (hb₁ : b₁.Nonneg)
    (hb₂ : b₂.Nonneg) :
    (mix a c b₁ b₂).toGeneral =
      General.mix ![ENNReal.ofReal a, ENNReal.ofReal c] ![b₁.toGeneral, b₂.toGeneral] := by
  unfold Bridge.toGeneral General.mix
  congr 1
  funext w r
  have e1 : (0 : ℝ) ≤ (a : ℝ) * (b₁.sel w r : ℝ) :=
    mul_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb₁ w r)
  have e2 : (0 : ℝ) ≤ (c : ℝ) * (b₂.sel w r : ℝ) :=
    mul_nonneg (by exact_mod_cast hc) (by exact_mod_cast hb₂ w r)
  simp only [mix, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs
  · rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, ENNReal.ofReal_add e1 e2,
      ENNReal.ofReal_mul (by exact_mod_cast ha), ENNReal.ofReal_mul (by exact_mod_cast hc)]
  · simp

/-! ## 6. Sanity: the model is not vacuous -/

/-- A concrete kernel in which the histories really diverge: each observer's life is a
`Nat`-coded sequence that only it can produce, with arbitrary positive weights. -/
def divergentLives : Side → ℕ × Side → ℚ
  | r, (n, r') => if r = r' then 1 / ((n : ℚ) + 2) else 0

theorem divergentLives_other (n : ℕ) : divergentLives .B (n, .A) = 0 := rfl

theorem divergentLives_self_ne_zero (r : Side) (n : ℕ) : divergentLives r (n, r) ≠ 0 := by
  simp only [divergentLives, ↓reduceIte]
  positivity

theorem divergentLives_nonneg (r : Side) (h : ℕ × Side) : 0 ≤ divergentLives r h := by
  obtain ⟨n, r'⟩ := h
  simp only [divergentLives]
  split_ifs <;> positivity

example : post slot divergentLives (17, .A) = 1 / 3 := by
  rw [post_eq_labelPost_of_A_history slot_nonneg divergentLives_nonneg _
    (divergentLives_other 17) (divergentLives_self_ne_zero .A 17), labelPost_slot]

example : post census divergentLives (17, .A) = 1 / 2 := by
  rw [post_eq_labelPost_of_A_history census_nonneg divergentLives_nonneg _
    (divergentLives_other 17) (divergentLives_self_ne_zero .A 17), labelPost_census]

/-- A kernel for the time before the label: both observers share every history. -/
def sharedLife : Side → ℕ → ℚ := fun _ n => 1 / ((n : ℚ) + 2)

/-- The hypotheses of `post_eq_labelPost_of_symmetric` hold for `sharedLife`: before the label the
census bridge already answers `1/2`. -/
example : post census sharedLife 5 = 1 / 2 := by
  rw [post_eq_labelPost_of_symmetric census census_symmetric sharedLife 5 rfl (by
    simp only [sharedLife]; positivity), labelPost_census]

/-- And the halfer/thirder claims really disagree. -/
example : labelPost slot ≠ labelPost census := by rw [labelPost_slot, labelPost_census]; norm_num


/-! ### Deprecated names -/

@[deprecated post_eq_of_shared_history (since := "2026-11-30")]
alias post_of_shared_history := post_eq_of_shared_history
@[deprecated post_eq_labelPost_of_symmetric (since := "2026-11-30")]
alias pre_eq_post_of_symmetric := post_eq_labelPost_of_symmetric
@[deprecated labelPost_eq_half_iff (since := "2026-11-30")]
alias halfer_iff := labelPost_eq_half_iff
@[deprecated labelPost_eq_third_iff (since := "2026-11-30")]
alias thirder_iff := labelPost_eq_third_iff
@[deprecated labelPost_const (since := "2026-11-30")]
alias const_post := labelPost_const
@[deprecated labelPost_slot (since := "2026-11-30")]
alias slot_post := labelPost_slot
@[deprecated labelPost_census (since := "2026-11-30")]
alias census_post := labelPost_census
@[deprecated labelPost_censusAmong (since := "2026-11-30")]
alias censusAmong_post := labelPost_censusAmong
@[deprecated labelPost_censusAmong_sub_third (since := "2026-11-30")]
alias censusAmong_gap := labelPost_censusAmong_sub_third
@[deprecated likelihood_slot_div_census_of_A_history (since := "2026-11-30")]
alias bridge_evidence_bounded := likelihood_slot_div_census_of_A_history
@[deprecated likelihood_slot_div_census_of_shared (since := "2026-11-30")]
alias bridge_evidence_shared := likelihood_slot_div_census_of_shared
@[deprecated labelPost_mix_slot_census (since := "2026-11-30")]
alias mix_slot_census_post := labelPost_mix_slot_census
@[deprecated post_eq_labelPost_of_A_history (since := "2026-11-30")]
alias post_of_A_history := post_eq_labelPost_of_A_history
@[deprecated post_eq_post_of_A_history (since := "2026-11-30")]
alias history_irrelevant := post_eq_post_of_A_history

end SOA
