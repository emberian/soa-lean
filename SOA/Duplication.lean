import SOA.FourWorld

/-!
# Sleeping Beauty with duplication (Armstrong, §2.2)

A coin is tossed. On heads one Beauty wakes in room `A`; on tails she is duplicated and the
copies wake in rooms `A` and `B`. Later each copy is told her room. This is the asymmetric
problem: the two labels are not equally likely.

Worlds are `Coin` with the fair prior, observers are the rooms `Side` (both from `SOA`).
Two bridges from `SOA.General`:

* `census` (`censusBridge occupants`, i.e. SSA with the occupants as reference class);
* `slot` (`addressBridge`: a fixed address per room, halting on the empty room; i.e. SIA).

## General results (namespace `SOA.General`)

* `cellPost`, `labelProb`, `preLabelPost`: the joint posterior of a world event and a label,
  the probability of a label, and the posterior of a world event, for a history every
  observer shares (before the label). `post_eq_preLabelPost_of_shared` identifies the last
  with `post` for any such history.
* `preLabelPost_eq_sum_labelProb_mul_labelPost`: the law of total probability over the label.
  Before the label the posterior is the `labelProb`-weighted average of the label posteriors
  `labelPost`, for every bridge; so within one bridge learning the label is a martingale
  update. `sum_labelProb`: the label probabilities sum to one.

## The duplication problem (namespace `SOA.Duplication`)

* Census: `cellPost_census_heads_A` etc. give Stuart's numbers `(H,A) 1/2`, `(T,A) 1/4`,
  `(T,B) 1/4`. `post_census_heads_of_shared`: `P(H) = 1/2` before the label;
  `post_census_heads_of_exclusive`: `P(H) = 2/3` after seeing `A`.
* Slot: each cell `1/3`; `post_slot_heads_of_shared`: `1/3` before;
  `post_slot_heads_of_exclusive`: `1/2` after seeing `A`.
* `preLabelPost_census_heads_eq_average`, `census_average_values`:
  `1/2 = 3/4 · 2/3 + 1/4 · 0`; `preLabelPost_slot_heads_eq_average`, `slot_average_values`:
  `1/3 = 2/3 · 1/2 + 1/3 · 0`.

The four `post_*` theorems hold for every history of the stated kind; `roomLife` shows that
both kinds exist.

Reference: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`), §2.2.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.General

variable {W O H : Type*} [MeasurableSpace W] [Fintype O]

/-- Before the label: the joint posterior that the world lies in `E` and that I am `o`, for a
history every observer shares. -/
noncomputable def cellPost (μ : Measure W) (b : Bridge W O) (E : Set W) (o : O) : ℝ≥0∞ :=
  (∫⁻ w in E, b.sel w o ∂μ) / ∫⁻ w, ∑ o', b.sel w o' ∂μ

/-- Before the label: the probability that I am `o`. -/
noncomputable def labelProb (μ : Measure W) (b : Bridge W O) (o : O) : ℝ≥0∞ :=
  cellPost μ b Set.univ o

/-- Before the label: the posterior of `E` for a history every observer shares. -/
noncomputable def preLabelPost (μ : Measure W) (b : Bridge W O) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, ∑ o, b.sel w o ∂μ) / ∫⁻ w, ∑ o, b.sel w o ∂μ

/-- A history every observer has with the same weight `k` gives the pre-label posterior. -/
theorem post_eq_preLabelPost_of_shared (μ : Measure W) (b : Bridge W O)
    (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hk : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (E : Set W) :
    post μ b K h E = preLabelPost μ b E := by
  have e : ∀ S, joint μ b K h S = (∫⁻ w in S, ∑ o, b.sel w o ∂μ) * k := fun S => by
    simp_rw [joint, hk, ← Finset.sum_mul]
    exact lintegral_mul_const' _ _ hkt
  rw [post, e, e, ENNReal.mul_div_mul_right _ _ hk0 hkt, Measure.restrict_univ, preLabelPost]

/-- Before the label, the posterior of `E` is the sum of the cells over the labels. -/
theorem preLabelPost_eq_sum_cellPost (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (E : Set W) :
    preLabelPost μ b E = ∑ o, cellPost μ b E o := by
  simp_rw [preLabelPost, cellPost, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
  rw [lintegral_finsetSum (μ := μ.restrict E) _ fun o _ => hb o,
    lintegral_finsetSum _ fun o _ => hb o]

/-- `P(o) · P(E | o) = P(E, o)`. -/
theorem labelProb_mul_labelPost (μ : Measure W) (b : Bridge W O) (o : O)
    (ht : ∫⁻ w, b.sel w o ∂μ ≠ ∞) (E : Set W) :
    labelProb μ b o * labelPost μ b o E = cellPost μ b E o := by
  rw [labelProb, cellPost, cellPost, labelPost, Measure.restrict_univ]
  set Z := ∫⁻ w, b.sel w o ∂μ
  set a := ∫⁻ w in E, b.sel w o ∂μ
  by_cases h0 : Z = 0
  · have ha : a = 0 := nonpos_iff_eq_zero.1 (h0 ▸ setLIntegral_le_lintegral E _)
    simp [h0, ha]
  · rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc,
      ← mul_assoc Z, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **No martingale violation within a bridge.** Before the label, the posterior of `E` is
the average of the posteriors after the label, weighted by the probabilities of the labels. -/
theorem preLabelPost_eq_sum_labelProb_mul_labelPost (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (ht : ∀ o, ∫⁻ w, b.sel w o ∂μ ≠ ∞)
    (E : Set W) :
    preLabelPost μ b E = ∑ o, labelProb μ b o * labelPost μ b o E := by
  rw [preLabelPost_eq_sum_cellPost μ b hb]
  exact Finset.sum_congr rfl fun o _ => (labelProb_mul_labelPost μ b o (ht o) E).symm

/-- The label probabilities sum to one. -/
theorem sum_labelProb (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (h0 : ∫⁻ w, ∑ o, b.sel w o ∂μ ≠ 0)
    (ht : ∫⁻ w, ∑ o, b.sel w o ∂μ ≠ ∞) :
    ∑ o, labelProb μ b o = 1 := by
  simp_rw [labelProb, ← preLabelPost_eq_sum_cellPost μ b hb, preLabelPost, Measure.restrict_univ]
  exact ENNReal.div_self h0 ht

end SOA.General

namespace SOA.Duplication

open General

instance : Nonempty Coin := ⟨.H⟩

/-- The occupants: heads, room `A` only; tails, both rooms. -/
def occupants : Coin → Finset Side
  | .H => {.A}
  | .T => Finset.univ

/-- The fair coin. -/
noncomputable abbrev prior : Measure Coin := uniform Coin

/-- The census bridge (SSA with reference class the occupants). -/
noncomputable def census : General.Bridge Coin Side := censusBridge occupants

/-- The slot bridge: a fixed address for each room, halting when the room is empty (SIA). -/
noncomputable def slot : General.Bridge Coin Side :=
  addressBridge (fun c r => r ∈ occupants c) 1

/-- Heads. -/
def heads : Set Coin := {.H}

/-- Each outcome of the fair coin has probability `1/2`. -/
theorem prior_singleton (c : Coin) : prior {c} = 2⁻¹ := by
  rw [uniform_singleton]; rfl

/-- Tails. -/
def tails : Set Coin := {.T}

/-- Closes numeric goals in `ℝ≥0∞` built from numerals, `+`, `*`, `⁻¹`, `/`, via `ℝ`. -/
local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

/-- Every bridge on the finite world `Coin` is measurable. -/
theorem measurable_sel (b : General.Bridge Coin Side) (r : Side) :
    Measurable fun c => b.sel c r :=
  measurable_of_countable _

/-- Integrals against the fair coin are averages. -/
theorem lintegral_prior (g : Coin → ℝ≥0∞) : ∫⁻ c, g c ∂prior = (g .H + g .T) * 2⁻¹ := by
  rw [lintegral_fintype, Coin.sum_eq, prior_singleton, prior_singleton, add_mul]

/-! ### Census bridge (SSA): Stuart's numbers -/

theorem cellPost_census_heads_A : cellPost prior census heads .A = 2⁻¹ := by
  simp only [cellPost, heads, Measure.restrict_singleton, prior_singleton, census, censusBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_singleton, ↓reduceIte,
    Finset.card_singleton, Nat.cast_one, inv_one, smul_eq_mul, mul_one, Side.sum_eq,
    lintegral_prior, reduceCtorEq, add_zero, Finset.mem_univ, Finset.card_univ, Side.card_eq,
    Nat.cast_ofNat]
  ennreal_arith

theorem cellPost_census_tails_A : cellPost prior census tails .A = 4⁻¹ := by
  simp only [cellPost, tails, Measure.restrict_singleton, prior_singleton, census, censusBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Side.card_eq, Nat.cast_ofNat, smul_eq_mul, Side.sum_eq, lintegral_prior,
    Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one, reduceCtorEq, add_zero]
  ennreal_arith

theorem cellPost_census_tails_B : cellPost prior census tails .B = 4⁻¹ := by
  simp only [cellPost, tails, Measure.restrict_singleton, prior_singleton, census, censusBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_univ, ↓reduceIte,
    Finset.card_univ, Side.card_eq, Nat.cast_ofNat, smul_eq_mul, Side.sum_eq, lintegral_prior,
    Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one, reduceCtorEq, add_zero]
  ennreal_arith

theorem cellPost_census_heads_B : cellPost prior census heads .B = 0 := by
  simp [cellPost, census, censusBridge, occupants, heads]

theorem preLabelPost_census_heads : preLabelPost prior census heads = 2⁻¹ := by
  simp only [preLabelPost, heads, Measure.restrict_singleton, prior_singleton, census,
    censusBridge, occupants, Side.sum_eq, lintegral_smul_measure, lintegral_dirac,
    Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one, reduceCtorEq,
    add_zero, smul_eq_mul, mul_one, lintegral_prior, Finset.mem_univ, Finset.card_univ,
    Side.card_eq, Nat.cast_ofNat]
  ennreal_arith

theorem labelPost_census_A_heads : General.labelPost prior census .A heads = 2 / 3 := by
  simp only [General.labelPost, heads, Measure.restrict_singleton, prior_singleton, census,
    censusBridge, occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_singleton,
    ↓reduceIte, Finset.card_singleton, Nat.cast_one, inv_one, smul_eq_mul, mul_one,
    lintegral_prior, Finset.mem_univ, Finset.card_univ, Side.card_eq, Nat.cast_ofNat]
  ennreal_arith

theorem labelPost_census_B_heads : General.labelPost prior census .B heads = 0 := by
  simp [General.labelPost, census, censusBridge, occupants, heads]

theorem labelProb_census_A : labelProb prior census .A = 3 / 4 := by
  simp only [labelProb, cellPost, Measure.restrict_univ, census, censusBridge, occupants,
    lintegral_prior, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
    inv_one, Finset.mem_univ, Finset.card_univ, Side.card_eq, Nat.cast_ofNat, Side.sum_eq,
    reduceCtorEq, add_zero]
  ennreal_arith

theorem labelProb_census_B : labelProb prior census .B = 4⁻¹ := by
  simp only [labelProb, cellPost, Measure.restrict_univ, census, censusBridge, occupants,
    lintegral_prior, Finset.mem_singleton, reduceCtorEq, ↓reduceIte, Finset.mem_univ,
    Finset.card_univ, Side.card_eq, Nat.cast_ofNat, zero_add, Side.sum_eq, Finset.card_singleton,
    Nat.cast_one, inv_one, add_zero]
  ennreal_arith

/-! ### Slot bridge (SIA) -/

theorem cellPost_slot_heads_A : cellPost prior slot heads .A = 3⁻¹ := by
  simp only [cellPost, heads, Measure.restrict_singleton, prior_singleton, slot, addressBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_singleton, ↓reduceIte,
    smul_eq_mul, mul_one, Side.sum_eq, lintegral_prior, reduceCtorEq, add_zero, Finset.mem_univ]
  ennreal_arith

theorem cellPost_slot_tails_A : cellPost prior slot tails .A = 3⁻¹ := by
  simp only [cellPost, tails, Measure.restrict_singleton, prior_singleton, slot, addressBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_univ, ↓reduceIte, smul_eq_mul,
    mul_one, Side.sum_eq, lintegral_prior, Finset.mem_singleton, reduceCtorEq, add_zero]
  ennreal_arith

theorem cellPost_slot_tails_B : cellPost prior slot tails .B = 3⁻¹ := by
  simp only [cellPost, tails, Measure.restrict_singleton, prior_singleton, slot, addressBridge,
    occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_univ, ↓reduceIte, smul_eq_mul,
    mul_one, Side.sum_eq, lintegral_prior, Finset.mem_singleton, reduceCtorEq, add_zero]
  ennreal_arith

theorem cellPost_slot_heads_B : cellPost prior slot heads .B = 0 := by
  simp [cellPost, slot, addressBridge, occupants, heads]

theorem preLabelPost_slot_heads : preLabelPost prior slot heads = 3⁻¹ := by
  simp only [preLabelPost, heads, Measure.restrict_singleton, prior_singleton, slot, addressBridge,
    occupants, Side.sum_eq, lintegral_smul_measure, lintegral_dirac, Finset.mem_singleton,
    ↓reduceIte, reduceCtorEq, add_zero, smul_eq_mul, mul_one, lintegral_prior, Finset.mem_univ]
  ennreal_arith

theorem labelPost_slot_A_heads : General.labelPost prior slot .A heads = 2⁻¹ := by
  simp only [General.labelPost, heads, Measure.restrict_singleton, prior_singleton, slot,
    addressBridge, occupants, lintegral_smul_measure, lintegral_dirac, Finset.mem_singleton,
    ↓reduceIte, smul_eq_mul, mul_one, lintegral_prior, Finset.mem_univ]
  ennreal_arith

theorem labelPost_slot_B_heads : General.labelPost prior slot .B heads = 0 := by
  simp [General.labelPost, slot, addressBridge, occupants, heads]

theorem labelProb_slot_A : labelProb prior slot .A = 2 / 3 := by
  simp only [labelProb, cellPost, Measure.restrict_univ, slot, addressBridge, occupants,
    lintegral_prior, Finset.mem_singleton, ↓reduceIte, Finset.mem_univ, Side.sum_eq, reduceCtorEq,
    add_zero]
  ennreal_arith

theorem labelProb_slot_B : labelProb prior slot .B = 3⁻¹ := by
  simp only [labelProb, cellPost, Measure.restrict_univ, slot, addressBridge, occupants,
    lintegral_prior, Finset.mem_singleton, reduceCtorEq, ↓reduceIte, Finset.mem_univ, zero_add,
    one_mul, Side.sum_eq, add_zero]
  ennreal_arith

/-! ### Any history: before and after the room label -/

section Histories

variable {H : Type*} (K : Side → H → ℝ≥0∞) (h : H)

/-- **Census, before the label**: for any history both copies share, `P(H) = 1/2`. -/
theorem post_census_heads_of_shared {k : ℝ≥0∞} (hk : ∀ r, K r h = k) (hk0 : k ≠ 0)
    (hkt : k ≠ ∞) : General.post prior census K h heads = 2⁻¹ := by
  rw [post_eq_preLabelPost_of_shared prior census K h hk hk0 hkt, preLabelPost_census_heads]

/-- **Census, after seeing room `A`**: for any history only the room-`A` observer can have,
`P(H) = 2/3`. -/
theorem post_census_heads_of_exclusive (hx : Exclusive K .A h) :
    General.post prior census K h heads = 2 / 3 := by
  rw [post_eq_labelPost_of_exclusive prior census K .A h hx, labelPost_census_A_heads]

/-- **Slot, before the label**: for any history both copies share, `P(H) = 1/3`. -/
theorem post_slot_heads_of_shared {k : ℝ≥0∞} (hk : ∀ r, K r h = k) (hk0 : k ≠ 0)
    (hkt : k ≠ ∞) : General.post prior slot K h heads = 3⁻¹ := by
  rw [post_eq_preLabelPost_of_shared prior slot K h hk hk0 hkt, preLabelPost_slot_heads]

/-- **Slot, after seeing room `A`**: for any history only the room-`A` observer can have,
`P(H) = 1/2`. -/
theorem post_slot_heads_of_exclusive (hx : Exclusive K .A h) :
    General.post prior slot K h heads = 2⁻¹ := by
  rw [post_eq_labelPost_of_exclusive prior slot K .A h hx, labelPost_slot_A_heads]

end Histories

/-- A history both copies share (Monday, before the label) and one only the room-`A` copy has
(the label `A`): the hypotheses of the four theorems above are satisfiable. -/
def roomLife : Side → Option Side → ℝ≥0∞
  | _, none => 1
  | r, some r' => if r = r' then 1 else 0

theorem roomLife_shared (r : Side) : roomLife r none = 1 := by cases r <;> rfl

theorem exclusive_roomLife_A : Exclusive roomLife .A (some .A) :=
  ⟨fun o' ho => by cases o' <;> simp_all [roomLife], by simp [roomLife], by simp [roomLife]⟩

example : General.post prior census roomLife none heads = 2⁻¹ :=
  post_census_heads_of_shared roomLife none roomLife_shared one_ne_zero ENNReal.one_ne_top

example : General.post prior census roomLife (some .A) heads = 2 / 3 :=
  post_census_heads_of_exclusive roomLife (some .A) exclusive_roomLife_A

/-! ### No martingale violation within a bridge -/

/-- **Census**: `1/2 = P(A) · 2/3 + P(B) · 0` with `P(A) = 3/4`, `P(B) = 1/4`. -/
theorem preLabelPost_census_heads_eq_average :
    preLabelPost prior census heads =
      labelProb prior census .A * General.labelPost prior census .A heads +
        labelProb prior census .B * General.labelPost prior census .B heads := by
  rw [preLabelPost_eq_sum_labelProb_mul_labelPost prior census (measurable_sel census)
    (fun r => by cases r <;> simp [lintegral_prior, census, censusBridge, occupants, Side.card_eq,
      ENNReal.mul_eq_top]), Side.sum_eq]

/-- **Slot**: `1/3 = P(A) · 1/2 + P(B) · 0` with `P(A) = 2/3`, `P(B) = 1/3`. -/
theorem preLabelPost_slot_heads_eq_average :
    preLabelPost prior slot heads =
      labelProb prior slot .A * General.labelPost prior slot .A heads +
        labelProb prior slot .B * General.labelPost prior slot .B heads := by
  rw [preLabelPost_eq_sum_labelProb_mul_labelPost prior slot (measurable_sel slot)
    (fun r => by cases r <;> simp [lintegral_prior, slot, addressBridge, occupants,
      ENNReal.mul_eq_top]), Side.sum_eq]

/-- The census average with the numbers filled in. -/
theorem census_average_values :
    (2⁻¹ : ℝ≥0∞) = 3 / 4 * (2 / 3) + 4⁻¹ * 0 := by
  have e := preLabelPost_census_heads_eq_average
  rwa [preLabelPost_census_heads, labelProb_census_A, labelProb_census_B,
    labelPost_census_A_heads, labelPost_census_B_heads] at e

/-- The slot average with the numbers filled in. -/
theorem slot_average_values :
    (3⁻¹ : ℝ≥0∞) = 2 / 3 * 2⁻¹ + 3⁻¹ * 0 := by
  have e := preLabelPost_slot_heads_eq_average
  rwa [preLabelPost_slot_heads, labelProb_slot_A, labelProb_slot_B,
    labelPost_slot_A_heads, labelPost_slot_B_heads] at e

end SOA.Duplication
