import SOA.FourWorld

/-!
# Stuart's information criterion (SOA post §1.7.1) on the finite model

**Headline: `cond_law_slot_eq_census`.** Given the coin, the slot bridge (thirder) and the census
bridge (halfer) induce the *same* law on everything else (auxiliary variable, location, stream).
So no property of the law given the coin, informational or otherwise, separates the two
bridges. Stuart's criterion is a statement about *world models*: which variable "A/B" denotes,
and whether it is tied to the agent's identity. Read per problem, it matches his verdicts
(`criterion_per_problem`); it does not decide between bridges within one world model.

The post (edit of 2026-11-30) ends §1.7.1 with: "In terms of information theory, in Sleeping
Beauty, both T/H and A/B always provide relevant information about the agent's properties,
while in the Sailor's Child, A/B is irrelevant given T."

The model of `SOA/FourWorld.lean` has three random variables, which the post writes with two letters:

* `C`, the coin (`coinV`);
* `G`, the auxiliary world variable (`auxV`): the room heads-Beauty is created in, or the port
  that comes first in the guide;
* `X`, the location of the observer whose stream the bridge outputs (`locV`): "I am in room /
  city `X`". On heads `X = G` on every run that outputs a stream; on tails it is set by the
  bridge.

together with the observer's stream `S` (`streamV`). `law b K` is the `P_L`-weight of these four
variables for the bridge `b` and the life kernel `K`, as a finite measure. Conditional
independence given `C = c` is Mathlib's `IndepFun` under the conditional measure
`(law b K)[|C = c]`.

**Per-problem reading.** In Beauty, Stuart's "A/B given T" is *which agent she is*, i.e. `X`;
the variable `G` on tails is a dummy introduced by the model, and the world model that ties
"A/B" to the agent identifies `X` with `G`: that is the bridge `tracking`. In the Sailor's
Child "A/B" is `G`, the port order, and the bridge is `slot`. With these readings `G` is
relevant given tails in Beauty and the answer is `1/2`, irrelevant given tails for the Sailor
and the answer is `1/3`, as Stuart says (`criterion_per_problem`). Taking "A/B" to be `G` in
*both* problems (reading 1 below) the criterion holds for slot and census alike.

## Main results

* `gIrrelevant_iff`: `G ⊥ (X, S) | C = c` is the 2×2 rank condition on the weights.
* Reading "A/B = G": `gIrrelevant_slot_tails`, `gIrrelevant_census_tails` (it holds for both
  bridges, for every kernel), `gIrrelevant_congr` with `slot_condLaw_eq_census` (slot and census
  have proportional laws given each coin value, so *no* criterion on the conditional law given
  the coin separates them), `not_gIrrelevant_tracking_tails` (it fails for a bridge that reads
  `G`; so it is not true "under every bridge").
* The answers nevertheless differ (`SOA.labelPost_slot`, `SOA.labelPost_census`); and the halfer
  bridge
  `tracking`, under which `G` *is* relevant given tails, gives the same `1/2` as `census`
  (`labelPost_tracking`). The criterion is neither necessary nor sufficient for the halfer answer.
* Reading "A/B = X": `locUncertain_of_shared` (before the room label the stream does not fix
  `X`), `not_locUncertain_of_exclusive` (once the history is `A`-only, as in §1.8 from the
  start and in the Sailor's Child, it does, under every bridge). This reading puts §1.8 with the
  Sailor's Child, while `SOA.post_eq_post_of_A_history` shows §1.8 and the Sailor's Child get the
      same
  answer under any one bridge (`early_label_eq_sailor`).
* What separates `slot` from `census` is whether existence is informative about the coin:
  `labelPost_eq_existMass_div` (for symmetric bridges `labelPost b = P(C = H | the bridge outputs a
  stream)`), `labelPost_eq_half_iff_existMass_eq`, `existMass_census_heads`,
  `existMass_slot_tails`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SOA

namespace InfoCriterion

/-! ### A general fact: independence on finite discrete spaces -/

theorem indepFun_iff_singleton {Ω β γ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → β) (g : Ω → γ) :
    IndepFun f g μ ↔ ∀ a c, μ (f ⁻¹' {a} ∩ g ⁻¹' {c}) = μ (f ⁻¹' {a}) * μ (g ⁻¹' {c}) := by
  have hf : Measurable f := .of_discrete
  have hg : Measurable g := .of_discrete
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.ext_iff_singleton, Prod.forall]
  refine forall_congr' fun a => forall_congr' fun c => ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply (hf.prodMk hg) ((measurableSet_singleton a).prod (measurableSet_singleton c)),
    Measure.map_apply hf (measurableSet_singleton a),
    Measure.map_apply hg (measurableSet_singleton c),
    Set.mk_preimage_prod]

/-- `Z⁻¹a = Z⁻¹b · Z⁻¹d ↔ aZ = bd` for `Z ≠ 0, ∞`. -/
theorem inv_mul_eq_iff {Z a b d : ℝ≥0∞} (h0 : Z ≠ 0) (ht : Z ≠ ∞) :
    Z⁻¹ * a = Z⁻¹ * b * (Z⁻¹ * d) ↔ a * Z = b * d := by
  have hZ : Z⁻¹ * Z = 1 := ENNReal.inv_mul_cancel h0 ht
  have hZZ : Z * Z ≠ 0 := mul_ne_zero h0 h0
  have hZZt : Z * Z ≠ ∞ := ENNReal.mul_ne_top ht ht
  have e1 : Z⁻¹ * a * (Z * Z) = a * Z := by
    calc Z⁻¹ * a * (Z * Z) = a * Z * (Z⁻¹ * Z) := by ring
      _ = a * Z := by rw [hZ, mul_one]
  have e2 : Z⁻¹ * b * (Z⁻¹ * d) * (Z * Z) = b * d := by
    calc Z⁻¹ * b * (Z⁻¹ * d) * (Z * Z) = b * d * ((Z⁻¹ * Z) * (Z⁻¹ * Z)) := by ring
      _ = b * d := by rw [hZ, mul_one, mul_one]
  rw [← e1, ← e2]
  exact (ENNReal.mul_left_inj hZZ hZZt).symm

/-- Rank-one criterion: a real table `m g y` with nonzero total is
the product of its margins (divided by the total) iff all its 2×2 minors vanish. -/
theorem margins_iff_cross {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ)
    (hZ : ∑ g, ∑ y, m g y ≠ 0) :
    (∀ g y, m g y * (∑ g', ∑ y', m g' y') = (∑ y', m g y') * ∑ g', m g' y) ↔
      ∀ g g' y y', m g y * m g' y' = m g y' * m g' y := by
  set Z := ∑ g, ∑ y, m g y
  constructor
  · intro h g g' y y'
    have e : ∀ g y, m g y = (∑ y', m g y') * (∑ g', m g' y) / Z := fun g y => by
      rw [eq_div_iff hZ, h]
    rw [e g y, e g' y', e g y', e g' y]
    ring
  · intro h g y
    calc m g y * Z = ∑ g', ∑ y', m g y * m g' y' := by
          simp only [Z, Finset.mul_sum]
      _ = ∑ g', ∑ y', m g y' * m g' y := by simp only [h]
      _ = (∑ y', m g y') * ∑ g', m g' y := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]

/-! ### The joint law of coin, auxiliary variable, location and stream -/

variable {Hist : Type} [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist]

/-- Outcomes: `(C, G, (X, S))`. -/
abbrev Outcome (Hist : Type) := Coin × Side × (Side × Hist)

/-- The coin `C`. -/
def coinV (ω : Outcome Hist) : Coin := ω.1
/-- The auxiliary world variable `G` (heads room / first port). -/
def auxV (ω : Outcome Hist) : Side := ω.2.1
/-- The location `X` of the observer whose stream is output. -/
def locV (ω : Outcome Hist) : Side := ω.2.2.1
/-- The output stream `S`. -/
def streamV (ω : Outcome Hist) : Hist := ω.2.2.2
/-- What the agent is: her location and her stream. -/
def agentV (ω : Outcome Hist) : Side × Hist := ω.2.2

/-- `P_L`-weight of: world `(c, g)` (prior `1/4`), the bridge outputs the stream of the
observer at `x` (who must exist), and that stream is `s`. -/
def mass (b : Bridge) (K : Side → Hist → ℚ) (ω : Outcome Hist) : ℚ :=
  1 / 4 * (if occupied ⟨ω.1, ω.2.1⟩ ω.2.2.1 then b.sel ⟨ω.1, ω.2.1⟩ ω.2.2.1 else 0) *
    K ω.2.2.1 ω.2.2.2

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
/-- The model of `SOA/FourWorld.lean` is the `(C, G)`-marginal of `mass`: `weight` sums `mass` over the
location. -/
theorem weight_eq_sum_mass (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (c : Coin) (g : Side) :
    weight b K h ⟨c, g⟩ = ∑ x, mass b K (c, g, (x, h)) := by
  rw [Side.sum_eq]
  simp only [weight, mass]
  split_ifs <;> ring

/-- The joint law as a finite measure on outcomes. -/
noncomputable def law (b : Bridge) (K : Side → Hist → ℚ) : Measure (Outcome Hist) :=
  ∑ ω, ENNReal.ofReal (mass b K ω) • Measure.dirac ω

theorem law_apply (b : Bridge) (K : Side → Hist → ℚ) (s : Set (Outcome Hist)) :
    law b K s = ∑ ω, s.indicator (fun ω => ENNReal.ofReal (mass b K ω)) ω := by
  simp only [law, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ s <;> simp [hω]

instance (b : Bridge) (K : Side → Hist → ℚ) : IsFiniteMeasure (law b K) :=
  ⟨by
    rw [law_apply]
    exact ENNReal.sum_lt_top.2 fun ω _ => by simp⟩

/-- **`G` carries no information about the agent given `C = c`**: `G ⊥ (X, S) | C = c`. -/
def GIrrelevant (b : Bridge) (K : Side → Hist → ℚ) (c : Coin) : Prop :=
  IndepFun auxV agentV ((law b K)[|coinV ⁻¹' {c}])

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
theorem mass_nonneg {b : Bridge} {K : Side → Hist → ℚ} (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (ω : Outcome Hist) : 0 ≤ mass b K ω := by
  unfold mass
  have := hb ⟨ω.1, ω.2.1⟩ ω.2.2.1
  have := hK ω.2.2.1 ω.2.2.2
  split_ifs <;> positivity

/-- The weight of `(c, g, y)` as a real number. -/
def massR (b : Bridge) (K : Side → Hist → ℚ) (c : Coin) (g : Side) (y : Side × Hist) : ℝ :=
  mass b K (c, g, y)

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
theorem massR_nonneg {b : Bridge} {K : Side → Hist → ℚ} (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (g : Side) (y : Side × Hist) : 0 ≤ massR b K c g y := by
  unfold massR; exact_mod_cast mass_nonneg hb hK _

/-- The law of `{C = c, P(G, (X, S))}`. -/
theorem law_coin_and (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (P : Side → Side × Hist → Prop) [∀ g y, Decidable (P g y)] :
    law b K {ω | ω.1 = c ∧ P ω.2.1 ω.2.2} =
      ENNReal.ofReal (∑ g, ∑ y, if P g y then massR b K c g y else 0) := by
  rw [law_apply, ENNReal.ofReal_sum_of_nonneg (fun g _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact massR_nonneg hb hK _ _ _
    · exact le_rfl)]
  rw [Fintype.sum_prod_type, Coin.sum_eq]
  have hzero : ∀ c' : Coin, c' ≠ c → ∑ y : Side × (Side × Hist),
      {ω : Outcome Hist | ω.1 = c ∧ P ω.2.1 ω.2.2}.indicator
        (fun ω => ENNReal.ofReal (mass b K ω)) (c', y) = 0 := fun c' hc' =>
    Finset.sum_eq_zero fun y _ => Set.indicator_of_notMem (by simp [hc']) _
  have hmain : ∑ y : Side × (Side × Hist),
      {ω : Outcome Hist | ω.1 = c ∧ P ω.2.1 ω.2.2}.indicator
        (fun ω => ENNReal.ofReal (mass b K ω)) (c, y) =
      ∑ g, ENNReal.ofReal (∑ y, if P g y then massR b K c g y else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => by
      split_ifs
      · exact massR_nonneg hb hK _ _ _
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hP : P g y
    · rw [Set.indicator_of_mem (by simp [hP]), ite_eq_left hP, massR]
    · rw [Set.indicator_of_notMem (by simp [hP]), ite_eq_right hP, ENNReal.ofReal_zero]
  cases c
  · rw [hmain, hzero .T (by decide), add_zero]
  · rw [hmain, hzero .H (by decide), zero_add]

/-- **`G ⊥ (X, S) | C = c` is the vanishing of the 2×2 minors of the weights.** -/
theorem gIrrelevant_iff (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (hpos : ∑ g, ∑ y, mass b K (c, g, y) ≠ 0) :
    GIrrelevant b K c ↔ ∀ g g' y y',
      mass b K (c, g, y) * mass b K (c, g', y') = mass b K (c, g, y') * mass b K (c, g', y) := by
  classical
  let m := massR b K c
  have hm0 : ∀ g y, 0 ≤ m g y := massR_nonneg hb hK c
  have hs : MeasurableSet (coinV ⁻¹' {c} : Set (Outcome Hist)) := .of_discrete
  have hset_s : (coinV ⁻¹' {c} : Set (Outcome Hist)) = {ω | ω.1 = c ∧ True} := by
    ext ω; simp [coinV]
  have hZ : law b K (coinV ⁻¹' {c}) = ENNReal.ofReal (∑ g, ∑ y, m g y) := by
    rw [hset_s, law_coin_and b K hb hK c (fun _ _ => True)]
    simp only [ite_true, m]
  have hZr : (∑ g, ∑ y, m g y) ≠ 0 := by
    simp only [m, massR]; exact_mod_cast hpos
  have hZpos : 0 < ∑ g, ∑ y, m g y :=
    lt_of_le_of_ne (Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun y _ => hm0 g y)
      (Ne.symm hZr)
  have hZ0 : law b K (coinV ⁻¹' {c}) ≠ 0 := by
    rw [hZ]; exact ENNReal.ofReal_pos.2 hZpos |>.ne'
  have hZt : law b K (coinV ⁻¹' {c}) ≠ ∞ := measure_ne_top _ _
  have : IsProbabilityMeasure ((law b K)[|coinV ⁻¹' {c}]) := cond_isProbabilityMeasure hZ0
  rw [GIrrelevant, indepFun_iff_singleton]
  simp only [cond_apply hs]
  simp only [inv_mul_eq_iff hZ0 hZt]
  have e1 : ∀ g y, law b K (coinV ⁻¹' {c} ∩ (auxV ⁻¹' {g} ∩ agentV ⁻¹' {y})) =
      ENNReal.ofReal (m g y) := fun g y => by
    have : (coinV ⁻¹' {c} ∩ (auxV ⁻¹' {g} ∩ agentV ⁻¹' {y}) : Set (Outcome Hist)) =
        {ω | ω.1 = c ∧ (ω.2.1 = g ∧ ω.2.2 = y)} := by
      ext ω; simp [coinV, auxV, agentV]
    rw [this, law_coin_and b K hb hK c (fun g' y' => g' = g ∧ y' = y)]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, m]
  have e2 : ∀ g, law b K (coinV ⁻¹' {c} ∩ auxV ⁻¹' {g}) = ENNReal.ofReal (∑ y, m g y) :=
    fun g => by
    have : (coinV ⁻¹' {c} ∩ auxV ⁻¹' {g} : Set (Outcome Hist)) =
        {ω | ω.1 = c ∧ (ω.2.1 = g ∧ True)} := by
      ext ω; simp [coinV, auxV]
    rw [this, law_coin_and b K hb hK c (fun g' _ => g' = g ∧ True)]
    simp only [and_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, m]
  have e3 : ∀ y, law b K (coinV ⁻¹' {c} ∩ agentV ⁻¹' {y}) = ENNReal.ofReal (∑ g, m g y) :=
    fun y => by
    have : (coinV ⁻¹' {c} ∩ agentV ⁻¹' {y} : Set (Outcome Hist)) =
        {ω | ω.1 = c ∧ (True ∧ ω.2.2 = y)} := by
      ext ω; simp [coinV, agentV]
    rw [this, law_coin_and b K hb hK c (fun _ y' => True ∧ y' = y)]
    rw [Finset.sum_comm]
    simp only [true_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, m]
  simp only [e1, e2, e3, hZ]
  have key : ∀ g y, (ENNReal.ofReal (m g y) * ENNReal.ofReal (∑ g, ∑ y, m g y) =
      ENNReal.ofReal (∑ y', m g y') * ENNReal.ofReal (∑ g', m g' y)) ↔
      m g y * (∑ g, ∑ y, m g y) = (∑ y', m g y') * ∑ g', m g' y := fun g y => by
    rw [← ENNReal.ofReal_mul (hm0 g y), ← ENNReal.ofReal_mul
      (Finset.sum_nonneg fun y _ => hm0 g y), ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (hm0 g y) hZpos.le)
      (mul_nonneg (Finset.sum_nonneg fun y _ => hm0 g y) (Finset.sum_nonneg fun g _ => hm0 g y))]
  simp only [key]
  rw [margins_iff_cross m hZr]
  simp only [m, massR]
  norm_cast


/-! ### Reading 1: "A/B" is the auxiliary variable `G` -/

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
theorem mass_tails (b : Bridge) (K : Side → Hist → ℚ) (g x : Side) (s : Hist) :
    mass b K (.T, g, (x, s)) = 1 / 4 * b.sel ⟨.T, g⟩ x * K x s := by
  simp [mass, occupied]

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
theorem mass_heads (b : Bridge) (K : Side → Hist → ℚ) (g x : Side) (s : Hist) :
    mass b K (.H, g, (x, s)) = if g = x then 1 / 4 * b.sel ⟨.H, g⟩ x * K x s else 0 := by
  simp only [mass, occupied]
  split_ifs <;> ring

/-- A bridge is *blind to `G` on tails* if its tails selection does not read the auxiliary
variable. The tails world itself does not depend on `G`, so every bridge that only looks at
the world's occupants is blind; `slot` and `census` are. -/
def TailsBlind (b : Bridge) : Prop := ∀ x, b.sel ⟨.T, .A⟩ x = b.sel ⟨.T, .B⟩ x

theorem tailsBlind_slot : TailsBlind slot := fun _ => rfl
theorem tailsBlind_census : TailsBlind census := fun _ => rfl

/-- Under a `G`-blind bridge, `G ⊥ (X, S) | C = T`, for every life kernel. -/
theorem gIrrelevant_tails_of_tailsBlind (b : Bridge) (K : Side → Hist → ℚ)
    (hb : ∀ w x, 0 ≤ b.sel w x) (hK : ∀ x s, 0 ≤ K x s)
    (hpos : ∑ g, ∑ y, mass b K (.T, g, y) ≠ 0) (hblind : TailsBlind b) :
    GIrrelevant b K .T := by
  rw [gIrrelevant_iff b K hb hK .T hpos]
  have e : ∀ g x s, mass b K (.T, g, (x, s)) = 1 / 4 * b.sel ⟨.T, .A⟩ x * K x s := by
    intro g x s
    rw [mass_tails]
    cases g
    · rfl
    · rw [hblind]
  rintro g g' ⟨x, s⟩ ⟨x', s'⟩
  rw [e, e, e, e]
  ring

omit [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
/-- Total tails weight under `slot` or `census`: both select each tails occupant with `1/2`. -/
theorem sum_mass_tails_half (b : Bridge) (hb : ∀ g x, b.sel ⟨.T, g⟩ x = 1 / 2)
    (K : Side → Hist → ℚ) :
    ∑ g, ∑ y, mass b K (.T, g, y) = 1 / 4 * ∑ x, ∑ s, K x s := by
  simp only [Fintype.sum_prod_type, mass_tails, hb, Side.sum_eq, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

/-- **Reading 1 holds for the thirder bridge.** -/
theorem gIrrelevant_slot_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hK0 : ∑ x, ∑ s, K x s ≠ 0) : GIrrelevant slot K .T :=
  gIrrelevant_tails_of_tailsBlind slot K (fun _ _ => by norm_num [slot]) hK
    (by rw [sum_mass_tails_half slot (fun _ _ => rfl)]; exact mul_ne_zero (by norm_num) hK0)
    tailsBlind_slot

/-- **Reading 1 holds for the halfer bridge too.** -/
theorem gIrrelevant_census_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hK0 : ∑ x, ∑ s, K x s ≠ 0) : GIrrelevant census K .T :=
  gIrrelevant_tails_of_tailsBlind census K
    (fun w _ => by cases h : w.coin <;> simp [census, h]) hK
    (by rw [sum_mass_tails_half census (fun _ _ => rfl)]; exact mul_ne_zero (by norm_num) hK0)
    tailsBlind_census

/-- On heads `G` is who exists, so it is relevant to the agent under any bridge that outputs
both possible heads occupants, as soon as the two occupants' lives have some support. -/
theorem not_gIrrelevant_heads (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (hpos : ∑ g, ∑ y, mass b K (.H, g, y) ≠ 0)
    (hA : b.sel ⟨.H, .A⟩ .A ≠ 0) (hB : b.sel ⟨.H, .B⟩ .B ≠ 0) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) : ¬ GIrrelevant b K .H := by
  rw [gIrrelevant_iff b K hb hK .H hpos]
  intro h
  have := h .A .B (.A, s) (.B, s')
  simp only [mass_heads, ite_true, reduceCtorEq, ite_false, mul_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hs)
    (mul_ne_zero (mul_ne_zero (by norm_num) hB) hs') this

/-- The bridge that *reads* `G` on tails: it outputs the observer in room `G` in every world.
This is the §1.6.1 reading "given `T`, `A` vs `B` is the uncertainty about which of the two
agents they are": it identifies the location `X` with the auxiliary variable `G`. -/
def tracking : Bridge := ⟨fun w x => if x = w.aux then 1 else 0⟩

theorem tracking_symmetric : tracking.Symmetric := by
  intro c s r
  cases s <;> cases r <;> rfl

theorem labelPost_tracking : labelPost tracking = 1 / 2 := by
  norm_num [labelPost, sHA, sTA, sTB, tracking]

/-- **Reading 1 is not bridge-independent.** Under `tracking`, `G` is relevant given tails.
So "the tails world does not depend on `G`" does not make `G` irrelevant to the agent under
every bridge; it does under every `G`-blind bridge. -/
theorem not_gIrrelevant_tracking_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hpos : ∑ g, ∑ y, mass tracking K (.T, g, y) ≠ 0) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) : ¬ GIrrelevant tracking K .T := by
  rw [gIrrelevant_iff tracking K (fun _ _ => by simp only [tracking]; split_ifs <;> norm_num) hK
    .T hpos]
  intro h
  have := h .A .B (.A, s) (.B, s')
  simp only [mass_tails, tracking, ite_true, reduceCtorEq, ite_false, mul_zero, zero_mul,
    mul_one] at this
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (mul_ne_zero (by norm_num) hs') this

/-! ### No criterion on the law given the coin separates `slot` from `census` -/

omit [Fintype Hist] [MeasurableSpace Hist] [MeasurableSingletonClass Hist] in
/-- `slot` spends half its heads weight on the empty room; given the coin, its law is the
census law. -/
theorem mass_slot (K : Side → Hist → ℚ) (ω : Outcome Hist) :
    mass slot K ω = (match ω.1 with | .H => 1 / 2 | .T => 1) * mass census K ω := by
  obtain ⟨c, g, x, s⟩ := ω
  cases c <;> simp only [mass, slot, census] <;> split_ifs <;> ring

/-- **The conditional law of `(G, X, S)` given the coin is the same under `slot` and `census`**,
for every life kernel and every coin value. -/
theorem cond_law_slot_eq_census (K : Side → Hist → ℚ) (c : Coin) :
    (law slot K)[|coinV ⁻¹' {c}] = (law census K)[|coinV ⁻¹' {c}] := by
  set l : ℝ≥0∞ := match c with | .H => 2⁻¹ | .T => 1 with hl
  have hl0 : l ≠ 0 := by cases c <;> simp [hl]
  have hlt : l ≠ ∞ := by cases c <;> simp [hl]
  have key : ∀ A : Set (Outcome Hist), A ⊆ coinV ⁻¹' {c} →
      law slot K A = l * law census K A := by
    intro A hA
    rw [law_apply, law_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ A
    · have hc : ω.1 = c := hA hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mass_slot, hc]
      cases c
      · rw [Rat.cast_mul, ENNReal.ofReal_mul (by norm_num)]
        simp [hl, ENNReal.ofReal_inv_of_pos]
      · simp [hl]
    · simp [hω]
  have hs : MeasurableSet (coinV ⁻¹' {c} : Set (Outcome Hist)) := .of_discrete
  ext t _
  rw [cond_apply hs, cond_apply hs, key _ le_rfl, key _ Set.inter_subset_left,
    ENNReal.mul_inv (Or.inl hl0) (Or.inl hlt)]
  calc l⁻¹ * (law census K (coinV ⁻¹' {c}))⁻¹ * (l * law census K (coinV ⁻¹' {c} ∩ t))
      = (l⁻¹ * l) * ((law census K (coinV ⁻¹' {c}))⁻¹ * law census K (coinV ⁻¹' {c} ∩ t)) := by
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hl0 hlt, one_mul]

/-- Hence reading 1 (or any other property of the law given the coin) gives the same verdict for
the two bridges, for every coin value and kernel. -/
theorem gIrrelevant_slot_iff_census (K : Side → Hist → ℚ) (c : Coin) :
    GIrrelevant slot K c ↔ GIrrelevant census K c := by
  rw [GIrrelevant, GIrrelevant, cond_law_slot_eq_census]

/-- **The criterion does not determine the answer.** Both bridges satisfy reading 1 (`G`
irrelevant given tails, relevant given heads), and they answer `1/3` and `1/2`. -/
theorem criterion_does_not_determine_answer (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    {s s' : Hist} (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) (hK0 : ∑ x, ∑ s, K x s ≠ 0) :
    (GIrrelevant slot K .T ∧ ¬ GIrrelevant slot K .H) ∧
      (GIrrelevant census K .T ∧ ¬ GIrrelevant census K .H) ∧
      labelPost slot = 1 / 3 ∧ labelPost census = 1 / 2 := by
  have hcH : ∑ g, ∑ y, mass census K (.H, g, y) ≠ 0 := by
    simp only [Fintype.sum_prod_type, mass_heads, census, Side.sum_eq, reduceCtorEq, ite_true,
      ite_false, add_zero, zero_add, ← Finset.mul_sum, ← Finset.sum_add_distrib]
    intro h0
    apply hK0
    simp only [Side.sum_eq]
    linear_combination 4 * h0
  have hsH : ∑ g, ∑ y, mass slot K (.H, g, y) ≠ 0 := by
    simp only [mass_slot]
    simp only [← Finset.mul_sum]
    exact mul_ne_zero (by norm_num) hcH
  refine ⟨⟨gIrrelevant_slot_tails K hK hK0, ?_⟩, ⟨gIrrelevant_census_tails K hK hK0, ?_⟩,
    labelPost_slot, labelPost_census⟩
  · exact not_gIrrelevant_heads slot K (fun _ _ => by norm_num [slot]) hK hsH
      (by norm_num [slot]) (by norm_num [slot]) hs hs'
  · exact not_gIrrelevant_heads census K (fun w _ => by cases h : w.coin <;> simp [census, h])
      hK hcH (by norm_num [census]) (by norm_num [census]) hs hs'

/-! ### Per-problem reading -/

/-- **Read per problem, the criterion matches Stuart.** Beauty, with "A/B" the agent's identity
(the world model `tracking`, in which `X = G`): `A/B` is relevant given tails and the answer is
`1/2`. The Sailor's Child, with "A/B" the port order (`slot`): irrelevant given tails, answer
`1/3`. -/
theorem criterion_per_problem (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) (hK0 : ∑ x, ∑ s, K x s ≠ 0)
    (hpos : ∑ g, ∑ y, mass tracking K (.T, g, y) ≠ 0) :
    (¬ GIrrelevant tracking K .T ∧ labelPost tracking = 1 / 2) ∧
      (GIrrelevant slot K .T ∧ labelPost slot = 1 / 3) :=
  ⟨⟨not_gIrrelevant_tracking_tails K hK hpos hs hs', labelPost_tracking⟩,
    ⟨gIrrelevant_slot_tails K hK hK0, labelPost_slot⟩⟩

/-! ### Reading 2: "A/B" is the location `X` -/

/-- Given tails and the agent's stream `s`, both locations keep positive weight: the stream does
not tell the agent which room she is in. -/
def LocUncertain (b : Bridge) (K : Side → Hist → ℚ) (s : Hist) : Prop :=
  ∀ x, law b K {ω | ω.1 = .T ∧ ω.2.2 = (x, s)} ≠ 0

theorem law_tails_loc (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (x : Side) (s : Hist) :
    law b K {ω | ω.1 = .T ∧ ω.2.2 = (x, s)} =
      ENNReal.ofReal (∑ g, (mass b K (.T, g, (x, s)) : ℝ)) := by
  classical
  rw [law_coin_and b K hb hK .T (fun _ y => y = (x, s))]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, massR]

/-- Before the room label (`K A s = K B s > 0`), under `slot` or `census`, the location is
uncertain given tails. -/
theorem locUncertain_of_shared (b : Bridge) (hb : ∀ g x, b.sel ⟨.T, g⟩ x = 1 / 2)
    (hb0 : ∀ w x, 0 ≤ b.sel w x) (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) (s : Hist)
    (hs : ∀ x, K x s ≠ 0) : LocUncertain b K s := by
  intro x
  rw [law_tails_loc b K hb0 hK, Side.sum_eq, mass_tails, mass_tails, hb .A, hb .B]
  refine (ENNReal.ofReal_pos.2 ?_).ne'
  have : 0 < K x s := lt_of_le_of_ne (hK x s) (Ne.symm (hs x))
  push_cast
  positivity

/-- With an `A`-only stream (§1.8 from the start; the Sailor's Child), the stream fixes the
location under *every* bridge. -/
theorem not_locUncertain_of_exclusive (b : Bridge) (hb : ∀ w x, 0 ≤ b.sel w x)
    (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) (s : Hist) (hB : K .B s = 0) :
    ¬ LocUncertain b K s := by
  intro h
  apply h .B
  rw [law_tails_loc b K hb hK, Side.sum_eq, mass_tails, mass_tails, hB]
  simp

/-- **Reading 2 puts §1.8 with the Sailor's Child, and under any one bridge they get the same
answer.** For any bridge, any `A`-only history of Beauty told her room before validation
(`K₁`, §1.8) and any `A`-only history of the Amsterdam child (`K₂`): neither stream leaves the
location uncertain, and the posteriors on heads coincide (`SOA.post_eq_post_of_A_history`). Stuart's
§1.8 halfer verdict and §1.7.1 thirder verdict therefore cannot both follow from one bridge;
reading 2 sides with neither by itself. -/
theorem early_label_eq_sailor (b : Bridge) (hb : ∀ w x, 0 ≤ b.sel w x)
    {H₁ H₂ : Type} [Fintype H₁] [MeasurableSpace H₁] [MeasurableSingletonClass H₁]
    [Fintype H₂] [MeasurableSpace H₂] [MeasurableSingletonClass H₂]
    (K₁ : Side → H₁ → ℚ) (K₂ : Side → H₂ → ℚ) (hK₁ : ∀ x s, 0 ≤ K₁ x s)
    (hK₂ : ∀ x s, 0 ≤ K₂ x s) (h₁ : H₁) (h₂ : H₂) (hB₁ : K₁ .B h₁ = 0) (hA₁ : K₁ .A h₁ ≠ 0)
    (hB₂ : K₂ .B h₂ = 0) (hA₂ : K₂ .A h₂ ≠ 0) :
    ¬ LocUncertain b K₁ h₁ ∧ ¬ LocUncertain b K₂ h₂ ∧ post b K₁ h₁ = post b K₂ h₂ :=
  ⟨not_locUncertain_of_exclusive b hb K₁ hK₁ h₁ hB₁,
    not_locUncertain_of_exclusive b hb K₂ hK₂ h₂ hB₂,
    post_eq_post_of_A_history hb hK₁ hK₂ hB₁ hA₁ hB₂ hA₂⟩

/-! ### What does separate the bridges: existence is informative about the coin -/

/-- `P_L(C = c ∧ the bridge outputs an experimental stream)`. -/
def existMass (b : Bridge) (c : Coin) : ℚ :=
  ∑ g, ∑ x, 1 / 4 * (if occupied ⟨c, g⟩ x then b.sel ⟨c, g⟩ x else 0)

theorem existMass_heads (b : Bridge) (hs : b.Symmetric) : existMass b .H = 1 / 2 * sHA b := by
  have e1 : b.sel ⟨.H, .B⟩ .B = b.sel ⟨.H, .A⟩ .A := hs .H .A .A
  simp only [existMass, Side.sum_eq, occupied, sHA, reduceCtorEq, ite_true, ite_false, e1]
  ring

theorem existMass_tails (b : Bridge) (hs : b.Symmetric) :
    existMass b .T = 1 / 2 * (sTA b + sTB b) := by
  have e2 : b.sel ⟨.T, .A⟩ .B = b.sel ⟨.T, .B⟩ .A := hs .T .B .A
  have e3 : b.sel ⟨.T, .B⟩ .B = b.sel ⟨.T, .A⟩ .A := hs .T .A .A
  simp only [existMass, Side.sum_eq, occupied, sTA, sTB, ite_true, e2, e3]
  ring

/-- For a symmetric bridge the answer is `P(C = H | the bridge outputs a stream)`. -/
theorem labelPost_eq_existMass_div (b : Bridge) (hs : b.Symmetric) :
    labelPost b = existMass b .H / (existMass b .H + existMass b .T) := by
  rw [existMass_heads b hs, existMass_tails b hs, labelPost,
    show 1 / 2 * sHA b + 1 / 2 * (sTA b + sTB b) = 1 / 2 * (sHA b + sTA b + sTB b) by ring,
    mul_div_mul_left _ _ (by norm_num)]

/-- **The halfer bridges are exactly those for which existence says nothing about the coin.** -/
theorem labelPost_eq_half_iff_existMass_eq (b : Bridge) (hs : b.Symmetric)
    (hpos : 0 < existMass b .H + existMass b .T) :
    labelPost b = 1 / 2 ↔ existMass b .H = existMass b .T := by
  rw [labelPost_eq_existMass_div b hs, div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

theorem existMass_census_heads : existMass census .H = existMass census .T := by
  rw [existMass_heads _ census_symmetric, existMass_tails _ census_symmetric]
  norm_num [sHA, sTA, sTB, census]

theorem existMass_slot_tails : existMass slot .T = 2 * existMass slot .H := by
  rw [existMass_heads _ slot_symmetric, existMass_tails _ slot_symmetric]
  norm_num [sHA, sTA, sTB, slot]

/-! ### Instances -/

/-- Beauty before the plaque: both observers' streams are the same fair bit. -/
def sharedLife : Side → Bool → ℚ := fun _ _ => 1 / 2

/-- Divergent lives (Sailor's Child, or §1.8): `A` sees `true`, `B` sees `false`. -/
def divergentLife : Side → Bool → ℚ := fun x s => if (x = .A) = (s = true) then 1 else 0

theorem sum_sharedLife : ∑ x, ∑ s, sharedLife x s = 2 := by
  simp only [sharedLife, Side.sum_eq, Fintype.sum_bool]; norm_num

theorem sum_divergentLife : ∑ x, ∑ s, divergentLife x s = 2 := by
  simp only [divergentLife, Side.sum_eq, Fintype.sum_bool]; norm_num

example : (GIrrelevant slot sharedLife .T ∧ ¬ GIrrelevant slot sharedLife .H) ∧
    (GIrrelevant census sharedLife .T ∧ ¬ GIrrelevant census sharedLife .H) ∧
    labelPost slot = 1 / 3 ∧ labelPost census = 1 / 2 :=
  criterion_does_not_determine_answer sharedLife (fun _ _ => by norm_num [sharedLife])
    (s := true) (s' := true) (by norm_num [sharedLife]) (by norm_num [sharedLife])
    (by rw [sum_sharedLife]; norm_num)

example : GIrrelevant census divergentLife .T ∧ ¬ GIrrelevant tracking divergentLife .T := by
  refine ⟨gIrrelevant_census_tails _ (fun x s => by unfold divergentLife; split_ifs <;> norm_num)
    (by rw [sum_divergentLife]; norm_num), ?_⟩
  refine not_gIrrelevant_tracking_tails _
    (fun x s => by unfold divergentLife; split_ifs <;> norm_num) ?_ (s := true) (s' := false)
    (by norm_num [divergentLife]) (by norm_num [divergentLife])
  simp only [Fintype.sum_prod_type, mass_tails, tracking, Side.sum_eq, divergentLife]
  norm_num

example : LocUncertain census sharedLife true ∧ ¬ LocUncertain census divergentLife true :=
  ⟨locUncertain_of_shared census (fun _ _ => rfl)
      (fun w _ => by cases h : w.coin <;> simp [census, h]) sharedLife
      (fun _ _ => by norm_num [sharedLife]) true (fun _ => by norm_num [sharedLife]),
    not_locUncertain_of_exclusive census (fun w _ => by cases h : w.coin <;> simp [census, h])
      divergentLife (fun x s => by unfold divergentLife; split_ifs <;> norm_num) true
      (by norm_num [divergentLife])⟩


/-! ### Deprecated names -/

@[deprecated tailsBlind_slot (since := "2026-11-30")]
alias slot_tailsBlind := tailsBlind_slot
@[deprecated tailsBlind_census (since := "2026-11-30")]
alias census_tailsBlind := tailsBlind_census
@[deprecated gIrrelevant_slot_tails (since := "2026-11-30")]
alias slot_gIrrelevant_tails := gIrrelevant_slot_tails
@[deprecated gIrrelevant_census_tails (since := "2026-11-30")]
alias census_gIrrelevant_tails := gIrrelevant_census_tails
@[deprecated labelPost_tracking (since := "2026-11-30")]
alias tracking_post := labelPost_tracking
@[deprecated not_gIrrelevant_tracking_tails (since := "2026-11-30")]
alias tracking_not_gIrrelevant_tails := not_gIrrelevant_tracking_tails
@[deprecated labelPost_eq_existMass_div (since := "2026-11-30")]
alias labelPost_eq_existence := labelPost_eq_existMass_div
@[deprecated labelPost_eq_half_iff_existMass_eq (since := "2026-11-30")]
alias halfer_iff_existence_uninformative := labelPost_eq_half_iff_existMass_eq
@[deprecated existMass_census_heads (since := "2026-11-30")]
alias census_existence_uninformative := existMass_census_heads
@[deprecated existMass_slot_tails (since := "2026-11-30")]
alias slot_existence_informative := existMass_slot_tails

end InfoCriterion

end SOA
