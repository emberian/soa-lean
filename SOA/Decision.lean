import SOA.FourWorld

/-!
# Anthropic decision theory in bridge language

Every existing experimental observer is offered the same bet, and the copies' decisions are
linked: copies in the same situation take the same action. We compare two ways of evaluating
the bet.

* **Egoistic, stream-centred.** The agent conditions `P_L` on its own stream and takes the
  expected payoff *to itself* under the bridge's posterior (`General.postExpect`,
  `SOA.postEV`).
* **World prior plus a utility over copies.** No anthropic update: the world prior `μ`, and
  either the **total** payoff summed over all existing copies (`General.totalValue`,
  `SOA.totalEV`) or the **average** payoff over existing copies (`General.averageValue`,
  `SOA.averageEV`).

## Main results

General setting (any world measure, finitely many candidate observers, reference class `R`):

* `General.postExpect_of_shared`: for a history every candidate observer shares (the linked
  situation), the egoistic expectation under any bridge `b` is the world-prior expectation of
  the payoff summed over copies with weights `b.sel w o` (`General.careValue`), normalised. The
  bridge weights *are* the weights a world-prior agent puts on its copies.
* `General.careValue_addressBridge`, `General.careValue_censusBridge`: for the fixed-address
  (SIA) bridge these weights give the total payoff; for the census (SSA) bridge, the average.
* `General.egoAccepts_addressBridge_iff_of_shared`,
  `General.egoAccepts_censusBridge_iff_of_shared`: hence the same bets are accepted.
* `General.egoAccepts_iff_of_exclusive_of_symmetric` and its specialisations
  `General.egoAccepts_addressBridge_iff_of_exclusive`,
  `General.egoAccepts_censusBridge_iff_of_exclusive`: the same after the agent learns *which*
  observer it is, provided every observer's position is symmetric with respect to the bet.

Incubator (`SOA/FourWorld.lean`'s four worlds, rational payoffs of either sign):

* `postEV_eq_of_A_history`, `postEV_eq_of_shared`: for every bridge, after or before the room
  label, the egoistic expected payoff of a coin bet is `p·u H + (1-p)·u T` with
  `p = labelPost b`: an egoist bets at the bridge's probability.
* `postEV_slot_of_A_history` (`= (2/3)·totalEV`) and `postEV_census_of_A_history`
  (`= averageEV`), with the order isomorphisms `postEV_slot_lt_iff`, `postEV_census_lt_iff`:
  slot (SIA) egoist ≡ total utilitarian, census (SSA) egoist ≡ average utilitarian.
* `postEV_mix_slot_census_of_A_history`: the `P_L` mixture of the two bridges with code weights
  `a`, `c` is a world-prior agent maximising `a·Total + 2c·Average`.
* `zero_lt_postEV_ticket_iff`: a ticket paying `1` on heads at price `p` is worth buying to an
  egoist exactly when `p < labelPost b`: `1/2` (census, Beauty) and `1/3` (slot, Sailor's child),
  which are Stuart's `1:1` and `1:2` odds.
* `census_accepts_total_rejects`: the bet "win `1` on heads, lose `3/4` on tails" is accepted
  by the egoistic census agent (expected payoff `1/8`) and refused by the total utilitarian
  (expected total `-1/4`): summed over all copies it loses money, which is Signer's worry.

These are the bridge-language versions of the isomorphisms in Armstrong's anthropic decision
theory (S. Armstrong, *Anthropic decision theory*, arXiv:1110.6437, 2011): SIA with linked
decisions corresponds to total utilitarianism, SSA to average utilitarianism.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.General

variable {W O H : Type*} [MeasurableSpace W] [Fintype O]

/-! ## Expected payoffs -/

/-- The egoistic expected payoff: the expectation of a world-dependent payoff `f` (what this
copy receives in world `w`) under the posterior of bridge `b` given the history `h`. -/
noncomputable def postExpect (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ w, (∑ o, b.sel w o * K o h) * f w ∂μ) / joint μ b K h Set.univ

/-- `postExpect` is the expectation for `post`: on an indicator it is the posterior probability. -/
theorem postExpect_indicator_one (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {E : Set W} (hE : MeasurableSet E) :
    postExpect μ b K h (E.indicator 1) = post μ b K h E := by
  rw [postExpect, post, joint, joint, ← lintegral_indicator hE]
  congr 2
  funext w
  by_cases hw : w ∈ E <;> simp [hw]

/-- World-prior value of the payoff `f` summed over copies, copy `o` in world `w` weighted by
the bridge weight `b.sel w o`. -/
noncomputable def careValue (μ : Measure W) (b : Bridge W O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, (∑ o, b.sel w o) * f w ∂μ

/-- **Total utility**: the world-prior expectation of the payoff summed over the existing
copies `R w`. -/
noncomputable def totalValue (μ : Measure W) (R : W → Finset O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∑ _o ∈ R w, f w ∂μ

/-- **Average utility**: the world-prior expectation of the mean payoff over the existing
copies `R w` (worlds with no copy contribute `0`). -/
noncomputable def averageValue (μ : Measure W) (R : W → Finset O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ((R w).card : ℝ≥0∞)⁻¹ * ∑ _o ∈ R w, f w ∂μ

/-- **The bridge is a weighting of copies.** For a history `h` that every candidate observer
shares (each copy is in the same situation, so their decisions are linked), the egoistic
expected payoff under any bridge is the world-prior value of the payoff summed over copies
with the bridge weights, normalised. -/
theorem postExpect_of_shared (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞) (f : W → ℝ≥0∞) :
    postExpect μ b K h f = careValue μ b f / careValue μ b 1 := by
  have e : ∀ w, ∑ o, b.sel w o * K o h = k * ∑ o, b.sel w o := fun w => by
    simp_rw [hK, ← Finset.sum_mul, mul_comm]
  rw [postExpect, joint, Measure.restrict_univ]
  simp_rw [e, mul_assoc]
  rw [lintegral_const_mul' _ _ hkt, lintegral_const_mul' _ _ hkt,
    ENNReal.mul_div_mul_left _ _ hk0 hkt, careValue, careValue]
  simp only [Pi.one_apply, mul_one]

/-- The fixed-address bridge weights every existing copy by `c`: its copy-weighted value is `c`
times the total value. -/
theorem careValue_addressBridge [DecidableEq O] (μ : Measure W) (R : W → Finset O) {c : ℝ≥0∞}
    (hc : c ≠ ∞)
    (f : W → ℝ≥0∞) :
    careValue μ (addressBridge (fun w o => o ∈ R w) c) f = c * totalValue μ R f := by
  rw [careValue, totalValue, ← lintegral_const_mul' _ _ hc]
  congr 1
  funext w
  simp only [addressBridge]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The census bridge weights each existing copy by `1/|R w|`: its copy-weighted value is the
average value. -/
theorem careValue_censusBridge [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    (f : W → ℝ≥0∞) :
    careValue μ (censusBridge R) f = averageValue μ R f := by
  rw [careValue, averageValue]
  congr 1
  funext w
  simp only [censusBridge]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **SIA egoist = total utilitarian (expectations).** -/
theorem postExpect_addressBridge_of_shared [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (f : W → ℝ≥0∞) :
    postExpect μ (addressBridge (fun w o => o ∈ R w) c) K h f =
      totalValue μ R f / totalValue μ R 1 := by
  rw [postExpect_of_shared μ _ K h hK hk0 hkt, careValue_addressBridge μ R hc,
    careValue_addressBridge μ R hc, ENNReal.mul_div_mul_left _ _ hc0 hc]

/-- **SSA egoist = average utilitarian (expectations).** -/
theorem postExpect_censusBridge_of_shared [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (f : W → ℝ≥0∞) :
    postExpect μ (censusBridge R) K h f = averageValue μ R f / averageValue μ R 1 := by
  rw [postExpect_of_shared μ _ K h hK hk0 hkt, careValue_censusBridge, careValue_censusBridge]

/-! ## Bets and decisions -/

/-- A bet offered to every existing copy: if it accepts, a copy in world `w` receives `gain w`
and pays `loss w`. Every copy is offered the same bet. -/
structure Bet (W : Type*) where
  /-- What an accepting copy receives in world `w`. -/
  gain : W → ℝ≥0∞
  /-- What an accepting copy pays in world `w`. -/
  loss : W → ℝ≥0∞

/-- The egoistic agent with bridge `b` and history `h` accepts: its expected gain exceeds its
expected loss under its own posterior. -/
def Bet.EgoAccepts (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (β : Bet W) : Prop :=
  postExpect μ b K h β.loss < postExpect μ b K h β.gain

/-- The world-prior agent that weights copies by `b` accepts. -/
def Bet.CareAccepts (μ : Measure W) (b : Bridge W O) (β : Bet W) : Prop :=
  careValue μ b β.loss < careValue μ b β.gain

/-- The total utilitarian accepts: accepting raises the expected total payoff of all copies. -/
def Bet.TotalAccepts (μ : Measure W) (R : W → Finset O) (β : Bet W) : Prop :=
  totalValue μ R β.loss < totalValue μ R β.gain

/-- The average utilitarian accepts: accepting raises the expected mean payoff of the copies. -/
def Bet.AverageAccepts (μ : Measure W) (R : W → Finset O) (β : Bet W) : Prop :=
  averageValue μ R β.loss < averageValue μ R β.gain

/-- **Every bridge egoist is a world-prior agent with a utility over copies**, the weights
being the bridge weights (shared history, linked decisions). -/
theorem egoAccepts_iff_of_shared (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (hZ0 : careValue μ b 1 ≠ 0) (hZt : careValue μ b 1 ≠ ∞) (β : Bet W) :
    β.EgoAccepts μ b K h ↔ β.CareAccepts μ b := by
  rw [Bet.EgoAccepts, Bet.CareAccepts, postExpect_of_shared μ b K h hK hk0 hkt,
    postExpect_of_shared μ b K h hK hk0 hkt, ENNReal.div_lt_div_iff_left hZ0 hZt]

/-- **SIA egoist ≡ total utilitarian.** With a history every candidate shares, the
fixed-address agent accepts exactly the bets that raise the expected total payoff. The side
condition: the expected number of copies `totalValue μ R 1` is positive and finite. -/
theorem egoAccepts_addressBridge_iff_of_shared [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (hN0 : totalValue μ R 1 ≠ 0) (hNt : totalValue μ R 1 ≠ ∞) (β : Bet W) :
    β.EgoAccepts μ (addressBridge (fun w o => o ∈ R w) c) K h ↔ β.TotalAccepts μ R := by
  rw [Bet.EgoAccepts, Bet.TotalAccepts,
    postExpect_addressBridge_of_shared μ R hc0 hc K h hK hk0 hkt,
    postExpect_addressBridge_of_shared μ R hc0 hc K h hK hk0 hkt,
    ENNReal.div_lt_div_iff_left hN0 hNt]

/-- **SSA egoist ≡ average utilitarian.** With a history every candidate shares, the census
agent accepts exactly the bets that raise the expected average payoff. The side condition:
`averageValue μ R 1`, the probability that some copy exists, is positive and finite. -/
theorem egoAccepts_censusBridge_iff_of_shared [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (hN0 : averageValue μ R 1 ≠ 0) (hNt : averageValue μ R 1 ≠ ∞)
    (β : Bet W) :
    β.EgoAccepts μ (censusBridge R) K h ↔ β.AverageAccepts μ R := by
  rw [Bet.EgoAccepts, Bet.AverageAccepts, postExpect_censusBridge_of_shared μ R K h hK hk0 hkt,
    postExpect_censusBridge_of_shared μ R K h hK hk0 hkt, ENNReal.div_lt_div_iff_left hN0 hNt]

/-! ## After the agent learns which observer it is -/

/-- The egoistic expected payoff of the observer `o` from the bare fact "I am `o`". -/
noncomputable def labelExpect (μ : Measure W) (b : Bridge W O) (o : O) (f : W → ℝ≥0∞) :
    ℝ≥0∞ :=
  (∫⁻ w, b.sel w o * f w ∂μ) / ∫⁻ w, b.sel w o ∂μ

/-- For a history only `o` can have, the life history cancels from the expected payoff, as it
does from the posterior (`post_eq_labelPost_of_exclusive`). -/
theorem postExpect_eq_labelExpect_of_exclusive (μ : Measure W) (b : Bridge W O)
    (K : O → H → ℝ≥0∞) (o : O) (h : H) (hx : Exclusive K o h) (f : W → ℝ≥0∞) :
    postExpect μ b K h f = labelExpect μ b o f := by
  have e : ∀ w, ∑ o', b.sel w o' * K o' h = K o h * b.sel w o := fun w => by
    rw [mul_comm]
    exact Finset.sum_eq_single o (fun o' _ ho' => by rw [hx.1 o' ho', mul_zero])
      (fun h' => absurd (Finset.mem_univ o) h')
  rw [postExpect, joint_eq_of_exclusive μ b K o h hx, Measure.restrict_univ]
  simp_rw [e, mul_assoc]
  rw [lintegral_const_mul' _ _ hx.2.2, mul_comm (∫⁻ w, b.sel w o ∂μ),
    ENNReal.mul_div_mul_left _ _ hx.2.1 hx.2.2, labelExpect]

/-- Summed over all candidate observers, the egoistic numerators are the copy-weighted value. -/
theorem sum_lintegral_sel_mul (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) {f : W → ℝ≥0∞} (hf : Measurable f) :
    ∑ o, ∫⁻ w, b.sel w o * f w ∂μ = careValue μ b f := by
  rw [careValue]
  simp_rw [Finset.sum_mul]
  exact (lintegral_finsetSum Finset.univ fun o _ => (hb o).mul hf).symm

/-- **Labelled egoist ≡ copy-weighted world-prior agent, for symmetric positions.** If the
bet looks the same from every candidate observer's position (`hsg`, `hsl`), the egoist who
knows it is `o` accepts exactly the bets the bridge-weighted world-prior agent accepts. -/
theorem egoAccepts_iff_of_exclusive_of_symmetric (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (o : O) (h : H)
    (hx : Exclusive K o h) (hZ0 : ∫⁻ w, b.sel w o ∂μ ≠ 0) (hZt : ∫⁻ w, b.sel w o ∂μ ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w, b.sel w o' * β.gain w ∂μ = ∫⁻ w, b.sel w o * β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w, b.sel w o' * β.loss w ∂μ = ∫⁻ w, b.sel w o * β.loss w ∂μ) :
    β.EgoAccepts μ b K h ↔ β.CareAccepts μ b := by
  have hn0 : (Fintype.card O : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨o⟩).ne'
  rw [Bet.EgoAccepts, Bet.CareAccepts, postExpect_eq_labelExpect_of_exclusive μ b K o h hx,
    postExpect_eq_labelExpect_of_exclusive μ b K o h hx, labelExpect, labelExpect,
    ENNReal.div_lt_div_iff_left hZ0 hZt, ← sum_lintegral_sel_mul μ b hb hg,
    ← sum_lintegral_sel_mul μ b hb hl, Finset.sum_congr rfl fun o' _ => hsg o',
    Finset.sum_congr rfl fun o' _ => hsl o', Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    ENNReal.mul_lt_mul_iff_right hn0 (ENNReal.natCast_ne_top _)]

/-- The census bridge on a measurable reference class is measurable in the world. -/
theorem measurable_censusBridge_sel [DecidableEq O] (R : W → Finset O)
    (hR : ∀ o, MeasurableSet {w | o ∈ R w}) (o : O) :
    Measurable fun w => (censusBridge R).sel w o := by
  have hcard : Measurable fun w => ((R w).card : ℝ≥0∞) := by
    have e : (fun w => ((R w).card : ℝ≥0∞)) =
        fun w => ∑ o', {w | o' ∈ R w}.indicator (fun _ => (1 : ℝ≥0∞)) w := by
      funext w
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [e]
    exact Finset.measurable_sum _ fun o' _ => measurable_const.indicator (hR o')
  exact Measurable.ite (hR o) hcard.inv measurable_const

omit [Fintype O] in
/-- The fixed-address bridge on a measurable reference class is measurable in the world. -/
theorem measurable_addressBridge_sel [DecidableEq O] (R : W → Finset O)
    (hR : ∀ o, MeasurableSet {w | o ∈ R w})
    (c : ℝ≥0∞) (o : O) :
    Measurable fun w => (addressBridge (fun w o => o ∈ R w) c).sel w o :=
  Measurable.ite (hR o) measurable_const measurable_const

/-- **SIA egoist ≡ total utilitarian, after the label.** -/
theorem egoAccepts_addressBridge_iff_of_exclusive [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (hR : ∀ o, MeasurableSet {w | o ∈ R w}) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (o : O) (h : H) (hx : Exclusive K o h)
    (hZ0 : μ {w | o ∈ R w} ≠ 0) (hZt : μ {w | o ∈ R w} ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w in {w | o' ∈ R w}, β.gain w ∂μ = ∫⁻ w in {w | o ∈ R w}, β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w in {w | o' ∈ R w}, β.loss w ∂μ = ∫⁻ w in {w | o ∈ R w}, β.loss w ∂μ) :
    β.EgoAccepts μ (addressBridge (fun w o => o ∈ R w) c) K h ↔ β.TotalAccepts μ R := by
  have key : ∀ (o' : O) (f : W → ℝ≥0∞), Measurable f →
      ∫⁻ w, (addressBridge (fun w o => o ∈ R w) c).sel w o' * f w ∂μ =
        c * ∫⁻ w in {w | o' ∈ R w}, f w ∂μ := by
    intro o' f hf
    rw [← lintegral_const_mul _ hf, ← lintegral_indicator (hR o')]
    congr 1
    funext w
    by_cases hw : o' ∈ R w <;> simp [addressBridge, Set.indicator, hw]
  have hZ : ∫⁻ w, (addressBridge (fun w o => o ∈ R w) c).sel w o ∂μ = c * μ {w | o ∈ R w} := by
    have := key o 1 measurable_const
    simp only [Pi.one_apply, mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at this
    exact this
  rw [egoAccepts_iff_of_exclusive_of_symmetric μ _ (measurable_addressBridge_sel R hR c) K o h hx
      (by rw [hZ]; exact mul_ne_zero hc0 hZ0) (by rw [hZ]; exact ENNReal.mul_ne_top hc hZt) β hg hl
      (fun o' => by rw [key o' _ hg, key o _ hg, hsg o'])
      (fun o' => by rw [key o' _ hl, key o _ hl, hsl o']),
    Bet.CareAccepts, Bet.TotalAccepts, careValue_addressBridge μ R hc,
    careValue_addressBridge μ R hc, ENNReal.mul_lt_mul_iff_right hc0 hc]

/-- **SSA egoist ≡ average utilitarian, after the label.** -/
theorem egoAccepts_censusBridge_iff_of_exclusive [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (hR : ∀ o, MeasurableSet {w | o ∈ R w}) (K : O → H → ℝ≥0∞) (o : O)
    (h : H) (hx : Exclusive K o h) (hZ0 : ∫⁻ w, (censusBridge R).sel w o ∂μ ≠ 0)
    (hZt : ∫⁻ w, (censusBridge R).sel w o ∂μ ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w, (censusBridge R).sel w o' * β.gain w ∂μ =
      ∫⁻ w, (censusBridge R).sel w o * β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w, (censusBridge R).sel w o' * β.loss w ∂μ =
      ∫⁻ w, (censusBridge R).sel w o * β.loss w ∂μ) :
    β.EgoAccepts μ (censusBridge R) K h ↔ β.AverageAccepts μ R := by
  rw [egoAccepts_iff_of_exclusive_of_symmetric μ _ (measurable_censusBridge_sel R hR) K o h hx
      hZ0 hZt β hg hl hsg hsl, Bet.CareAccepts, Bet.AverageAccepts, careValue_censusBridge,
    careValue_censusBridge]

end SOA.General

namespace SOA

/-! ## The incubator: coin bets with payoffs of either sign

A coin bet is one copy's payoff if it accepts: `u .H` on heads, `u .T` on tails. Every
existing copy is offered it and, being in the same situation, takes the same action. -/

variable {Hist : Type}

/-- The egoistic expected payoff of the coin bet `u` to an observer with history `h`, under
the posterior of bridge `b`. -/
def postEV (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (u : Coin → ℚ) : ℚ :=
  (∑ w, weight b K h w * u w.coin) / likelihood b K h

/-- `postEV` is the expectation for `post`: the ticket paying `1` on heads is worth `post`. -/
theorem postEV_heads (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) :
    postEV b K h (fun c => if c = .H then 1 else 0) = post b K h := by
  simp only [postEV, post, massH, World.sum_eq, reduceCtorEq, ite_true, ite_false, mul_one,
    mul_zero, add_zero]

/-- World-prior expectation of the **total** payoff of the bet, summed over the existing
copies (`1/4` per world). -/
def totalEV (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * ∑ _r ∈ occupants w, u w.coin

/-- World-prior expectation of the **average** payoff of the bet over the existing copies. -/
def averageEV (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * (((occupants w).card : ℚ)⁻¹ * ∑ _r ∈ occupants w, u w.coin)

theorem totalEV_eq (u : Coin → ℚ) : totalEV u = u .H / 2 + u .T := by
  simp only [totalEV, World.sum_eq, occupants, Finset.sum_const, Finset.card_singleton,
    Finset.card_univ, Side.card_eq, nsmul_eq_mul]
  push_cast
  ring

theorem averageEV_eq (u : Coin → ℚ) : averageEV u = (u .H + u .T) / 2 := by
  simp only [averageEV, World.sum_eq, occupants, Finset.sum_const, Finset.card_singleton,
    Finset.card_univ, Side.card_eq, nsmul_eq_mul]
  push_cast
  ring

/-- **An egoist bets at its bridge's probability.** For any bridge and any history only the
`A`-observer can have (after the room label, or a whole Amsterdam childhood), the expected
payoff of every coin bet is `p · u H + (1 - p) · u T` with `p = labelPost b`. -/
theorem postEV_eq_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (u : Coin → ℚ) :
    postEV b K h u = labelPost b * u .H + (1 - labelPost b) * u .T := by
  simp only [postEV, likelihood, massH, massT, weight, occupied, World.sum_eq, hB, mul_zero,
    ite_true, ite_false, reduceCtorEq, add_zero, labelPost, sHA, sTA, sTB]
  have hS : b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A ≠ 0 := hpos
  have hd : 1 / 4 * (b.sel ⟨.H, .A⟩ .A * K .A h) +
      (1 / 4 * (b.sel ⟨.T, .A⟩ .A * K .A h) + 1 / 4 * (b.sel ⟨.T, .B⟩ .A * K .A h)) ≠ 0 := by
    intro h0
    have : (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A) * K .A h = 0 := by
      linear_combination 4 * h0
    exact hS ((mul_eq_zero.1 this).resolve_right hA)
  rw [div_eq_iff hd]
  field_simp
  ring

/-- **The same before the label**, for symmetric bridges: the observers share the history. -/
theorem postEV_eq_of_shared (b : Bridge) (hs : b.Symmetric) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0)
    (u : Coin → ℚ) :
    postEV b K h u = labelPost b * u .H + (1 - labelPost b) * u .T := by
  have e1 : b.sel ⟨.H, .B⟩ .B = b.sel ⟨.H, .A⟩ .A := hs .H .A .A
  have e2 : b.sel ⟨.T, .A⟩ .B = b.sel ⟨.T, .B⟩ .A := hs .T .B .A
  have e3 : b.sel ⟨.T, .B⟩ .B = b.sel ⟨.T, .A⟩ .A := hs .T .A .A
  simp only [postEV, likelihood, massH, massT, weight, occupied, World.sum_eq, ← hAB, e1, e2, e3,
    ite_true, ite_false, reduceCtorEq, add_zero, zero_add, labelPost, sHA, sTA, sTB]
  have hS : b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A ≠ 0 := hpos
  generalize b.sel ⟨.H, .A⟩ .A = x at hS ⊢
  generalize b.sel ⟨.T, .A⟩ .A = y at hS ⊢
  generalize b.sel ⟨.T, .B⟩ .A = z at hS ⊢
  generalize K .A h = k at hA ⊢
  have hd : 1 / 4 * (x * k) + 1 / 4 * (x * k) + (1 / 4 * (y * k + z * k) +
      1 / 4 * (z * k + y * k)) ≠ 0 := by
    intro h0
    have : (x + y + z) * k = 0 := by linear_combination 2 * h0
    exact hS ((mul_eq_zero.1 this).resolve_right hA)
  rw [div_eq_iff hd]
  field_simp
  ring

/-! ### Which utility makes each bridge's probabilities the right odds -/

/-- World-prior expectation of the payoff summed over existing copies, copy `r` in world `w`
weighted by the bridge weight `b.sel w r`. -/
def careEV (b : Bridge) (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * ∑ r ∈ occupants w, b.sel w r * u w.coin

/-- For a symmetric bridge, the copy-weighted world-prior agent bets at the bridge's
probability. -/
theorem careEV_div_careEV_one (b : Bridge) (hs : b.Symmetric)
    (hpos : sHA b + sTA b + sTB b ≠ 0) (u : Coin → ℚ) :
    careEV b u / careEV b 1 = labelPost b * u .H + (1 - labelPost b) * u .T := by
  have e1 : b.sel ⟨.H, .B⟩ .B = b.sel ⟨.H, .A⟩ .A := hs .H .A .A
  have e2 : b.sel ⟨.T, .A⟩ .B = b.sel ⟨.T, .B⟩ .A := hs .T .B .A
  have e3 : b.sel ⟨.T, .B⟩ .B = b.sel ⟨.T, .A⟩ .A := hs .T .A .A
  have hS : b.sel ⟨.H, .A⟩ .A + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A ≠ 0 := hpos
  simp only [careEV, World.sum_eq, occupants, Finset.sum_singleton, Side.sum_eq,
    Pi.one_apply, mul_one, e1, e2, e3, labelPost, sHA, sTA, sTB]
  have hd : 1 / 4 * b.sel ⟨.H, .A⟩ .A + 1 / 4 * b.sel ⟨.H, .A⟩ .A +
      1 / 4 * (b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .B⟩ .A) +
      1 / 4 * (b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .A⟩ .A) ≠ 0 := by
    intro h0; exact hS (by linear_combination 2 * h0)
  rw [div_eq_iff hd]
  field_simp
  ring

/-- **The utility that makes a symmetric bridge's probabilities the right betting odds** is the
bridge-weighted sum of payoffs over copies: the egoist with an `A`-only history decides
exactly as the world-prior agent maximising `careEV b`. -/
theorem postEV_eq_careEV_div_of_A_history (b : Bridge) (hs : b.Symmetric) (K : Side → Hist → ℚ)
    (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0)
    (u : Coin → ℚ) :
    postEV b K h u = careEV b u / careEV b 1 := by
  rw [postEV_eq_of_A_history b K h hB hA hpos, careEV_div_careEV_one b hs hpos]

/-- The slot bridge weights every copy by `1/2`: its copy-weighted utility is half the total. -/
theorem careEV_slot (u : Coin → ℚ) : careEV slot u = totalEV u / 2 := by
  simp only [careEV, totalEV, slot, ← Finset.mul_sum, World.sum_eq]
  ring

/-- The census bridge weights each copy by `1/(number of copies)`: its copy-weighted utility is
the average. -/
theorem careEV_census (u : Coin → ℚ) : careEV census u = averageEV u := by
  rw [averageEV_eq]
  simp only [careEV, census, World.sum_eq, occupants, Finset.sum_singleton, Side.sum_eq]
  ring

theorem slot_sum_ne_zero : sHA slot + sTA slot + sTB slot ≠ 0 := by
  norm_num [sHA, sTA, sTB, slot]

theorem census_sum_ne_zero : sHA census + sTA census + sTB census ≠ 0 := by
  norm_num [sHA, sTA, sTB, census]

/-! ### The isomorphisms in the incubator -/

/-- **Slot (SIA) egoist = total utilitarian**, after the label: the egoistic expected payoff
is `2/3` of the expected total payoff, for every coin bet. -/
theorem postEV_slot_of_A_history (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV slot K h u = 2 / 3 * totalEV u := by
  rw [postEV_eq_of_A_history slot K h hB hA slot_sum_ne_zero, labelPost_slot, totalEV_eq]
  ring

/-- **Census (SSA) egoist = average utilitarian**, after the label: the egoistic expected
payoff is the expected average payoff, for every coin bet. -/
theorem postEV_census_of_A_history (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV census K h u = averageEV u := by
  rw [postEV_eq_of_A_history census K h hB hA census_sum_ne_zero, labelPost_census, averageEV_eq]
  ring

/-- Slot egoist = total utilitarian before the label. -/
theorem postEV_slot_of_shared (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV slot K h u = 2 / 3 * totalEV u := by
  rw [postEV_eq_of_shared slot slot_symmetric K h hAB hA slot_sum_ne_zero, labelPost_slot,
    totalEV_eq]
  ring

/-- Census egoist = average utilitarian before the label. -/
theorem postEV_census_of_shared (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV census K h u = averageEV u := by
  rw [postEV_eq_of_shared census census_symmetric K h hAB hA census_sum_ne_zero,
    labelPost_census, averageEV_eq]
  ring

/-- **Same preferences over bets**: the slot egoist prefers `v` to `u` exactly when `v` has the
larger expected total payoff. -/
theorem postEV_slot_lt_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0)
    (u v : Coin → ℚ) :
    postEV slot K h u < postEV slot K h v ↔ totalEV u < totalEV v := by
  rw [postEV_slot_of_A_history K h hB hA, postEV_slot_of_A_history K h hB hA]
  constructor <;> intro hlt <;> linarith

/-- The census egoist prefers `v` to `u` exactly when `v` has the larger expected average
payoff. -/
theorem postEV_census_lt_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u v : Coin → ℚ) :
    postEV census K h u < postEV census K h v ↔ averageEV u < averageEV v := by
  rw [postEV_census_of_A_history K h hB hA, postEV_census_of_A_history K h hB hA]

/-- **Accepted bets coincide (slot / total).** Refusing pays `0`. -/
theorem zero_lt_postEV_slot_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    0 < postEV slot K h u ↔ 0 < totalEV u := by
  rw [postEV_slot_of_A_history K h hB hA]
  constructor <;> intro hlt <;> linarith

/-- **Accepted bets coincide (census / average).** -/
theorem zero_lt_postEV_census_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    0 < postEV census K h u ↔ 0 < averageEV u := by
  rw [postEV_census_of_A_history K h hB hA]

/-- **`P_L` mixes the utilities.** Under the mixture of slot code (weight `a`) and census code
(weight `c`), the egoistic expected payoff is a positive multiple of `a·Total + 2c·Average`: the
mixture agent is a world-prior agent with that mixed utility. -/
theorem postEV_mix_slot_census_of_A_history (a c : ℚ) (hc : 0 ≤ c) (hac : 0 < a + c)
    (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV (mix a c slot census) K h u =
      2 * (a * totalEV u + 2 * c * averageEV u) / (3 * a + 4 * c) := by
  have hpos : sHA (mix a c slot census) + sTA (mix a c slot census) +
      sTB (mix a c slot census) ≠ 0 := by
    simp only [sHA, sTA, sTB, mix, slot, census]
    intro h0; linarith
  have hd : 3 * a + 4 * c ≠ 0 := by intro h0; linarith
  rw [postEV_eq_of_A_history _ K h hB hA hpos, labelPost_mix_slot_census a c hc hac, totalEV_eq,
    averageEV_eq, div_mul_eq_mul_div, one_sub_div hd, div_mul_eq_mul_div, ← add_div,
    div_left_inj₀ hd]
  ring

/-! ### Signer's question: how should Beauty and the Sailor's child bet? -/

/-- A ticket that pays `1` if the coin landed heads, bought at price `p`. -/
def ticket (p : ℚ) : Coin → ℚ
  | .H => 1 - p
  | .T => -p

theorem postEV_ticket_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (p : ℚ) :
    postEV b K h (ticket p) = labelPost b - p := by
  rw [postEV_eq_of_A_history b K h hB hA hpos, ticket, ticket]
  ring

/-- **An egoist bets at its probabilities** (Stuart's answer to Signer): it buys the heads
ticket exactly when the price is below its bridge's `P(H)`. -/
theorem zero_lt_postEV_ticket_iff (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (p : ℚ) :
    0 < postEV b K h (ticket p) ↔ p < labelPost b := by
  rw [postEV_ticket_of_A_history b K h hB hA hpos]
  constructor <;> intro hlt <;> linarith

/-- The census egoist (Beauty) buys the heads ticket below `1/2` (odds `1:1`), the slot egoist
(the Sailor's child) below `1/3` (odds `1:2` on `H:T`). -/
theorem ticket_census_slot (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (p : ℚ) :
    (0 < postEV census K h (ticket p) ↔ p < 1 / 2) ∧
      (0 < postEV slot K h (ticket p) ↔ p < 1 / 3) := by
  rw [zero_lt_postEV_ticket_iff census K h hB hA census_sum_ne_zero, labelPost_census,
    zero_lt_postEV_ticket_iff slot K h hB hA slot_sum_ne_zero, labelPost_slot]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The same break-even prices from the world-prior side: `1/3` for total, `1/2` for average
utility. -/
theorem ticket_total_average (p : ℚ) :
    (0 < totalEV (ticket p) ↔ p < 1 / 3) ∧ (0 < averageEV (ticket p) ↔ p < 1 / 2) := by
  rw [totalEV_eq, averageEV_eq, ticket, ticket]
  constructor <;> constructor <;> intro hlt <;> linarith

/-- Among all copies, over the world prior, the expected fraction that see heads is `1/3`:
the slot probability is a frequency over copies. -/
theorem totalEV_heads_div_totalEV_one :
    totalEV (fun c => if c = .H then 1 else 0) / totalEV 1 = 1 / 3 := by
  rw [totalEV_eq, totalEV_eq]
  norm_num

/-- Per world, the census probability is the heads frequency `1/2`. -/
theorem averageEV_heads_div_averageEV_one :
    averageEV (fun c => if c = .H then 1 else 0) / averageEV 1 = 1 / 2 := by
  rw [averageEV_eq, averageEV_eq]
  norm_num

/-- The bet "win `1` on heads, lose `3/4` on tails", offered to every copy. -/
def disputedBet : Coin → ℚ
  | .H => 1
  | .T => -(3 / 4)

/-- **Where the egoistic census agent and the total utilitarian part.** After the label, the
census egoist expects `+1/8` from `disputedBet` and accepts; summed over all copies the bet
loses `1/4` per experiment, so the total utilitarian refuses (and so does the slot egoist, who
expects `-1/6`). This is Signer's worry made exact: the halfer Beauties who all accept are,
together, losing money, while each one's expected share is positive because each world counts
once in the average. -/
theorem census_accepts_total_rejects (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) :
    postEV census K h disputedBet = 1 / 8 ∧ totalEV disputedBet = -(1 / 4) ∧
      postEV slot K h disputedBet = -(1 / 6) ∧ averageEV disputedBet = 1 / 8 := by
  rw [postEV_census_of_A_history K h hB hA, postEV_slot_of_A_history K h hB hA, totalEV_eq,
    averageEV_eq]
  norm_num [disputedBet]

/-- So the census egoist is *not* a total utilitarian: no `A`-history makes their accepted
bets agree. -/
theorem not_forall_census_iff_total (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) :
    ¬ ∀ u, (0 < postEV census K h u ↔ 0 < totalEV u) := by
  intro hall
  obtain ⟨h1, h2, -, -⟩ := census_accepts_total_rejects K h hB hA
  have := (hall disputedBet).1 (by rw [h1]; norm_num)
  rw [h2] at this
  norm_num at this

/-! ### Non-vacuity: concrete histories -/

/-- A concrete divergent-lives history (only the `A`-observer can have it): the census
egoist's value of `disputedBet` is `1/8`. -/
example : postEV census divergentLives (17, .A) disputedBet = 1 / 8 :=
  (census_accepts_total_rejects divergentLives (17, .A) (divergentLives_other 17)
    (divergentLives_self_ne_zero .A 17)).1

/-- Before the label (shared history), the slot egoist's value of `disputedBet` is `-1/6`. -/
example : postEV slot sharedLife 5 disputedBet = -(1 / 6) := by
  rw [postEV_slot_of_shared sharedLife 5 rfl (by simp only [sharedLife]; positivity), totalEV_eq]
  norm_num [disputedBet]

/-- Directly from the definitions, without the general lemmas: the heads ticket at price
`2/5` is worth `-1/15` to the slot egoist and `1/10` to the census egoist. -/
example : postEV slot divergentLives (3, .A) (ticket (2 / 5)) = -(1 / 15) ∧
    postEV census divergentLives (3, .A) (ticket (2 / 5)) = 1 / 10 := by
  constructor <;>
  norm_num [postEV, likelihood, massH, massT, weight, occupied, World.sum_eq, slot, census,
    divergentLives, ticket]

/-! ### The general theorems in the incubator

`SOA.General`'s statements, instantiated at the uniform prior on the four worlds with the
occupants as reference class. This shows that their hypotheses hold in the intended case. -/

/-- The room plaque: history `r'` ("the plaque reads `r'`") is had only by the observer at
`r'`. -/
noncomputable def plaque : Side → Side → ℝ≥0∞ := fun r r' => if r = r' then 1 else 0

theorem plaque_exclusive (r : Side) : General.Exclusive plaque r r :=
  ⟨fun o ho => by simp [plaque, ho], by simp [plaque], by simp [plaque]⟩

/-- A coin bet with nonnegative gain and loss, as a `General.Bet` on worlds. -/
def coinBet (g l : Coin → ℝ≥0∞) : General.Bet World := ⟨fun w => g w.coin, fun w => l w.coin⟩

theorem setLIntegral_occupants (g : Coin → ℝ≥0∞) (r : Side) :
    ∫⁻ w in {w | r ∈ occupants w}, g w.coin ∂prior = 4⁻¹ * (g .H + 2 * g .T) := by
  rw [General.lintegral_restrict_fintype, World.sum_eq]
  cases r <;> simp [Set.indicator, occupants, prior_singleton] <;> ring

theorem lintegral_censusBridge_occupants (g : Coin → ℝ≥0∞) (r : Side) :
    ∫⁻ w, (General.censusBridge occupants).sel w r * g w.coin ∂prior =
      4⁻¹ * (g .H + g .T) := by
  rw [lintegral_fintype, World.sum_eq]
  have h2 : g .T * 2⁻¹ * 4⁻¹ + g .T * 2⁻¹ * 4⁻¹ = g .T * 4⁻¹ := by
    rw [← add_mul, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  cases r <;>
  simp only [General.censusBridge, occupants, Finset.mem_singleton, reduceCtorEq, ↓reduceIte,
    mul_comm, mul_zero, prior_singleton, zero_mul, Finset.card_singleton, Nat.cast_one, inv_one,
    mul_one, zero_add, add_zero, Finset.mem_univ, Finset.card_univ, Side.card_eq, Nat.cast_ofNat,
    add_assoc] <;>
  rw [h2, add_mul]

theorem prior_A_occupied : prior {w | Side.A ∈ occupants w} = 4⁻¹ * 3 := by
  have := setLIntegral_occupants (fun _ => 1) .A
  rw [setLIntegral_const, one_mul] at this
  rw [this]
  norm_num

/-- **SIA egoist ≡ total utilitarian, in the incubator after the label**: the general theorem
`General.egoAccepts_addressBridge_iff_of_exclusive` applies to every coin bet. -/
theorem incubator_egoAccepts_address_iff (g l : Coin → ℝ≥0∞) :
    (coinBet g l).EgoAccepts prior (General.addressBridge (fun w r => r ∈ occupants w) 1)
        plaque .A ↔ (coinBet g l).TotalAccepts prior occupants :=
  General.egoAccepts_addressBridge_iff_of_exclusive prior occupants
    (fun _ => MeasurableSet.of_discrete) one_ne_zero ENNReal.one_ne_top plaque .A .A
    (plaque_exclusive .A) (by rw [prior_A_occupied]; simp)
    (by rw [prior_A_occupied]; exact ENNReal.mul_ne_top (by simp) (by simp))
    (coinBet g l) (Measurable.of_discrete) (Measurable.of_discrete)
    (fun o' => by simp only [coinBet]; rw [setLIntegral_occupants, setLIntegral_occupants])
    (fun o' => by simp only [coinBet]; rw [setLIntegral_occupants, setLIntegral_occupants])

/-- **SSA egoist ≡ average utilitarian, in the incubator after the label.** -/
theorem incubator_egoAccepts_census_iff (g l : Coin → ℝ≥0∞) :
    (coinBet g l).EgoAccepts prior (General.censusBridge occupants) plaque .A ↔
      (coinBet g l).AverageAccepts prior occupants := by
  have hZ := lintegral_censusBridge_occupants (fun _ => 1) .A
  simp only [mul_one] at hZ
  exact General.egoAccepts_censusBridge_iff_of_exclusive prior occupants
    (fun _ => MeasurableSet.of_discrete) plaque .A .A (plaque_exclusive .A)
    (by rw [hZ]; simp) (by rw [hZ]; exact ENNReal.mul_ne_top (by simp) (by simp)) (coinBet g l)
    (Measurable.of_discrete)
    (Measurable.of_discrete)
    (fun o' => by simp only [coinBet]; rw [lintegral_censusBridge_occupants,
      lintegral_censusBridge_occupants])
    (fun o' => by simp only [coinBet]; rw [lintegral_censusBridge_occupants,
      lintegral_censusBridge_occupants])

/-- `disputedBet` scaled by `4`: win `4` on heads, lose `3` on tails. -/
def disputedGain : Coin → ℝ≥0∞
  | .H => 4
  | .T => 0

/-- `disputedBet` scaled by `4`: what is paid. -/
def disputedLoss : Coin → ℝ≥0∞
  | .H => 0
  | .T => 3

/-- **The disagreement in `SOA.General`'s own terms**: the labelled census egoist accepts the
bet, the labelled address (SIA) egoist refuses it, and these are exactly the average and the
total utilitarian's verdicts. -/
theorem incubator_census_accepts_address_rejects :
    (coinBet disputedGain disputedLoss).EgoAccepts prior (General.censusBridge occupants)
        plaque .A ∧
      (coinBet disputedGain disputedLoss).AverageAccepts prior occupants ∧
      ¬ (coinBet disputedGain disputedLoss).EgoAccepts prior
        (General.addressBridge (fun w r => r ∈ occupants w) 1) plaque .A ∧
      ¬ (coinBet disputedGain disputedLoss).TotalAccepts prior occupants := by
  have hT : ¬ (coinBet disputedGain disputedLoss).TotalAccepts prior occupants := by
    simp only [General.Bet.TotalAccepts, General.totalValue, coinBet, lintegral_fintype,
      World.sum_eq, occupants, prior_singleton, Finset.sum_const, Finset.card_singleton,
      Finset.card_univ, Side.card_eq, disputedGain, disputedLoss, nsmul_eq_mul]
    norm_num
    gcongr <;> exact_mod_cast (by norm_num : (4 : ℕ) ≤ 6)
  have hA : (coinBet disputedGain disputedLoss).AverageAccepts prior occupants := by
    rw [General.Bet.AverageAccepts, ← General.careValue_censusBridge,
      ← General.careValue_censusBridge, ← General.sum_lintegral_sel_mul prior _
        (General.measurable_censusBridge_sel occupants fun _ => MeasurableSet.of_discrete)
        Measurable.of_discrete,
      ← General.sum_lintegral_sel_mul prior _
        (General.measurable_censusBridge_sel occupants fun _ => MeasurableSet.of_discrete)
        Measurable.of_discrete]
    simp only [coinBet, Side.sum_eq]
    rw [lintegral_censusBridge_occupants, lintegral_censusBridge_occupants,
      lintegral_censusBridge_occupants, lintegral_censusBridge_occupants]
    simp only [disputedGain, disputedLoss]
    norm_num
    rw [← mul_add, ← mul_add, ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)]
    norm_num
  exact ⟨(incubator_egoAccepts_census_iff _ _).2 hA, hA,
    fun h => hT ((incubator_egoAccepts_address_iff _ _).1 h), hT⟩

end SOA
