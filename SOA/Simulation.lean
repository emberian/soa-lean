import SOA.General

/-!
# Bostrom's simulation argument as bridge statements

N. Bostrom, *Are You Living in a Computer Simulation?*, Philosophical Quarterly 53 (2003)
243–255 (`source/canon/bostrom2003.txt`, from simulation-argument.com).

## The trilemma (§IV)

With `f_P` the fraction of civilisations reaching a posthuman stage, `f_I` the fraction of those
interested in ancestor-simulations, `N_I` the average number of simulations such a civilisation
runs, and every simulation holding as many observers as an average pre-posthuman history,
Bostrom's `(*)` is `f_sim = f_P f_I N_I / (f_P f_I N_I + 1)` (`fsim`, derived from the counts
in `fsim_of_counts`). `trilemma`: for every `δ, ε > 0` there is an `M` such that `N_I ≥ M`
forces `f_P ≤ δ`, `f_I ≤ δ`, or `f_sim ≥ 1 - ε`. That part is arithmetic and true.

## The bland indifference principle (§V) and bridges

`(#) Cr(SIM | f_sim = x) = x`. Worlds carry the observers-like-you `R w`, of whom `sim w`
are simulated. The credence of being simulated, given the world lies in `E`, under a bridge `b`
is `simPost μ b sim E`: the bridge weight of simulated observers-like-you over the weight of all
of them, for a history every observer-like-you shares (Bostrom's first case).

* `simPost_eq_of_proportional`: any bridge whose weight on simulated observers is the fraction
  `x` of its total weight, in every world of `E`, gives `x`.
* `simPost_censusBridge`: **the census over all observers-like-you satisfies `(#)`**.
* `simPost_addressBridge`: **so does the fixed-address bridge (SIA)**, conditional on
  `f_sim = x`. The two differ only unconditionally: census averages the fraction over worlds,
  the address bridge averages the counts (`twoWorlds_census`: `1/4`, `twoWorlds_address`:
  `1/3`). Bostrom's `(#)` is conditional on `f_sim`, so it does not choose between them.
* `census_example`, `dl_example`: one unsimulated observer and `n` simulated ones; census gives
  `n/(n+1)`, the description-length bridge `n/(n + 2^k)`.
* `kindBridge`: a bridge with weight `α w` per unsimulated and `β w` per simulated
  observer-like-you. `simPost_kindBridge_singleton`: in a world with `r` unsimulated and `s`
  simulated observers the credence is `β s / (β s + α r)`. `bland_iff`: **within this two-price
  family, `(#)` holds in such a world iff `α = β`**. Outside the family `(#)` does not force
  equal prices: a bridge with weights `1, 3` on two unsimulated and `3, 1` on two simulated
  observers also gives `f_sim = 1/2` (`simPost_unequal_prices`). The general condition is
  proportionality, `simPost_eq_of_proportional`.
* Description length (`dlBridge`): if locating a simulated observer costs `k` more bits,
  `β = 2^{-k} α` and the credence is `s / (s + 2^k r)` (`credence_dlBridge`). For fixed `k` this
  still tends to `1` as `s → ∞`: `s = 99 · 2^k r` gives `99/100` (`credence_dlBridge_ninetyNine`),
  so Bostrom's limit survives a fixed location cost. `credence_dlBridge_le_half` only restates
  its hypothesis `s ≤ 2^k r` as a bound. `k : ℕ` assumes simulated observers are *dearer* to
  locate; if they are cheaper the credence exceeds `f_sim` (`frac_lt_credence_of_cheaper`), and
  the source does not fix the sign. `credence_dlBridge_index` is **asymmetric**: it charges an
  index to the `s = 2^k` simulated observers only, giving `1/(1 + r)` whatever `s` is; if the
  `2^j` unsimulated observers pay for their index too the credence is `1/2`
  (`credence_both_indexed`), and a joint index over all observers prices both kinds equally and
  gives `f_sim` (`bland_iff`).

**Needs re-modelling.** M. Müller, *Law without law*, Quantum 4 (2020) 301, §6.2, argues that
"starting a computer simulation does not 'bring an observer into existence'" (observer states
are abstract), and that for a closed simulation "the simulation algorithm itself … will
ultimately represent the best possible compression" of the simulated states. That
concerns programs which output the observer's stream *without* the host world, which this file's
world × bridge × life factorisation excludes by construction. A faithful comparison would model
two program families for one stream (host world plus locator, and bare simulation algorithm) and
mix them in `P_L`; nothing here does that, and nothing here is a formalisation of Müller's point.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.Simulation

/-- Closes numeric goals in `ℝ≥0∞` built from numerals, `+`, `*`, `⁻¹`, `/`, via `ℝ`. -/
local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

/-! ## The trilemma -/

/-- Bostrom's `(*)`: the fraction of observers with human-type experiences who are simulated. -/
noncomputable def fsim (fP fI NI : ℝ) : ℝ :=
  fP * fI * NI / (fP * fI * NI + 1)

/-- `(*)` from the counts: `f_P N H` simulated observers per `f_P N H + H` observers, with
`N = f_I N_I` and `H > 0` observers per history (simulated or not). -/
theorem fsim_of_counts (fP fI NI H : ℝ) (hH : 0 < H) (hx : 0 ≤ fP * fI * NI) :
    fP * (fI * NI) * H / (fP * (fI * NI) * H + H) = fsim fP fI NI := by
  have : fP * fI * NI + 1 ≠ 0 := by positivity
  rw [fsim, show fP * (fI * NI) * H + H = (fP * fI * NI + 1) * H by ring,
    show fP * (fI * NI) * H = fP * fI * NI * H by ring, mul_div_mul_right _ _ hH.ne']

/-- **Bostrom's trilemma.** For all `δ, ε > 0` there is an `M` such that if posthuman
civilisations run at least `M` simulations each, then `f_P ≤ δ` (1), `f_I ≤ δ` (2), or
`f_sim ≥ 1 - ε` (3). -/
theorem trilemma {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ fP fI NI : ℝ, M ≤ NI → fP ≤ δ ∨ fI ≤ δ ∨ 1 - ε ≤ fsim fP fI NI := by
  refine ⟨1 / (δ ^ 2 * ε), fun fP fI NI hN => ?_⟩
  by_cases hP : fP ≤ δ
  · exact Or.inl hP
  by_cases hI : fI ≤ δ
  · exact Or.inr (Or.inl hI)
  refine Or.inr (Or.inr ?_)
  push Not at hP hI
  have hM : 0 < 1 / (δ ^ 2 * ε) := by positivity
  have hx : 1 / ε ≤ fP * fI * NI := by
    have h1 : δ ^ 2 ≤ fP * fI := by nlinarith
    calc 1 / ε = δ ^ 2 * (1 / (δ ^ 2 * ε)) := by field_simp
      _ ≤ fP * fI * NI := by
        apply mul_le_mul h1 hN hM.le (by nlinarith)
  have hx0 : 0 < fP * fI * NI := lt_of_lt_of_le (by positivity) hx
  rw [fsim, le_div_iff₀ (by positivity)]
  have : 1 ≤ ε * (fP * fI * NI) := by
    rw [div_le_iff₀ hε] at hx; linarith
  nlinarith

/-! ## Bridges -/

variable {W O : Type*} [MeasurableSpace W] [Fintype O]

/-- The bridge weight on the simulated observers of world `w`. -/
noncomputable def simWeight (b : General.Bridge W O) (sim : W → O → Prop)
    [∀ w o, Decidable (sim w o)]
    (w : W) : ℝ≥0∞ :=
  ∑ o, if sim w o then b.sel w o else 0

/-- The bridge weight on all observers of world `w`. -/
noncomputable def totalWeight (b : General.Bridge W O) (w : W) : ℝ≥0∞ :=
  ∑ o, b.sel w o

/-- The credence of being simulated, given that the world lies in `E`: the bridge weight of
simulated observers over the weight of all observers, for a history all of them share. -/
noncomputable def simPost (μ : Measure W) (b : General.Bridge W O) (sim : W → O → Prop)
    [∀ w o, Decidable (sim w o)] (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, simWeight b sim w ∂μ) / ∫⁻ w in E, totalWeight b w ∂μ

variable (sim : W → O → Prop) [∀ w o, Decidable (sim w o)]

/-- A bridge whose simulated weight is the fraction `x` of its total weight in every world of
`E` gives credence `x`. -/
theorem simPost_eq_of_proportional (μ : Measure W) (b : General.Bridge W O) {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (hprop : ∀ w ∈ E, simWeight b sim w = x * totalWeight b w)
    (h0 : ∫⁻ w in E, totalWeight b w ∂μ ≠ 0) (ht : ∫⁻ w in E, totalWeight b w ∂μ ≠ ⊤) :
    simPost μ b sim E = x := by
  rw [simPost, setLIntegral_congr_fun hE hprop, lintegral_const_mul' _ _ hx,
    ENNReal.mul_div_cancel_right h0 ht]

variable [DecidableEq O]

/-- Bostrom's `f_sim` in world `w`: the fraction of the observers-like-you who are simulated. -/
noncomputable def simFrac (R : W → Finset O) (w : W) : ℝ≥0∞ :=
  ((R w).filter (sim w)).card / (R w).card

omit [MeasurableSpace W] in
theorem sum_ite_mem_filter (R : W → Finset O) (w : W) (c : ℝ≥0∞) :
    (∑ o, if sim w o then (if o ∈ R w then c else 0) else 0) = ((R w).filter (sim w)).card * c := by
  have : (univ.filter fun o => sim w o ∧ o ∈ R w) = (R w).filter (sim w) := by
    ext o; simp [and_comm]
  rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, filter_filter, this]

omit [MeasurableSpace W] in
theorem simWeight_censusBridge (R : W → Finset O) (w : W) :
    simWeight (General.censusBridge R) sim w = simFrac sim R w := by
  simp only [simWeight, General.censusBridge]
  rw [sum_ite_mem_filter, simFrac, div_eq_mul_inv]

/-- **The census over all observers-like-you is the bland indifference principle.**
Conditional on worlds with `f_sim = x`, the credence of being simulated is `x`. -/
theorem simPost_censusBridge (μ : Measure W) (R : W → Finset O) {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤) (hne : ∀ w ∈ E, (R w).Nonempty)
    (hfrac : ∀ w ∈ E, simFrac sim R w = x) (h0 : μ E ≠ 0) (ht : μ E ≠ ⊤) :
    simPost μ (General.censusBridge R) sim E = x := by
  have htot : ∀ w ∈ E, totalWeight (General.censusBridge R) w = 1 := fun w hw =>
    General.sum_censusBridge_sel R w (hne w hw)
  have hI : ∫⁻ w in E, totalWeight (General.censusBridge R) w ∂μ = μ E := by
    rw [setLIntegral_congr_fun hE htot, setLIntegral_const, one_mul]
  refine simPost_eq_of_proportional sim μ _ hE hx (fun w hw => ?_) (hI ▸ h0) (hI ▸ ht)
  rw [simWeight_censusBridge, hfrac w hw, htot w hw, mul_one]

/-- **The fixed-address bridge (SIA) satisfies the bland indifference principle too.**
Conditional on `f_sim = x` in every world of `E` (with a bounded number of observers-like-you,
so that the total weight is finite), the credence is `x`. -/
theorem simPost_addressBridge (μ : Measure W) (R : W → Finset O) {c : ℝ≥0∞} {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (hne : ∀ w ∈ E, (R w).Nonempty) (hfrac : ∀ w ∈ E, simFrac sim R w = x)
    (h0 : ∫⁻ w in E, totalWeight (General.addressBridge (fun w o => o ∈ R w) c) w ∂μ ≠ 0)
    (ht : ∫⁻ w in E, totalWeight (General.addressBridge (fun w o => o ∈ R w) c) w ∂μ ≠ ⊤) :
    simPost μ (General.addressBridge (fun w o => o ∈ R w) c) sim E = x := by
  refine simPost_eq_of_proportional sim μ _ hE hx (fun w hw => ?_) h0 ht
  have hcard : ((R w).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hne w hw).card_pos.ne'
  have htot : totalWeight (General.addressBridge (fun w o => o ∈ R w) c) w = (R w).card * c := by
    simp only [totalWeight, General.addressBridge]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  rw [htot]
  simp only [simWeight, General.addressBridge]
  rw [sum_ite_mem_filter, ← hfrac w hw, simFrac, ← mul_assoc, ENNReal.div_mul_cancel hcard
    (by simp)]

/-! ## Pricing simulated observers -/

/-- A bridge with weight `α w` for each unsimulated and `β w` for each simulated
observer-like-you. -/
def kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) : General.Bridge W O :=
  ⟨fun w o => if o ∈ R w then (if sim w o then β w else α w) else 0⟩

/-- The number of simulated observers-like-you in `w`. -/
def nSim (R : W → Finset O) (w : W) : ℕ := ((R w).filter (sim w)).card

/-- The number of unsimulated observers-like-you in `w`. -/
def nReal (R : W → Finset O) (w : W) : ℕ := ((R w).filter fun o => ¬ sim w o).card

omit [MeasurableSpace W] in
theorem simWeight_kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) (w : W) :
    simWeight (kindBridge sim R α β) sim w = nSim sim R w * β w := by
  rw [nSim, ← sum_ite_mem_filter]
  simp only [simWeight, kindBridge]
  refine sum_congr rfl fun o _ => ?_
  split_ifs <;> rfl

omit [MeasurableSpace W] in
theorem totalWeight_kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) (w : W) :
    totalWeight (kindBridge sim R α β) w = nSim sim R w * β w + nReal sim R w * α w := by
  simp only [totalWeight, kindBridge, nSim, nReal]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_filter_add_sum_filter_not (R w) (sim w)]
  rw [sum_congr rfl fun o ho => ite_eq_left (mem_filter.1 ho).2,
    sum_congr rfl fun o ho => ite_eq_right (mem_filter.1 ho).2, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]

variable [MeasurableSingletonClass W]

/-- In a single world with `r` unsimulated and `s` simulated observers-like-you, the credence
of being simulated is `β s / (β s + α r)`. -/
theorem simPost_kindBridge_singleton (μ : Measure W) (R : W → Finset O) (α β : W → ℝ≥0∞)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) :
    simPost μ (kindBridge sim R α β) sim {w} =
      nSim sim R w * β w / (nSim sim R w * β w + nReal sim R w * α w) := by
  rw [simPost, lintegral_singleton, lintegral_singleton, simWeight_kindBridge,
    totalWeight_kindBridge, ENNReal.mul_div_mul_right _ _ h0 ht]

/-- The credence `β s / (β s + α r)` as a real number. -/
noncomputable def credence (s r : ℕ) (α β : ℝ) : ℝ :=
  s * β / (s * β + r * α)

theorem simPost_kindBridge_toReal (μ : Measure W) (R : W → Finset O) (α β : W → ℝ≥0∞)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) (hα : α w ≠ ⊤) (hβ : β w ≠ ⊤) :
    (simPost μ (kindBridge sim R α β) sim {w}).toReal =
      credence (nSim sim R w) (nReal sim R w) (α w).toReal (β w).toReal := by
  rw [simPost_kindBridge_singleton sim μ R α β w h0 ht, ENNReal.toReal_div, ENNReal.toReal_add
    (ENNReal.mul_ne_top (by simp) hβ) (ENNReal.mul_ne_top (by simp) hα)]
  simp [credence, ENNReal.toReal_mul]

/-- `f_sim` in a world with `r` unsimulated and `s` simulated observers-like-you. -/
noncomputable def frac (s r : ℕ) : ℝ := s / (s + r)

/-- **Within the two-price family, the bland indifference principle is `α = β`.** In a world
with both simulated and unsimulated observers-like-you, and positive finite prices `α`, `β` (one
per kind), the credence equals `f_sim` iff the bridge prices both kinds equally. Bridges that
price individual observers differently can satisfy `(#)` with unequal prices
(`simPost_unequal_prices`); the general condition is `simPost_eq_of_proportional`. -/
theorem bland_iff {s r : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    credence s r α β = frac s r ↔ α = β := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [credence, frac, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : s * r * (β - α) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  · rintro rfl; ring

/-- The description-length bridge: a simulated observer costs `k` extra bits to locate. -/
noncomputable def dlBridge (R : W → Finset O) (α : W → ℝ≥0∞) (k : ℕ) : General.Bridge W O :=
  kindBridge sim R α fun w => 2⁻¹ ^ k * α w

/-- **Description-length credence**: `s / (s + 2^k r)`. -/
theorem credence_dlBridge (s r k : ℕ) {α : ℝ} (hα : 0 < α) (hsr : s + r ≠ 0) :
    credence s r α ((2 : ℝ)⁻¹ ^ k * α) = s / (s + 2 ^ k * r) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hsr' : (0 : ℝ) < s + 2 ^ k * r := by
    rcases Nat.eq_zero_or_pos s with h | h
    · have : r ≠ 0 := by omega
      have : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero this
      positivity
    · have : (0 : ℝ) < s := by exact_mod_cast h
      positivity
  rw [credence, div_eq_div_iff _ hsr'.ne']
  · rw [inv_pow]; field_simp
  · rw [inv_pow]
    have : (s : ℝ) * ((2 ^ k)⁻¹ * α) + r * α = α * (2 ^ k)⁻¹ * (s + 2 ^ k * r) := by
      field_simp
    rw [this]; positivity

theorem simPost_dlBridge_toReal (μ : Measure W) (R : W → Finset O) (α : W → ℝ≥0∞) (k : ℕ)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) (hα0 : α w ≠ 0) (hα : α w ≠ ⊤)
    (hne : (R w).Nonempty) :
    (simPost μ (dlBridge sim R α k) sim {w}).toReal =
      nSim sim R w / (nSim sim R w + 2 ^ k * nReal sim R w) := by
  rw [dlBridge, simPost_kindBridge_toReal sim μ R α _ w h0 ht hα
    (ENNReal.mul_ne_top (by simp) hα), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  refine credence_dlBridge _ _ k (ENNReal.toReal_pos hα0 hα) ?_
  have : nSim sim R w + nReal sim R w = (R w).card := by
    rw [nSim, nReal, card_filter_add_card_filter_not]
  rw [this]; exact hne.card_pos.ne'

/-- If `s ≤ 2^k r`, the description-length credence of being simulated is at most `1/2`. This
only restates the hypothesis; for fixed `k` and growing `s` the credence still tends to `1`
(`credence_dlBridge_ninetyNine`). -/
theorem credence_dlBridge_le_half {s r k : ℕ} (h : s ≤ 2 ^ k * r) :
    (s : ℝ) / (s + 2 ^ k * r) ≤ 1 / 2 := by
  have h' : (s : ℝ) ≤ 2 ^ k * r := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  have : (0 : ℝ) < s := by exact_mod_cast hs
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **Paying for the index, asymmetrically.** With `s = 2^k` simulations, each costing exactly
the `k` bits that name it, and the `r` unsimulated observers charged nothing, the credence of
being simulated is `1/(1 + r)` however many simulations there are. Charging the unsimulated
observers their index too gives `1/2` (`credence_both_indexed`). -/
theorem credence_dlBridge_index (r k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) + 2 ^ k * r) = 1 / (1 + r) := by
  push_cast
  have : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-- **The indifference principle fails for the description-length bridge.** With both kinds
present and any positive location cost, the credence differs from `f_sim`. -/
theorem dl_ne_frac {s r k : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) :
    credence s r 1 ((2 : ℝ)⁻¹ ^ k * 1) ≠ frac s r := by
  rw [Ne, bland_iff hs hr one_pos (by positivity)]
  intro h
  have : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk
  linarith

/-- At `s = 2^k r` the description-length credence is `1/2` while `f_sim = 2^k/(2^k + 1)`. This
is one point, not a bound: for fixed `k` the credence still tends to `1` as `s → ∞`
(`credence_dlBridge_ninetyNine`). -/
theorem dl_at_threshold (r k : ℕ) (hr : r ≠ 0) :
    ((2 ^ k * r : ℕ) : ℝ) / ((2 ^ k * r : ℕ) + 2 ^ k * r) = 1 / 2 ∧
      frac (2 ^ k * r) r = 2 ^ k / (2 ^ k + 1) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · push_cast; rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
  · simp only [frac]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring

/-! ### Counterexamples from the Fable audit (2026-11-30) -/

/-- **A fixed location cost does not stop Bostrom's limit**: with `s = 99 · 2^k r` simulated
observers the description-length credence is `99/100`, for every `k`. -/
theorem credence_dlBridge_ninetyNine (k r : ℕ) (hr : r ≠ 0) :
    credence (99 * 2 ^ k * r) r 1 ((2 : ℝ)⁻¹ ^ k * 1) = 99 / 100 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [credence_dlBridge _ _ k one_pos (by positivity)]
  push_cast
  rw [div_eq_div_iff (by positivity) (by norm_num)]; ring

/-- **Cheaper simulated observers**: if simulated observers are `k ≥ 1` bits cheaper to locate,
the credence of being simulated exceeds `f_sim`. -/
theorem frac_lt_credence_of_cheaper {s r k : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) :
    frac s r < credence s r 1 ((2 : ℝ) ^ k) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have h2 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) hk
  rw [frac, credence, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hs' hr']

/-- **Symmetric indexing gives `1/2`**: if the `2^k` simulated observers pay `k` bits for their
index and the `2^j` unsimulated ones pay `j` bits for theirs, the credence is `1/2` whatever the
counts. -/
theorem credence_both_indexed (k j : ℕ) :
    credence (2 ^ k) (2 ^ j) ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ k) = 1 / 2 := by
  simp only [credence]; push_cast
  have a : (2 : ℝ) ^ k * 2⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have b : (2 : ℝ) ^ j * 2⁻¹ ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [a, b]; norm_num

/-- **`(#)` does not force equal prices**: a bridge with weights `1, 3` on the two unsimulated
and `3, 1` on the two simulated observers gives credence `f_sim = 1/2`. -/
theorem simPost_unequal_prices :
    simPost (Measure.dirac ()) (⟨fun _ o => ![1, 3, 3, 1] o⟩ : General.Bridge Unit (Fin 4))
      (fun _ o => 2 ≤ o.val) Set.univ = 2⁻¹ := by
  have key : ((3 : ℝ≥0∞) + 1) / (1 + 3 + 3 + 1) = 2⁻¹ := by ennreal_arith
  simpa [simPost, simWeight, totalWeight, Fin.sum_univ_four] using key

/-! ## A concrete world: one unsimulated observer and `n` simulations -/

section Example

variable (n : ℕ)

/-- Observers `0, …, n` are all like you. -/
def everyone : Unit → Finset (Fin (n + 1)) := fun _ => univ

/-- Observer `0` is unsimulated, the other `n` are simulated. -/
def simulated : Unit → Fin (n + 1) → Prop := fun _ o => o ≠ 0

instance : ∀ w o, Decidable (simulated n w o) := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

theorem card_simulated : ((univ : Finset (Fin (n + 1))).filter fun o => o ≠ 0).card = n := by
  rw [filter_ne' univ 0, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl

theorem nSim_example : nSim (simulated n) (everyone n) () = n := card_simulated n

theorem nReal_example : nReal (simulated n) (everyone n) () = 1 := by
  simp [nReal, everyone, simulated, filter_eq']

/-- The census credence is Bostrom's `f_sim = n/(n+1)`. -/
theorem census_example :
    simPost (Measure.dirac ()) (General.censusBridge (everyone n)) (simulated n) Set.univ =
      n / (n + 1) := by
  refine simPost_censusBridge (simulated n) _ _ MeasurableSet.univ (by simp [ENNReal.div_eq_top])
    (fun _ _ => univ_nonempty) (fun w _ => ?_) (by simp) (by simp)
  rw [simFrac, everyone, card_univ, Fintype.card_fin]
  rw [show (univ.filter (simulated n w)) = univ.filter fun o : Fin (n + 1) => o ≠ 0 from rfl,
    card_simulated]; push_cast; rfl

/-- The description-length credence with `k` bits of location cost is `n/(n + 2^k)`. -/
theorem dl_example (k : ℕ) :
    (simPost (Measure.dirac ()) (dlBridge (simulated n) (everyone n) (fun _ => 1) k)
      (simulated n) {()}).toReal = n / (n + 2 ^ k) := by
  rw [simPost_dlBridge_toReal _ _ _ _ k () (by simp) (by simp) one_ne_zero ENNReal.one_ne_top
    univ_nonempty, nSim_example, nReal_example]
  simp

end Example

/-! ## Unconditionally the census and the address bridge differ -/

/-- Two equiprobable worlds: in `false` one unsimulated observer, in `true` one unsimulated and
one simulated. -/
def twoR : Bool → Finset (Fin 2) := fun w => if w then univ else {0}

/-- Observer `1` in world `true` is the simulated one. -/
def twoSim : Bool → Fin 2 → Prop := fun w o => w = true ∧ o = 1

instance : ∀ w o, Decidable (twoSim w o) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Census: `1/4`**, the average over the worlds of `f_sim` (`0` and `1/2`). -/
theorem twoWorlds_census :
    simPost Measure.count (General.censusBridge twoR) twoSim Set.univ = 4⁻¹ := by
  simp only [simPost, Measure.restrict_univ, lintegral_fintype, Measure.count_singleton,
    mul_one, Fintype.sum_bool, simWeight, totalWeight, General.censusBridge, Fin.sum_univ_two]
  have key : (2⁻¹ : ℝ≥0∞) / (2⁻¹ + 2⁻¹ + 1) = 4⁻¹ := by ennreal_arith
  simpa [twoR, twoSim] using key

/-- **Address bridge: `1/3`**, the expected number of simulated observers over the expected
number of observers. -/
theorem twoWorlds_address :
    simPost Measure.count (General.addressBridge (fun w o => o ∈ twoR w) 1) twoSim Set.univ =
      3⁻¹ := by
  simp only [simPost, Measure.restrict_univ, lintegral_fintype, Measure.count_singleton,
    mul_one, Fintype.sum_bool, simWeight, totalWeight, General.addressBridge, Fin.sum_univ_two]
  have key : (1 : ℝ≥0∞) + 1 + 1 = 3 := by ennreal_arith
  simpa [twoR, twoSim] using key

end SOA.Simulation
