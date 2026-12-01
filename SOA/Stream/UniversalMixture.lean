import SOA.Stream.UniversalSemicomputable
import SOA.Stream.Validation

/-!
# Hypothesis families inside a universal `M`, weighted by `2^{-K}`

`SOA.Stream.M_eq_tsum_add_residual` puts finitely or countably many machines inside `M U`, each
with the weight `2^{-|w|}` of one chosen code, with no control of the code lengths. This file
controls them. For a universal monotone machine `U` on bits, a prefix machine `V` on an index
type `ι` and a family `φ i` of semimeasures that is lower semicomputable jointly in `i` and the
history,

  `M U h = ∑' i, 2^{-k} * 2^{-V.KP i} * φ i h + ρ h`  for all `h`,

with one constant `k` and a semimeasure `ρ` (`Universal.exists_M_eq_mixture_twoPowNeg_KP_add`).
This is one decomposition of `M U` among many. `V` is an arbitrary prefix machine: the weights
are prefix complexities only when `V` is optimal, and a different `V` gives a different
decomposition of the same `M U`.

The proof mixes the family with the weights `2^{-V.KP i}` (lower semicomputable, with sum at
most `1` by Kraft's inequality), applies Levin's theorem to the mixture and then simulates the
resulting machine in `U`. Levin's theorem is proved here for the binary alphabet only, so all
results about `M U` in this file are for `MonoMachine Bool`.

## Main definitions

* `share ν φ c h = c * φ h / ν h`: the posterior share after `h` of a component `c * φ` of `ν`.
* `componentWeight ν φ`: the supremum of the weights `a` in decompositions `ν = a * φ + ρ` with
  `ρ` a semimeasure. That the supremum is attained is not proved, and for `φ = 0` it is `⊤`.

## Main results

* `Universal.exists_M_eq_mixture_twoPowNeg_KP_add`: the decomposition above.
* `share_div_share_of_eq`, `share_le_of_eq`: two components that give the history the same
  probability have shares in the ratio of their weights, and neither share exceeds its weight's
  share of the two. This is arithmetic about the chosen weights.
* `Universal.exists_share_div_share_eq`: in the decomposition above, members `i`, `j` that agree
  on `h` have shares in the ratio `2^{-V.KP i} / 2^{-V.KP j}`, whatever `h` is.
* `cond_eq_share_add_share_add`: the prediction of `ν = c₀ φ₀ + c₁ φ₁ + ρ` is the share-weighted
  sum of the two predictions plus the remainder's part.
* `exists_universal_validates`: the switch construction of `SOA.Solomonoff.LDependence`
  (`M_switch`, `tendsto_cond_switch`) in `Validates` form. For every machine `D`,
  history `x` with `M D x ≠ 0` and `ε ≠ 0`, some universal machine validates `M D` after `x` at
  a level at most `ε`.

## What is not claimed

* **The odds are not "the posterior odds in `M U`".** They are the odds of the two components of
  the decomposition that the chosen `V` produces. For the same `U`, the same two hypotheses and
  the same history, one `V` gives the odds `⊤` and another gives `0`
  (`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero` in
  `SOA.Stream.UniversalBridge`).
* **No decomposition-independent weight is computed.** The weight `2^{-k} * 2^{-V.KP i}` of a
  decomposition is at most `componentWeight (M U) (φ i)`: this follows from `le_componentWeight`
  once the other members of the mixture are added to the remainder, and is proved in Lean only
  for the two-bridge event family (`Experiment.exists_weight_le_componentWeight` in
  `SOA.Stream.UniversalBridge`), not for a general family. Nothing else is proved about
  `componentWeight`: no upper bound, and no relation to `2^{-K}`. A
  bound `C * 2^{-V.KP i}` on it cannot hold for an arbitrary family: if `φ i` is the same `φ`
  for every `i` in an infinite index type, the decomposition gives `φ` the weight
  `2^{-k} * ∑' i, 2^{-V.KP i}`, while `2^{-V.KP i}` is not bounded below (Kraft's inequality).

References: Zvonkin–Levin (1970) for Levin's theorem as used in `SOA.Solomonoff.Levin`;
Li–Vitányi, *An Introduction to Kolmogorov Complexity*, §4.5 for mixtures of enumerable
semimeasures (cited from memory, not checked against the text).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Components of a semimeasure and their shares -/

section Share

variable {α : Type*} {ν φ φ' ρ : List α → ℝ≥0∞} {c c' : ℝ≥0∞} {h : List α}

/-- The posterior share after the history `h` of a component `c * φ` of `ν`. When
`ν = c * φ + ρ`, this is the posterior weight of `φ` in the two-part mixture. -/
noncomputable def share (ν φ : List α → ℝ≥0∞) (c : ℝ≥0∞) (h : List α) : ℝ≥0∞ := c * φ h / ν h

/-- The **component weight** of `φ` in `ν`: the supremum of the weights `a` for which
`ν = a * φ + ρ` with `ρ` a semimeasure. It does not depend on a choice of decomposition; the
weight of any particular decomposition is a lower bound for it (`le_componentWeight`). Nothing
else about it is proved in this file. -/
noncomputable def componentWeight (ν φ : List α → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {a | ∃ ρ : List α → ℝ≥0∞, IsSemimeasure ρ ∧ ∀ h, ν h = a * φ h + ρ h}

/-- The weight of a decomposition is at most the component weight (by definition). -/
theorem le_componentWeight (hρ : IsSemimeasure ρ) (hν : ∀ x, ν x = c * φ x + ρ x) :
    c ≤ componentWeight ν φ :=
  le_sSup ⟨ρ, hρ, hν⟩

theorem share_le_one (hle : c * φ h ≤ ν h) : share ν φ c h ≤ 1 :=
  (ENNReal.div_le_div_right hle _).trans ENNReal.div_self_le_one

/-- **Frozen odds of two chosen weights.** Two components of `ν` that give the history `h` the
same probability have shares in the ratio of their weights. This is arithmetic: it holds for any
`c`, `c'` with `c * φ h ≤ ν h` and `c' * φ' h ≤ ν h`, and says nothing about which weights a
hypothesis has in `ν`. -/
theorem share_div_share_of_eq (hle : c * φ h ≤ ν h) (hle' : c' * φ' h ≤ ν h)
    (heq : φ h = φ' h) (h0 : φ' h ≠ 0) (htop : φ' h ≠ ⊤) (hν : ν h ≠ ⊤) :
    share ν φ c h / share ν φ' c' h = c / c' := by
  rw [share, share, heq]
  rw [heq] at hle
  by_cases hν0 : ν h = 0
  · have hc : c = 0 :=
      (mul_eq_zero.1 (le_antisymm (hle.trans hν0.le) zero_le)).resolve_right h0
    have hc' : c' = 0 :=
      (mul_eq_zero.1 (le_antisymm (hle'.trans hν0.le) zero_le)).resolve_right h0
    simp [hc, hc']
  · simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hν0)) (Or.inr (ENNReal.inv_ne_zero.2 hν)),
      inv_inv, ENNReal.mul_inv (Or.inr htop) (Or.inr h0)]
    calc c * φ' h * (ν h)⁻¹ * (c'⁻¹ * (φ' h)⁻¹ * ν h)
        = c * c'⁻¹ * (φ' h * (φ' h)⁻¹) * (ν h * (ν h)⁻¹) := by ring
      _ = c * c'⁻¹ := by
        rw [ENNReal.mul_inv_cancel h0 htop, ENNReal.mul_inv_cancel hν0 hν, mul_one, mul_one]

/-- A component of `ν` whose likelihood on `h` equals that of another component has posterior
share at most its prior share `c / (c + c')` against that one. -/
theorem share_le_of_eq (hle : c * φ h + c' * φ' h ≤ ν h) (heq : φ h = φ' h) (h0 : φ' h ≠ 0)
    (htop : φ' h ≠ ⊤) : share ν φ c h ≤ c / (c + c') := by
  rw [heq, ← add_mul] at hle
  calc share ν φ c h ≤ c * φ' h / ((c + c') * φ' h) := by
        rw [share, heq]
        exact ENNReal.div_le_div_left hle _
    _ = c / (c + c') := ENNReal.mul_div_mul_right _ _ h0 htop

/-- A component `c * φ` of `ν` is validated by `h` at the level one minus its share. -/
theorem validates_share (hφ : IsSemimeasure φ) (hρ : IsSemimeasure ρ)
    (hν : ∀ x, ν x = c * φ x + ρ x) (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    Validates ν φ h (1 - share ν φ c h) :=
  validates_of_eq_add hφ hρ hν h0 htop

/-- **Predictions of a semimeasure with two named components.** If `ν = c₀ φ₀ + c₁ φ₁ + ρ`, its
prediction after `h` is the share-weighted sum of the predictions of `φ₀` and `φ₁`, plus the
part of the remainder. -/
theorem cond_eq_share_add_share_add {φ₀ φ₁ : List α → ℝ≥0∞} {c₀ c₁ : ℝ≥0∞}
    (h₀ : IsSemimeasure φ₀) (h₁ : IsSemimeasure φ₁)
    (hν : ∀ x, ν x = c₀ * φ₀ x + c₁ * φ₁ x + ρ x) (h h' : List α) :
    cond ν h h' = share ν φ₀ c₀ h * cond φ₀ h h' + share ν φ₁ c₁ h * cond φ₁ h h' +
      ρ (h ++ h') / ν h := by
  rw [share, share, mul_div_mul_cond h₀, mul_div_mul_cond h₁, ENNReal.div_add_div_same,
    ENNReal.div_add_div_same, ← hν, cond]

/-- Two validations at different levels bound the difference of the validated predictions. -/
theorem Validates.one_sub_mul_le_add {ε ε' : ℝ≥0∞} (hv : Validates ν φ h ε)
    (hv' : Validates ν φ' h ε') (h' : List α) :
    (1 - ε) * cond φ h h' ≤ (1 - ε') * cond φ' h h' + ε' :=
  (hv.le_cond h').trans (hv'.cond_le h')

/-- The sum of two semimeasures is a semimeasure when its value at the empty history is at most
`1`. -/
theorem IsSemimeasure.add_of_nil_le {μ : List α → ℝ≥0∞} (hμ : IsSemimeasure μ)
    (hρ : IsSemimeasure ρ) (h1 : μ [] + ρ [] ≤ 1) : IsSemimeasure fun h => μ h + ρ h where
  nil_le := h1
  superadditive h s := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (hμ.superadditive h s) (hρ.superadditive h s)

/-- A semimeasure on bits in the form used by Levin's theorem. -/
theorem IsSemimeasure.add_le_bool {ν : List Bool → ℝ≥0∞} (hν : IsSemimeasure ν)
    (x : List Bool) : ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x := by
  have := hν.superadditive x Finset.univ
  rwa [Fintype.sum_bool, add_comm] at this

/-- **Two members of a mixture with a remainder.** If `ν = mixture a φ + ρ`, then for distinct
indices `i`, `j` the rest is again a semimeasure: `ν = a i * φ i + a j * φ j + ρ'`. -/
theorem exists_eq_add_add_of_mixture {ι : Type*} {a : ι → ℝ≥0∞} {φ : ι → List α → ℝ≥0∞}
    (ha : ∑' i, a i ≤ 1) (hφ : ∀ i, IsSemimeasure (φ i)) (hρ : IsSemimeasure ρ)
    (hν1 : ν [] ≤ 1) (hν : ∀ h, ν h = mixture a φ h + ρ h) {i j : ι} (hij : i ≠ j) :
    ∃ ρ' : List α → ℝ≥0∞, IsSemimeasure ρ' ∧
      ∀ h, ν h = a i * φ i h + a j * φ j h + ρ' h := by
  classical
  set a' : ι → ℝ≥0∞ := fun l => if l = i then 0 else if l = j then 0 else a l with ha'def
  have ha' : IsSemimeasure (mixture a' φ) :=
    isSemimeasure_mixture ((tsum_le_tsum fun l => by
      simp only [ha'def]
      split_ifs <;> simp).trans ha) hφ
  have hsplit : ∀ h, mixture a φ h = a i * φ i h + a j * φ j h + mixture a' φ h := by
    intro h
    rw [mixture, tsum_eq_add_tsum_ite i, tsum_eq_add_tsum_ite j,
      ite_eq_right hij.symm, ← add_assoc]
    congr 1
    refine tsum_congr fun l => ?_
    simp only [ha'def]
    split_ifs <;> simp
  refine ⟨fun h => mixture a' φ h + ρ h, ha'.add_of_nil_le hρ ?_, fun h => by
    rw [hν, hsplit, add_assoc]⟩
  calc mixture a' φ [] + ρ [] ≤ mixture a φ [] + ρ [] := by
        gcongr
        rw [hsplit]
        exact le_add_self
    _ = ν [] := (hν []).symm
    _ ≤ 1 := hν1

end Share

/-! ### A jointly lower semicomputable family inside a universal `M` -/

section Universal

variable {ι : Type} [Primcodable ι]

/-- **A hypothesis family inside a universal `M`, weighted by `2^{-V.KP}`.** Let `U` be a universal
monotone machine on bits, `V` a prefix machine on the index type `ι`, and `φ i` semimeasures on
bit strings, lower semicomputable jointly in `i` and the history. Then there are a constant `k`
and a semimeasure `ρ` with

  `M U h = ∑' i, 2^{-k} * 2^{-V.KP i} * φ i h + ρ h`  for every history `h`.

The constant `k` does not depend on `i` or `h`. `V` is arbitrary; for an optimal `V`, `V.KP` is
prefix complexity (`PrefixMachine.exists_optimal`). This is one decomposition of `M U`. Its
weights are lower bounds for `componentWeight (M U) (φ i)`; that is proved in Lean only for the
event family (`Experiment.exists_weight_le_componentWeight` in `SOA.Stream.UniversalBridge`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_mixture_twoPowNeg_KP_add
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ h + ρ h := by
  set ξ : List Bool → ℝ≥0∞ := mixture (fun i => twoPowNeg (V.KP i)) φ with hξdef
  have hξs : IsSemimeasure ξ := isSemimeasure_mixture V.tsum_twoPowNeg_KP_le_one hsemi
  have hξl : LowerSemicomputable ξ :=
    ((V.lowerSemicomputable_twoPowNeg_KP.comp Computable.fst).mul hφ).tsum_fst
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_of_ne_nil hξl hξs.nil_le hξs.add_le_bool
  obtain ⟨w, hw⟩ := hU T
  have hle : ∀ h, ξ h ≤ M T h := fun h => by
    rcases eq_or_ne h [] with rfl | hh
    · rw [M_nil]
      exact hξs.nil_le
    · exact (hT h hh).ge
  have hmix : ∀ h, mixture (fun i => 2⁻¹ ^ w.length * twoPowNeg (V.KP i)) φ h =
      2⁻¹ ^ w.length * ξ h := fun h => by
    simp only [hξdef, mixture, mul_assoc]
    rw [ENNReal.tsum_mul_left]
  have hnil := hw.M_eq_add_residual []
  rw [M_nil, M_nil, mul_one] at hnil
  refine ⟨w.length, fun h => residual U (fun _ : Unit => w) h + 2⁻¹ ^ w.length * (M T h - ξ h),
    ⟨?_, fun h s => ?_⟩, fun h => ?_⟩
  · rw [M_nil]
    calc residual U (fun _ : Unit => w) [] + 2⁻¹ ^ w.length * (1 - ξ [])
        ≤ residual U (fun _ : Unit => w) [] + 2⁻¹ ^ w.length := by
          gcongr
          exact (mul_le_mul_right tsub_le_self _).trans (mul_one _).le
      _ = 1 := by rw [add_comm]; exact hnil.symm
  · have hzero : ∀ a, M T (h ++ [a]) - ξ (h ++ [a]) = 0 := fun a => by
      rw [hT _ (by simp), tsub_self]
    simp only [hzero, mul_zero, add_zero]
    exact ((isSemimeasure_residual U _).superadditive h s).trans le_self_add
  · rw [hmix, hw.M_eq_add_residual h, add_left_comm, ← mul_add, add_tsub_cancel_of_le (hle h),
      add_comm]

/-- **Frozen odds of the components of one decomposition.** In the decomposition of
`Universal.exists_M_eq_mixture_twoPowNeg_KP_add`, two members `i`, `j` of the family that give a
history `h` the same nonzero probability have shares in the ratio `2^{-V.KP i} / 2^{-V.KP j}`.
The ratio does not depend on `h`, and the constant `2^{-k}` of the embedding cancels.

These are the odds of the two components of this decomposition, not of the hypotheses in `M U`:
`V` is any prefix machine, and other choices of `V` decompose the same `M U` with other odds,
`⊤` and `0` included (`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero` in
`SOA.Stream.UniversalBridge`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_share_div_share_eq
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h = mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ h + ρ h) ∧
      ∀ (i j : ι) (h : List Bool), φ i h = φ j h → φ j h ≠ 0 →
        share (M U) (φ i) (2⁻¹ ^ k * twoPowNeg (V.KP i)) h /
            share (M U) (φ j) (2⁻¹ ^ k * twoPowNeg (V.KP j)) h =
          twoPowNeg (V.KP i) / twoPowNeg (V.KP j) := by
  obtain ⟨k, ρ, hρ, hM⟩ := hU.exists_M_eq_mixture_twoPowNeg_KP_add V hφ hsemi
  refine ⟨k, ρ, hρ, hM, fun i j h heq h0 => ?_⟩
  have hle : ∀ l, 2⁻¹ ^ k * twoPowNeg (V.KP l) * φ l h ≤ M U h := fun l => by
    rw [hM]
    exact (mul_le_mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ l h).trans le_self_add
  rw [share_div_share_of_eq (hle i) (hle j) heq h0 ((hsemi j).ne_top h)
    ((isSemimeasure_M U).ne_top h)]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

end Universal

/-! ### The switch machine: validation depends on the universal machine

This is the construction of `SOA.Solomonoff.LDependence` (`M_switch`,
`tendsto_cond_switch`: the choice of universal machine constrains a finite conditional
prediction only up to a factor that grows with the simulation constants, `cond_invariance`),
restated for `Validates`. It involves no experiment and no bridge. -/

section Switch

variable {β : Type} [Primcodable β]

/-- The switch machine simulates its second machine after every `k`-bit word other than
`k` zeros. -/
theorem switch_simulates_of_ne (k : ℕ) (U D : MonoMachine β) {c : List Bool} (hc : c.length = k)
    (hne : c ≠ List.replicate k false) : Simulates (switch k U D) D c := by
  have key : ∀ (ω : Tape) (m : ℕ),
      (switch k U D).run ((Tape.prepend c ω).take (k + m)) = D.run (ω.take m) := by
    intro ω m
    have := Tape.take_prepend_add c ω m
    rw [hc] at this
    rw [this, switch_run_append k U D c _ hc, ite_eq_right hne]
  intro ω h
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [switch_run_of_lt _ _ _ _ (by simpa using hnk)] at hn
      rw [List.prefix_nil.1 hn]
      exact ⟨0, List.nil_prefix⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by lia⟩
      rw [key] at hn
      exact ⟨m, hn⟩
  · rintro ⟨m, hm⟩
    exact ⟨k + m, by rwa [key]⟩

/-- **The switch machine as a mixture.** `M (switch k U D) = C * M D + ρ` with a semimeasure `ρ`
of total mass `1 - C ≤ 2^{-k}`: all but one of the `k`-bit words lead to `D`. -/
theorem exists_M_switch_eq (k : ℕ) (U D : MonoMachine β) :
    ∃ (C : ℝ≥0∞) (ρ : List β → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M (switch k U D) h = C * M D h + ρ h) ∧ C + ρ [] = 1 ∧ ρ [] ≤ 2⁻¹ ^ k := by
  let ι := {c : List Bool // c.length = k ∧ c ≠ List.replicate k false}
  have hw : ∀ i j : ι, i ≠ j → ¬ i.1 <+: j.1 := fun i j hij hp =>
    hij (Subtype.ext (hp.eq_of_length (i.2.1.trans j.2.1.symm)))
  have hs : ∀ i : ι, Simulates (switch k U D) D i.1 := fun i =>
    switch_simulates_of_ne k U D i.2.1 i.2.2
  refine ⟨∑' i : ι, 2⁻¹ ^ i.1.length, residual (switch k U D) fun i : ι => i.1,
    isSemimeasure_residual _ _, fun h => ?_, tsum_code_weight_add_residual_nil hw hs, ?_⟩
  · rw [M_eq_tsum_add_residual hw hs h, ENNReal.tsum_mul_right]
  · rw [← tapeMeasure_take_eq (List.length_replicate (n := k) (a := false))]
    refine measure_mono fun ω hω => ?_
    by_contra hne
    exact hω.2 (Set.mem_iUnion.2 ⟨⟨ω.take k, Tape.length_take _ _, hne⟩, by
      simp [Tape.length_take]⟩)

/-- **The switch result of `SOA.Solomonoff.LDependence`, in `Validates` form.** For every
monotone machine `D`, every history `x` that `D` can produce and every `ε ≠ 0`, some universal
machine validates `M D` after `x` at a level at most `ε`. The machine is `switch k U₀ D` for a
universal `U₀` and large `k`: all but `2^{-k}` of its prior mass runs `D`. The machine depends
on `D`, `x` and `ε`. -/
theorem exists_universal_validates {U₀ : MonoMachine β} (hU₀ : Universal U₀) (D : MonoMachine β)
    {x : List β} (hx : M D x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine β, Universal U ∧ ∃ ε' ≤ ε, Validates (M U) (M D) x ε' := by
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (a := ε * (2⁻¹ * M D x))
    (mul_ne_zero hε (mul_ne_zero (by simp) hx))
  obtain ⟨C, ρ, hρ, hdec, hK, hρ0⟩ := exists_M_switch_eq (n + 1) U₀ D
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 2⁻¹ ^ n :=
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) n.le_succ
  have hρhalf : ρ [] ≤ 2⁻¹ :=
    hρ0.trans (pow_le_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) n.succ_ne_zero)
  have hC : 2⁻¹ ≤ C := by
    by_contra hlt
    have := ENNReal.add_lt_add_of_lt_of_le (hρ.ne_top []) (not_le.1 hlt) hρhalf
    rw [hK, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this
  have hres : ρ x ≤ ε * (C * M D x) := by
    have h1 : ρ x ≤ ρ [] := by simpa using hρ.append_le [] x
    calc ρ x ≤ 2⁻¹ ^ n := h1.trans (hρ0.trans hpow)
      _ ≤ ε * (2⁻¹ * M D x) := hn.le
      _ ≤ ε * (C * M D x) := by gcongr
  have hA0 : C * M D x ≠ 0 :=
    mul_ne_zero (fun h0 => by rw [h0] at hC; simp at hC) hx
  have hν0 : M (switch (n + 1) U₀ D) x ≠ 0 := by
    rw [hdec]
    exact fun h0 => hA0 (add_eq_zero.1 h0).1
  have htop := (isSemimeasure_M (switch (n + 1) U₀ D)).ne_top x
  refine ⟨switch (n + 1) U₀ D, switch_universal (n + 1) D hU₀,
    1 - C * M D x / M (switch (n + 1) U₀ D) x, ?_,
    validates_of_eq_add (isSemimeasure_M D) hρ hdec hν0 htop⟩
  rw [tsub_le_iff_right]
  have hle : M (switch (n + 1) U₀ D) x ≤ ε * M (switch (n + 1) U₀ D) x + C * M D x := by
    calc M (switch (n + 1) U₀ D) x = C * M D x + ρ x := hdec x
      _ ≤ C * M D x + ε * (C * M D x) := by gcongr
      _ ≤ C * M D x + ε * M (switch (n + 1) U₀ D) x := by
        gcongr
        rw [hdec]
        exact le_self_add
      _ = ε * M (switch (n + 1) U₀ D) x + C * M D x := add_comm _ _
  calc (1 : ℝ≥0∞) = M (switch (n + 1) U₀ D) x / M (switch (n + 1) U₀ D) x :=
        (ENNReal.div_self hν0 htop).symm
    _ ≤ (ε * M (switch (n + 1) U₀ D) x + C * M D x) / M (switch (n + 1) U₀ D) x :=
        ENNReal.div_le_div_right hle _
    _ = ε + C * M D x / M (switch (n + 1) U₀ D) x := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hν0 htop]

end Switch

end SOA.Stream
