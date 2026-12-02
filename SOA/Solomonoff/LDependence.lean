import SOA.Solomonoff.PrefixUniversal
import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Complexity

set_option autoImplicit false

/-!
# How much universality constrains one-shot conditional predictions

Armstrong's question: does the choice of universal machine `L` fix the conditional prediction
`P_L(h' | h)` of a single anthropic question? The answer is a matched pair.

* **Invariance** (`Simulates.inv_two_pow_mul_cond_le`, `cond_invariance`). If `U` simulates `V`
  after a program of length `c` and `V` simulates `U` after one of length `c'`, then

    `2^{-(c + c')} · cond V h h' ≤ cond U h h' ≤ 2^{c + c'} · cond V h h'`

  for all `h`, `h'`. Two universal machines agree on every conditional prediction up to a factor
  fixed by their mutual simulation constants.
* **Sharpness** (`cond_switch_error`). For every machine `U`, every target machine `D`, every `h`
  with `M D h ≠ 0` and every `k ≥ 1`, the machine `switch k U D` (read `k` bits; all zeros: run
  `U` on the rest, otherwise `D`) simulates `U` after the `k` bits `0^k` (`switch_simulates`, so
  it is universal when `U` is: `switch_universal`), and its prediction of `h'` after `h` is
  within `2 · 2^{-k} / M D h` of `D`'s. So no bound on conditionals holds that does not grow
  with the simulation constants: `Universal.exists_cond_lt` makes any universal machine's
  `cond U [a] [b]` exceed another universal machine's by any factor.

The same holds in Armstrong's own class of program-then-stream machines (`IsProgramMachine`),
where no machine is `Universal` (`IsProgramMachine.not_universal`) and the right notion is
`ProgramUniversal`: the switch of two such machines over prefix-free languages is again one
(`isProgramMachine_switch`, `isPrefixFree_switchPrograms`), so its `M` is a `P_L`
(`M_switch_eq_tsum`), and it is program-universal when `U` is (`switch_programUniversal`); with
`U = prefixUniversalMachine α`, `cond_switch_error` applies unchanged.

## Main results

* `produces_switch`, `M_switch`: `M (switch k U D) = 2⁻¹ ^ k • M U + (1 - 2⁻¹ ^ k) • M D`.
* `Simulates.inv_two_pow_mul_cond_le`, `cond_invariance`: invariance.
* `cond_switch_error`, `tendsto_cond_switch`: sharpness, quantitative and as a limit.
* `Universal.exists_cond_lt`: negative test: the factor in invariance cannot be a constant
  independent of the machines.
* `ProgramUniversal`, `isProgramMachine_switch`, `M_switch_eq_tsum`, `switch_programUniversal`:
  the program-then-stream class.

## Fidelity

* What this says: universality (in either class) bounds a one-shot conditional prediction only
  up to the factor `2^{c + c'}` of invariance, and that factor is reached up to `2 · 2^{-k}`
  additively by machines at simulation constant `k`. Any argument that SOA gives a definite
  answer to a single anthropic question must constrain `L` beyond universality.
* Negative test: `Universal.exists_cond_lt`.
* Non-vacuity: universal machines exist (`universalMachine_universal`), and the closing
  `example` instantiates invariance for two of them.

References: monotone machines, Zvonkin–Levin (1970); Armstrong's `P_L`, `source/post.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-! ### The semimeasure of the switch machine -/

/-- The tapes on which `switch k U D` produces `h`: those starting with `k` zeros whose shift
makes `U` produce `h`, and the others, whose shift makes `D` produce `h`. -/
theorem produces_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    Produces (switch k U D) h =
      {ω | ω.take k ∈ ({List.replicate k false} : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces U h} ∪
      {ω | ω.take k ∈ ({List.replicate k false}ᶜ : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces D h} := by
  ext ω
  have key : ∀ m, (switch k U D).run (ω.take (k + m)) =
      if ω.take k = List.replicate k false then U.run ((Tape.shift k ω).take m)
      else D.run ((Tape.shift k ω).take m) := fun m => by
    rw [Tape.take_add, switch_run_append _ _ _ _ _ (Tape.length_take ω k)]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [switch_run_of_lt _ _ _ _ (by rw [Tape.length_take]; exact hnk), List.prefix_nil] at hn
      subst hn
      by_cases hz : ω.take k = List.replicate k false
      · exact Or.inl ⟨hz, by simp⟩
      · exact Or.inr ⟨hz, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      rw [key] at hn
      by_cases hz : ω.take k = List.replicate k false
      · rw [ite_eq_left hz] at hn
        exact Or.inl ⟨hz, m, hn⟩
      · rw [ite_eq_right hz] at hn
        exact Or.inr ⟨hz, m, hn⟩
  · rintro (⟨hz, m, hm⟩ | ⟨hz, m, hm⟩)
    · exact ⟨k + m, by rw [key, ite_eq_left hz]; exact hm⟩
    · exact ⟨k + m, by rw [key, ite_eq_right hz]; exact hm⟩

/-- The semimeasure of the switch machine is the `2⁻¹ ^ k`-mixture of those of `U` and `D`. -/
theorem M_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    M (switch k U D) h = 2⁻¹ ^ k * M U h + (1 - 2⁻¹ ^ k) * M D h := by
  have hz : tapeMeasure {ω : Tape | ω.take k ∈ ({List.replicate k false} : Set (List Bool))} =
      2⁻¹ ^ k :=
    tapeMeasure_take_eq List.length_replicate
  have hnz : tapeMeasure
      {ω : Tape | ω.take k ∈ ({List.replicate k false}ᶜ : Set (List Bool))} = 1 - 2⁻¹ ^ k := by
    rw [← hz, ← prob_compl_eq_one_sub (measurableSet_take_mem k _)]
    rfl
  unfold M
  rw [produces_switch, measure_union,
    tapeMeasure_take_mem_and_shift_mem _ _ (measurableSet_produces U h),
    tapeMeasure_take_mem_and_shift_mem _ _ (measurableSet_produces D h), hz, hnz]
  · exact Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1.1
  · exact (measurableSet_take_mem k ({List.replicate k false}ᶜ : Set (List Bool))).inter
      (measurable_shift k (measurableSet_produces D h))

/-! ### Invariance -/

/-- **Invariance of conditional predictions**, one side. If `U` simulates `V` after `w` and `V`
simulates `U` after `w'`, then `cond U h h' ≥ 2^{-(|w| + |w'|)} · cond V h h'`. -/
theorem Simulates.inv_two_pow_mul_cond_le {U V : MonoMachine α} {w w' : List Bool}
    (hUV : Simulates U V w) (hVU : Simulates V U w') (h h' : List α) :
    2⁻¹ ^ (w.length + w'.length) * cond V h h' ≤ cond U h h' := by
  have h2 : (2 : ℝ≥0∞) ^ w'.length * 2⁻¹ ^ w'.length = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hden : M U h ≤ 2 ^ w'.length * M V h := by
    calc M U h = 2 ^ w'.length * (2⁻¹ ^ w'.length * M U h) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ w'.length * M V h := mul_le_mul_right (hVU.dominates h) _
  have hinv : ((2 : ℝ≥0∞) ^ w'.length * M V h)⁻¹ = 2⁻¹ ^ w'.length * (M V h)⁻¹ := by
    rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ENNReal.inv_pow]
  calc 2⁻¹ ^ (w.length + w'.length) * cond V h h'
      = 2⁻¹ ^ w.length * M V (h ++ h') / (2 ^ w'.length * M V h) := by
        rw [cond, div_eq_mul_inv, div_eq_mul_inv, hinv, pow_add]; ring
    _ ≤ M U (h ++ h') / M U h := ENNReal.div_le_div (hUV.dominates _) hden

/-- **Invariance of conditional predictions.** Two universal machines simulate each other after
some programs `w`, `w'`, and then their conditional predictions agree within the factor
`2^{|w| + |w'|}`, for every history `h` and continuation `h'`. -/
theorem cond_invariance {U V : MonoMachine α} (hU : Universal U) (hV : Universal V) :
    ∃ w w' : List Bool, Simulates U V w ∧ Simulates V U w' ∧ ∀ h h' : List α,
      2⁻¹ ^ (w.length + w'.length) * cond V h h' ≤ cond U h h' ∧
        2⁻¹ ^ (w.length + w'.length) * cond U h h' ≤ cond V h h' := by
  obtain ⟨w, hw⟩ := hU V
  obtain ⟨w', hw'⟩ := hV U
  refine ⟨w, w', hw, hw', fun h h' => ⟨hw.inv_two_pow_mul_cond_le hw' h h', ?_⟩⟩
  rw [add_comm]
  exact hw'.inv_two_pow_mul_cond_le hw h h'

/-! ### Sharpness -/

/-- A `2⁻¹ ^ k`-mixture of `x` and `y` tends to `y`. -/
theorem tendsto_inv_two_pow_mix (x y : ℝ≥0∞) (hx : x ≠ ⊤) :
    Tendsto (fun k : ℕ => 2⁻¹ ^ k * x + (1 - 2⁻¹ ^ k) * y) atTop (𝓝 y) := by
  have h0 : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
  have h1 : Tendsto (fun k : ℕ => 1 - (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
  have := (ENNReal.Tendsto.mul_const (b := x) h0 (Or.inr hx)).add
    (ENNReal.Tendsto.mul_const (b := y) h1 (Or.inl one_ne_zero))
  simpa using this

/-- **Sharpness, as a limit.** For any machines `U` and `D` and any history `h` that `D` gives
positive weight, the switch machines `switch k U D` predict `h'` after `h` with probability
tending to `D`'s prediction. -/
theorem tendsto_cond_switch (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h')) := by
  unfold cond
  simp only [M_switch]
  exact ENNReal.Tendsto.div
    (tendsto_inv_two_pow_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U _)))
    (Or.inr hD)
    (tendsto_inv_two_pow_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U _)))
    (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one D _)))

/-- Perturbing the numerator and denominator of `X / Y` by an `A`-mixture moves it by at most
`2 * A / Y`. -/
theorem abs_mix_div_sub_div_le {A x y X Y : ℝ} (hA0 : 0 < A) (hA : A ≤ 1 / 2) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hX0 : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) :
    |(A * x + (1 - A) * X) / (A * y + (1 - A) * Y) - X / Y| ≤ 2 * A / Y := by
  have hDn : 0 < A * y + (1 - A) * Y := by nlinarith
  have hDn' : (1 - A) * Y ≤ A * y + (1 - A) * Y := by nlinarith
  rw [div_sub_div _ _ hDn.ne' hY.ne', abs_div, abs_of_pos (mul_pos hDn hY)]
  have hnum : (A * x + (1 - A) * X) * Y - (A * y + (1 - A) * Y) * X = A * (x * Y - y * X) := by
    ring
  rw [hnum, div_le_div_iff₀ (mul_pos hDn hY) hY, abs_mul, abs_of_pos hA0]
  have h1 : |x * Y - y * X| ≤ Y := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : A * |x * Y - y * X| * Y ≤ A * Y * Y := by
    have := mul_le_mul_of_nonneg_left h1 hA0.le
    nlinarith
  have h3 : A * Y * Y ≤ 2 * A * ((A * y + (1 - A) * Y) * Y) := by
    have : Y ≤ 2 * (A * y + (1 - A) * Y) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hA0.le hY.le)
    nlinarith
  linarith

/-- **Sharpness of invariance.** For `k ≥ 1` the machine `switch k U D`, which simulates `U`
after `k` bits (`switch_simulates`), predicts `h'` after `h` within `2 · 2^{-k} / M D h` of the
arbitrary target `D` (as real numbers). So `2 · 2^{-k} < ε · M D h` gives error `< ε`. -/
theorem cond_switch_error (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    |(cond (switch k U D) h h').toReal - (cond D h h').toReal| ≤
      2 * (2⁻¹ : ℝ) ^ k / (M D h).toReal := by
  have fin : ∀ (T : MonoMachine α) (g : List α), M T g ≠ ⊤ := fun T g =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one T g)
  have hreal : ∀ (T : MonoMachine α) (g : List α), (M T g).toReal ≤ 1 := fun T g =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using M_le_one T g)
  have ha : ((2⁻¹ : ℝ≥0∞) ^ k).toReal = (2⁻¹ : ℝ) ^ k := by
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hale : (2⁻¹ : ℝ≥0∞) ^ k ≤ 1 := pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
  have hfa : (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hale
  have hsub : (1 - (2⁻¹ : ℝ≥0∞) ^ k).toReal = 1 - (2⁻¹ : ℝ) ^ k := by
    rw [ENNReal.toReal_sub_of_le hale ENNReal.one_ne_top, ha, ENNReal.toReal_one]
  have hfs : (1 - (2⁻¹ : ℝ≥0∞) ^ k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  unfold cond
  simp only [M_switch]
  rw [ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_add (ENNReal.mul_ne_top hfa (fin _ _)) (ENNReal.mul_ne_top hfs (fin _ _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top hfa (fin _ _)) (ENNReal.mul_ne_top hfs (fin _ _))]
  simp only [ENNReal.toReal_mul, ha, hsub]
  apply abs_mix_div_sub_div_le
  · positivity
  · calc (2⁻¹ : ℝ) ^ k ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_mono (fin _ _) (M_append_le D h h')
  · exact ENNReal.toReal_pos hD (fin _ _)

/-! ### Program-universality -/

/-- `U` simulates every program-then-stream machine. -/
def ProgramUniversal (U : MonoMachine α) : Prop :=
  ∀ (T : MonoMachine α) (D : Set (List Bool)) (out : List Bool → ℕ → List α),
    IsProgramMachine T D out → ∃ c, Simulates U T c

theorem prefixUniversalMachine_programUniversal :
    ProgramUniversal (prefixUniversalMachine α) :=
  fun _ _ _ hT => prefixUniversalMachine_simulates hT

theorem Universal.programUniversal {U : MonoMachine α} (hU : Universal U) :
    ProgramUniversal U :=
  fun T _ _ _ => hU T

/-- A machine that simulates a program-universal machine is program-universal. -/
theorem Simulates.programUniversal {U V : MonoMachine α} {c : List Bool}
    (hUV : Simulates U V c) (hV : ProgramUniversal V) : ProgramUniversal U := by
  intro T D out hT
  obtain ⟨d, hd⟩ := hV T D out hT
  exact ⟨c ++ d, hUV.trans hd⟩

theorem switch_programUniversal (k : ℕ) {U : MonoMachine α} (D : MonoMachine α)
    (hU : ProgramUniversal U) : ProgramUniversal (switch k U D) :=
  (switch_simulates k U D).programUniversal hU

/-! ### Constant machines are program-then-stream machines -/

theorem isProgramMachine_const (h : List α) :
    IsProgramMachine (MonoMachine.const h) {[]} (fun _ _ => h) := by
  intro p
  refine ⟨fun _ _ _ => rfl, fun H => absurd List.nil_prefix (H [] rfl)⟩

theorem isPrefixFree_singleton_nil : IsPrefixFree ({[]} : Set (List Bool)) := by
  intro x hx y hy _
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

theorem M_const {h x : List α} (hx : x <+: h) : M (MonoMachine.const h) x = 1 := by
  have : Produces (MonoMachine.const h) x = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨0, hx⟩
  rw [M, this, measure_univ]

/-- Program-universality is not trivial: the silent machine cannot simulate a constant one. -/
theorem not_programUniversal_silent [Inhabited α] : ¬ ProgramUniversal (silentMachine α) :=
  fun hU =>
    let ⟨_, hc⟩ := hU _ _ _ (isProgramMachine_const [default])
    not_simulates_of_run_eq_nil (fun _ => rfl) (List.cons_ne_nil _ _) hc

/-! ### The switch of two program-then-stream machines -/

/-- Programs of the switch machine: `k` bits, then a program of `U` (after `k` zeros) or of
`D` (after any other `k` bits). -/
def switchPrograms (k : ℕ) (DU DD : Set (List Bool)) : Set (List Bool) :=
  {p | k ≤ p.length ∧ p.drop k ∈ (if p.take k = List.replicate k false then DU else DD)}

/-- Streams of the switch machine's programs. -/
def switchOut (k : ℕ) (outU outD : List Bool → ℕ → List α) (p : List Bool) (n : ℕ) : List α :=
  if p.take k = List.replicate k false then outU (p.drop k) n else outD (p.drop k) n

theorem isPrefixFree_switchPrograms (k : ℕ) {DU DD : Set (List Bool)} (hU : IsPrefixFree DU)
    (hD : IsPrefixFree DD) : IsPrefixFree (switchPrograms k DU DD) := by
  intro x ⟨hxk, hx⟩ y ⟨_, hy⟩ hxy
  have htake : y.take k = x.take k := by
    obtain ⟨t, rfl⟩ := hxy
    exact List.take_append_of_le_length hxk
  have hdrop : x.drop k <+: y.drop k := by
    obtain ⟨t, rfl⟩ := hxy
    rw [List.drop_append_of_le_length hxk]
    exact List.prefix_append _ _
  rw [htake] at hy
  have : x.drop k = y.drop k := by
    split_ifs at hx hy
    · exact hU _ hx _ hy hdrop
    · exact hD _ hx _ hy hdrop
  rw [← List.take_append_drop k x, ← List.take_append_drop k y, htake, this]

theorem isProgramMachine_switch (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) :
    IsProgramMachine (switch k U D) (switchPrograms k DU DD) (switchOut k outU outD) := by
  intro p
  constructor
  · rintro q ⟨hqk, hq⟩ hqp
    have hpk : k ≤ p.length := hqk.trans hqp.length_le
    have htake : p.take k = q.take k := by
      obtain ⟨t, rfl⟩ := hqp
      exact List.take_append_of_le_length hqk
    have hdrop : q.drop k <+: p.drop k := by
      obtain ⟨t, rfl⟩ := hqp
      rw [List.drop_append_of_le_length hqk]
      exact List.prefix_append _ _
    have hlen : (p.drop k).length - (q.drop k).length = p.length - q.length := by
      simp only [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop k p]
    rw [switch_run_append _ _ _ _ _ (by simp [hpk]), htake, ← hlen]
    unfold switchOut
    split_ifs with hz
    · simp only [hz, ite_true] at hq
      exact (hU _).1 _ hq hdrop
    · simp only [hz, ite_false] at hq
      exact (hD _).1 _ hq hdrop
  · intro H
    by_cases hpk : p.length < k
    · exact switch_run_of_lt _ _ _ _ hpk
    conv_lhs => rw [← List.take_append_drop k p]
    rw [switch_run_append _ _ _ _ _ (by simp; omega)]
    have hmem : ∀ r, (r ∈ (if p.take k = List.replicate k false then DU else DD)) →
        ¬ r <+: p.drop k := by
      intro r hr hrp
      refine H (p.take k ++ r) ⟨by simp; omega, ?_⟩ ?_
      · have hl : (p.take k).length = k := by simp; omega
        rw [List.take_left' hl, List.drop_left' hl]
        exact hr
      · have := (List.prefix_append_right_inj (p.take k)).2 hrp
        rwa [List.take_append_drop] at this
    split_ifs with hz
    · exact (hU _).2 fun r hr => hmem r (by simpa [hz] using hr)
    · exact (hD _).2 fun r hr => hmem r (by simpa [hz] using hr)

open scoped Classical in
/-- The switch machine's `M` is Armstrong's `P_L` for the language `switchPrograms`. -/
theorem M_switch_eq_tsum (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) (hDU : IsPrefixFree DU) (hDD : IsPrefixFree DD)
    {h : List α} (hh : h ≠ []) :
    M (switch k U D) h = ∑' q : switchPrograms k DU DD,
      if ∃ n, h <+: switchOut k outU outD q n then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length
      else 0 :=
  M_eq_tsum_of_programMachine (isPrefixFree_switchPrograms k hDU hDD)
    (isProgramMachine_switch k hU hD) hh

/-! ### The factor in invariance depends on the machines -/

theorem M_const_of_not_prefix {h x : List α} (hx : ¬x <+: h) : M (MonoMachine.const h) x = 0 := by
  have : Produces (MonoMachine.const h) x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, hn⟩ => hx hn
  rw [M, this, measure_empty]

/-- **Negative test: the factor in invariance depends on the machines.** For a universal `U`,
letters `a` and `b ≠ b'`, and any `C`, some universal machine predicts `b` after `a` with
probability less than `2^{-C}` times `U`'s. (Switch to the machine that always writes `a b'`.) -/
theorem Universal.exists_cond_lt {U : MonoMachine α} (hU : Universal U) {a b b' : α}
    (hb : b ≠ b') (C : ℕ) : ∃ V, Universal V ∧ cond V [a] [b] < 2⁻¹ ^ C * cond U [a] [b] := by
  have hD : M (MonoMachine.const [a, b']) [a] ≠ 0 := by
    rw [M_const (h := [a, b']) (x := [a]) ⟨[b'], rfl⟩]; exact one_ne_zero
  have h0 : cond (MonoMachine.const [a, b']) [a] [b] = 0 := by
    rw [cond, M_const_of_not_prefix (h := [a, b']) (x := [a] ++ [b]) (by simp [hb]), ENNReal.zero_div]
  have hpos : 0 < 2⁻¹ ^ C * cond U [a] [b] := by
    obtain ⟨w, hw⟩ := hU (MonoMachine.const [a, b])
    have hM : 2⁻¹ ^ w.length ≤ M U ([a] ++ [b]) := by
      have := hw.dominates ([a] ++ [b])
      rwa [M_const (h := [a, b]) (x := [a] ++ [b]) List.prefix_rfl, mul_one] at this
    refine ENNReal.mul_pos (by simp)
      (ENNReal.div_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U _))).ne'
    exact (lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _) hM).ne'
  have ht := tendsto_cond_switch U (MonoMachine.const [a, b']) [a] [b] hD
  rw [h0] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  exact ⟨_, switch_universal k _ hU, hk⟩

/-- Non-vacuity: the explicit universal machine and a switch built on it satisfy invariance. -/
example : ∃ w w' : List Bool, ∀ h h' : List Bool,
    2⁻¹ ^ (w.length + w'.length) * cond (universalMachine Bool) h h' ≤
      cond (switch 3 (universalMachine Bool) (silentMachine Bool)) h h' := by
  obtain ⟨w, w', -, -, hc⟩ := cond_invariance (switch_universal_universalMachine 3 (silentMachine Bool))
    (universalMachine_universal Bool)
  exact ⟨w, w', fun h h' => (hc h h').1⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.M_switch
#print axioms SOA.Solomonoff.cond_invariance
#print axioms SOA.Solomonoff.cond_switch_error
#print axioms SOA.Solomonoff.Universal.exists_cond_lt
#print axioms SOA.Solomonoff.M_switch_eq_tsum
