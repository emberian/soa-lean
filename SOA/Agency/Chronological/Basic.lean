import SOA.Stream.Semimeasure
import SOA.Stream.Mixture
import SOA.Stream.UniversalSemicomputable
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Chronological Semimeasures, Policies, Dualistic Coupling, and Environment Extraction

Core foundations for interactive sequential agency (Hutter 2005; Wyeth and Hutter 2025):

* `IsChronSemimeasure`, `IsChronMeasure`, `ChronDominates`, `isChronSemimeasure_tsum`, `echoEnv`.
* `IsPolicy`, `IsPolicyMeasure`, `uniformPolicy`, `detPolicy`.
* `dual`, `interleave`/`splitAlt`/`dualSeq`/`env`, and `interleaveSum`/`parseAlt`/`dualAlt`/`envAlt`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-! ## 1. Chronological semimeasures and measures -/

section ChronSemimeasure

variable {A E : Type*}

/-- A **chronological semimeasure** `ν(es ‖ as)` (written `ν as es`) assigns probabilities in `[0, 1]`
to equal-length action/percept histories (`|as| = |es|`), vanishes off-diagonal, and is
superadditive over the next percept `e : E` for every chosen next action `a : A`. -/
structure IsChronSemimeasure [Fintype E] (ν : List A → List E → ℝ≥0∞) : Prop where
  /-- Empty interaction has probability at most `1`. -/
  nil_le : ν [] [] ≤ 1
  /-- Off-diagonal histories (`|as| ≠ |es|`) carry zero mass. -/
  length_ne : ∀ {as : List A} {es : List E}, as.length ≠ es.length → ν as es = 0
  /-- Chronological superadditivity over percepts for each fixed next action `a`. -/
  chron_superadditive : ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ a : A, ∑ e : E, ν (as ++ [a]) (es ++ [e]) ≤ ν as es

/-- A **chronological measure** `μ(es ‖ as)` loses no percept mass at any step. -/
structure IsChronMeasure [Fintype E] (μ : List A → List E → ℝ≥0∞) : Prop where
  /-- Empty interaction has probability `1`. -/
  nil : μ [] [] = 1
  /-- Off-diagonal histories carry zero mass. -/
  length_ne : ∀ {as : List A} {es : List E}, as.length ≠ es.length → μ as es = 0
  /-- Exact additivity over percepts for each fixed next action `a`. -/
  chron_additive : ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ a : A, ∑ e : E, μ (as ++ [a]) (es ++ [e]) = μ as es

/-- Multiplicative dominance between chronological semimeasures (`ξ ≥^× ν`, Wyeth–Hutter Def. 5):
there is a finite nonzero constant `c` such that `c * ν as es ≤ ξ as es` for all `as, es`. -/
def ChronDominates (ξ ν : List A → List E → ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ (as : List A) (es : List E), c * ν as es ≤ ξ as es

theorem ChronDominates.refl (ν : List A → List E → ℝ≥0∞) : ChronDominates ν ν :=
  ⟨1, one_ne_zero, ENNReal.one_ne_top, fun _ _ => by simp⟩

theorem ChronDominates.trans {ξ η ν : List A → List E → ℝ≥0∞}
    (h₁ : ChronDominates ξ η) (h₂ : ChronDominates η ν) : ChronDominates ξ ν := by
  obtain ⟨c₁, hc₁0, hc₁t, h₁⟩ := h₁
  obtain ⟨c₂, hc₂0, hc₂t, h₂⟩ := h₂
  refine ⟨c₁ * c₂, mul_ne_zero hc₁0 hc₂0, ENNReal.mul_ne_top hc₁t hc₂t, fun as es => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_right (h₂ as es) c₁).trans (h₁ as es)

theorem IsChronMeasure.isChronSemimeasure [Fintype E] {μ : List A → List E → ℝ≥0∞}
    (hμ : IsChronMeasure μ) : IsChronSemimeasure μ where
  nil_le := hμ.nil.le
  length_ne := hμ.length_ne
  chron_superadditive as es hlen a := (hμ.chron_additive as es hlen a).le

namespace IsChronSemimeasure

variable [Fintype E] {ν : List A → List E → ℝ≥0∞}

theorem append_singleton_le (hν : IsChronSemimeasure ν) (as : List A) (es : List E)
    (a : A) (e : E) : ν (as ++ [a]) (es ++ [e]) ≤ ν as es := by
  by_cases hlen : as.length = es.length
  · exact (Finset.single_le_sum (f := fun e' => ν (as ++ [a]) (es ++ [e']))
      (fun _ _ => zero_le) (Finset.mem_univ e)).trans (hν.chron_superadditive as es hlen a)
  · rw [hν.length_ne (by simp [hlen])]
    exact zero_le

theorem le_nil (hν : IsChronSemimeasure ν) (as : List A) (es : List E) :
    ν as es ≤ ν [] [] := by
  by_cases hlen : as.length = es.length
  · induction as using List.reverseRecOn generalizing es with
    | nil =>
      have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
      subst hes
      exact le_rfl
    | append_singleton as₀ a ih =>
      rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
      · simp at hlen
      · simp only [List.length_append, List.length_singleton] at hlen
        exact (hν.append_singleton_le as₀ es₀ a e).trans (ih es₀ (by omega))
  · rw [hν.length_ne hlen]
    exact zero_le

theorem le_one (hν : IsChronSemimeasure ν) (as : List A) (es : List E) : ν as es ≤ 1 :=
  (hν.le_nil as es).trans hν.nil_le

theorem ne_top (hν : IsChronSemimeasure ν) (as : List A) (es : List E) : ν as es ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hν.le_one as es)

theorem append_eq_zero (hν : IsChronSemimeasure ν) {as : List A} {es : List E}
    (h0 : ν as es = 0) (as' : List A) (es' : List E) (hlen : as'.length = es'.length) :
    ν (as ++ as') (es ++ es') = 0 := by
  induction as' using List.reverseRecOn generalizing es' with
  | nil =>
    have hes' : es' = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes'
    simpa using h0
  | append_singleton as₁ a ih =>
    rcases List.eq_nil_or_concat' es' with rfl | ⟨es₁, e, rfl⟩
    · simp at hlen
    · simp only [List.length_append, List.length_singleton] at hlen
      rw [← List.append_assoc, ← List.append_assoc]
      exact le_antisymm ((hν.append_singleton_le _ _ a e).trans (ih es₁ (by omega)).le) zero_le

/-- Fixing any infinite action stream `a : ℕ → A` turns a chronological semimeasure into an
ordinary `SOA.Stream.IsSemimeasure` over percept histories `List E`. -/
theorem slice_isSemimeasure (hν : IsChronSemimeasure ν) (a : ℕ → A) :
    IsSemimeasure (fun es : List E => ν (List.ofFn fun i : Fin es.length => a i) es) where
  nil_le := by simpa using hν.nil_le
  superadditive es s := by
    have hfn : ∀ e : E,
        (List.ofFn fun i : Fin (es ++ [e]).length => a i) =
          (List.ofFn fun i : Fin es.length => a i) ++ [a es.length] := by
      intro e
      have hlen : (es ++ [e]).length = es.length + 1 := by simp
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        have hj' : j < es.length + 1 := by simpa using hj₁
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj') with hlt | rfl
        · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        · rw [List.getElem_ofFn]
          dsimp only
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    simp only [hfn]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans
      (hν.chron_superadditive _ es (by simp) (a es.length))

end IsChronSemimeasure

/-- Countable weighted mixtures of chronological semimeasures are chronological semimeasures. -/
theorem isChronSemimeasure_tsum {ι : Type*} [Fintype E] {w : ι → ℝ≥0∞}
    {ν : ι → List A → List E → ℝ≥0∞} (hw : ∑' i, w i ≤ 1)
    (hν : ∀ i, IsChronSemimeasure (ν i)) :
    IsChronSemimeasure (fun as es => ∑' i, w i * ν i as es) where
  nil_le := calc
    ∑' i, w i * ν i [] [] ≤ ∑' i, w i * 1 :=
      tsum_le_tsum fun i => mul_le_mul_right (hν i).nil_le (w i)
    _ = ∑' i, w i := by simp
    _ ≤ 1 := hw
  length_ne hlen := by
    simp only [(hν _).length_ne hlen, mul_zero, tsum_zero]
  chron_superadditive as es hlen a := by
    rw [(Summable.tsum_finsetSum (f := fun e i => w i * ν i (as ++ [a]) (es ++ [e]))
      (s := Finset.univ) (fun _ _ => CompleteLattice.summable)).symm]
    refine tsum_le_tsum fun i => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right ((hν i).chron_superadditive as es hlen a) (w i)

/-- The canonical dyadic prior weights `2^{-(i + 1)}` sum to `1`. -/
theorem tsum_geometric_two_inv_succ : (∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1)) = 1 := by
  simp only [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-! ### The echo environment `μ_id` and failure of action-subadditivity -/

/-- The identity/echo environment `μ_id` (`2505.17882` eq. (10)): at every step the percept equals
the action just taken (`μ_id(e_{1:t} ‖ a_{1:t}) = [[a_{1:t} = e_{1:t}]]`). -/
def echoEnv (A : Type*) [DecidableEq A] (as es : List A) : ℝ≥0∞ :=
  if as = es then 1 else 0

theorem isChronMeasure_echoEnv [Fintype A] [DecidableEq A] : IsChronMeasure (echoEnv A) where
  nil := by simp [echoEnv]
  length_ne hlen := by
    simp only [echoEnv, ite_eq_right_iff]
    rintro rfl
    exact absurd rfl hlen
  chron_additive as es _ a := by
    by_cases h : as = es
    · subst h
      have : ∀ e : A, echoEnv A (as ++ [a]) (as ++ [e]) = if a = e then 1 else 0 := fun e => by
        simp [echoEnv]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp [echoEnv]
    · have : ∀ e : A, echoEnv A (as ++ [a]) (es ++ [e]) = 0 := fun e => by
        simp only [echoEnv, ite_eq_right_iff]
        intro heq
        by_cases hl : as.length = es.length
        · exact absurd (List.append_inj_left heq hl) h
        · have := congrArg List.length heq
          simp at this
          exact absurd this hl
      simp only [this, Finset.sum_const_zero]
      simp [echoEnv, h]

theorem isChronSemimeasure_echoEnv [Fintype A] [DecidableEq A] :
    IsChronSemimeasure (echoEnv A) :=
  isChronMeasure_echoEnv.isChronSemimeasure

theorem lowerSemicomputable_echoEnv {α : Type} [Primcodable α] [DecidableEq α] :
    LowerSemicomputable (fun p : List α × List α => echoEnv α p.1 p.2) := by
  have heq : Computable fun p : List α × List α => decide (p.1 = p.2) := by
    computable_tac
  have hite := LowerSemicomputable.ite heq
    LowerSemicomputable.const_one LowerSemicomputable.const_zero
  have hfun : (fun p : List α × List α => if decide (p.1 = p.2) = true then (1 : ℝ≥0∞) else 0) =
      fun p : List α × List α => echoEnv α p.1 p.2 := by
    funext p; simp [echoEnv]
  rwa [hfun] at hite

/-- **Sharpness / Negative Test (`2505.17882` §3, note after Def. 4)**: A chronological measure is
*not* subadditive over actions. On `echoEnv A`, summing `μ_id([a] ‖ [a])` over `a : A` yields
`|A| > 1 = μ_id([] ‖ [])` whenever `|A| ≥ 2`. -/
theorem echoEnv_sum_actions_eq_card [Fintype A] [DecidableEq A] :
    ∑ a : A, echoEnv A [a] [a] = Fintype.card A := by
  simp [echoEnv]

theorem echoEnv_sum_actions_gt_one [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A) :
    echoEnv A [] [] < ∑ a : A, echoEnv A [a] [a] := by
  rw [echoEnv_sum_actions_eq_card]
  simp only [echoEnv, ↓reduceIte]
  exact_mod_cast (show 1 < Fintype.card A by omega)

end ChronSemimeasure

/-! ## 2. Chronological policies, dualistic coupling, and environment extraction -/

section DualAndEnv

variable {A E α : Type*}

/-- A **chronological policy** `π(a_{1:t} ‖ e_{1:t-1})` (represented on `(as, es)`):
* `π [] [] ≤ 1`;
* `percept_invariant` (causality): action `a_{t+1}` is chosen before `e_{t+1}` is observed, so
  `π (as ++ [a]) (es ++ [e]) = π (as ++ [a]) es` whenever `|as| = |es|`;
* `action_superadditive`: `∑ a, π (as ++ [a]) es ≤ π as es` whenever `|as| = |es|`. -/
structure IsPolicy [Fintype A] (π : List A → List E → ℝ≥0∞) : Prop where
  nil_le : π [] [] ≤ 1
  percept_invariant : ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ (a : A) (e : E), π (as ++ [a]) (es ++ [e]) = π (as ++ [a]) es
  action_superadditive : ∀ (as : List A) (es : List E), as.length = es.length →
    ∑ a : A, π (as ++ [a]) es ≤ π as es

/-- A **proper (non-defective) policy measure** loses no action mass at any step. -/
structure IsPolicyMeasure [Fintype A] (π : List A → List E → ℝ≥0∞) : Prop where
  nil : π [] [] = 1
  percept_invariant : ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ (a : A) (e : E), π (as ++ [a]) (es ++ [e]) = π (as ++ [a]) es
  action_additive : ∀ (as : List A) (es : List E), as.length = es.length →
    ∑ a : A, π (as ++ [a]) es = π as es

theorem IsPolicyMeasure.isPolicy [Fintype A] {π : List A → List E → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) : IsPolicy π where
  nil_le := hπ.nil.le
  percept_invariant := hπ.percept_invariant
  action_superadditive as es hlen := (hπ.action_additive as es hlen).le

namespace IsPolicy

variable [Fintype A] {π : List A → List E → ℝ≥0∞}

theorem append_action_le (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) : π (as ++ [a]) es ≤ π as es :=
  (Finset.single_le_sum (f := fun a' => π (as ++ [a']) es)
    (fun _ _ => zero_le) (Finset.mem_univ a)).trans (hπ.action_superadditive as es hlen)

theorem append_both_le (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) (e : E) : π (as ++ [a]) (es ++ [e]) ≤ π as es := by
  rw [hπ.percept_invariant as es hlen a e]
  exact hπ.append_action_le hlen a

theorem le_nil_of_length_eq (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) : π as es ≤ π [] [] := by
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes
    exact le_rfl
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    · simp only [List.length_append, List.length_singleton] at hlen
      exact (hπ.append_both_le (by omega) a e).trans (ih (by omega))

theorem le_one_of_length_eq (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) : π as es ≤ 1 :=
  (hπ.le_nil_of_length_eq hlen).trans hπ.nil_le

theorem ne_top_of_length_eq (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) : π as es ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hπ.le_one_of_length_eq hlen)

theorem append_action_ne_top (hπ : IsPolicy π) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) : π (as ++ [a]) es ≠ ⊤ :=
  ne_top_of_le_ne_top (hπ.ne_top_of_length_eq hlen) (hπ.append_action_le hlen a)

end IsPolicy

/-- The uniform random policy `π_unif(a_{1:t} ‖ e_{<t}) = |A|^{-t}`. -/
noncomputable def uniformPolicy (A E : Type*) [Fintype A] (as : List A) (_ : List E) : ℝ≥0∞ :=
  ((Fintype.card A : ℝ≥0∞)⁻¹) ^ as.length

theorem isPolicyMeasure_uniformPolicy [Fintype A] [Nonempty A] :
    IsPolicyMeasure (uniformPolicy A E) where
  nil := by simp [uniformPolicy]
  percept_invariant _ _ _ _ _ := rfl
  action_additive as es _ := by
    simp only [uniformPolicy, List.length_append, List.length_singleton, pow_succ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card A : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      mul_one]

theorem uniformPolicy_ne_zero [Fintype A] [Nonempty A] (as : List A) (es : List E) :
    uniformPolicy A E as es ≠ 0 := by
  simp only [uniformPolicy]
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))

theorem lowerSemicomputable_uniformPolicy {A E : Type} [Primcodable A] [Primcodable E]
    [Fintype A] :
    LowerSemicomputable (fun p : List A × List E => uniformPolicy A E p.1 p.2) := by
  have hg : Computable₂ fun (p : List A × List E) (_ : ℕ) => (1, Fintype.card A ^ p.1.length) := by
    computable_tac
  refine ⟨fun p _ => (1, Fintype.card A ^ p.1.length), hg,
    fun _ => monotone_const, fun p => ?_⟩
  rw [iSup_const]
  simp [uniformPolicy, ENNReal.inv_pow, div_eq_mul_inv]

/-- A deterministic policy induced by an action-selection rule `act : List A → List E → A`. -/
def detPolicy [DecidableEq A] [Inhabited A] (act : List A → List E → A)
    (as : List A) (es : List E) : ℝ≥0∞ :=
  if (List.range as.length).all (fun i => decide (as.getI i = act (as.take i) (es.take i)))
  then 1 else 0

@[simp] theorem detPolicy_nil [DecidableEq A] [Inhabited A] (act : List A → List E → A) :
    detPolicy act [] [] = 1 := by simp [detPolicy]

theorem detPolicy_percept_invariant [DecidableEq A] [Inhabited A] (act : List A → List E → A)
    {as : List A} {es : List E} (hlen : as.length = es.length) (a : A) (e : E) :
    detPolicy act (as ++ [a]) (es ++ [e]) = detPolicy act (as ++ [a]) es := by
  suffices ((List.range (as ++ [a]).length).all
      fun i => decide ((as ++ [a]).getI i = act ((as ++ [a]).take i) ((es ++ [e]).take i))) =
      ((List.range (as ++ [a]).length).all
      fun i => decide ((as ++ [a]).getI i = act ((as ++ [a]).take i) (es.take i))) by
    simp only [detPolicy, this]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_range, List.length_append, List.length_singleton]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [List.take_append_of_le_length (l₁ := es) (by omega)]

theorem detPolicy_append_action [DecidableEq A] [Inhabited A] (act : List A → List E → A)
    {as : List A} {es : List E} (hlen : as.length = es.length) (a : A) :
    detPolicy act (as ++ [a]) es = if a = act as es then detPolicy act as es else 0 := by
  simp only [detPolicy, List.length_append, List.length_singleton, List.range_succ,
    List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  have hpre : (List.range as.length).all
      (fun i => decide ((as ++ [a]).getI i = act ((as ++ [a]).take i) (es.take i))) =
      (List.range as.length).all
      (fun i => decide (as.getI i = act (as.take i) (es.take i))) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp only [List.mem_range]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [List.getI_eq_getElem _ (by simp; omega), List.getI_eq_getElem _ hi,
      List.getElem_append_left hi, List.take_append_of_le_length hi.le]
  have hlast : (as ++ [a]).getI as.length = a := by
    rw [List.getI_eq_getElem _ (by simp)]
    simp
  have htakeA : (as ++ [a]).take as.length = as := List.take_left' rfl
  have htakeE : es.take as.length = es := by rw [hlen, List.take_length]
  rw [hpre, hlast, htakeA, htakeE]
  by_cases ha : a = act as es
  · simp [ha]
  · simp [ha]

theorem isPolicyMeasure_detPolicy [Fintype A] [Inhabited A] [DecidableEq A]
    (act : List A → List E → A) : IsPolicyMeasure (detPolicy act) where
  nil := detPolicy_nil act
  percept_invariant _ _ hlen a e := detPolicy_percept_invariant act hlen a e
  action_additive as es hlen := by
    simp only [detPolicy_append_action act hlen]
    simp

theorem detPolicy_zero_or_one [DecidableEq A] [Inhabited A] (act : List A → List E → A)
    (as : List A) (es : List E) : detPolicy act as es = 0 ∨ detPolicy act as es = 1 := by
  simp only [detPolicy]
  split_ifs <;> simp

/-! ### Pair-stream dualistic coupling `dual ν π : List (A × E) → ℝ≥0∞` -/

/-- **Dualistic coupling on action-percept pairs** (`dual ν π : List (A × E) → ℝ≥0∞`,
Wyeth–Hutter §4): `dual ν π æ_{1:t} = π(a_{1:t} ‖ e_{<t}) * ν(e_{1:t} ‖ a_{1:t})`. -/
noncomputable def dual (ν : List A → List E → ℝ≥0∞) (π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) : ℝ≥0∞ :=
  π (h.map Prod.fst) (h.map Prod.snd) * ν (h.map Prod.fst) (h.map Prod.snd)

@[simp] theorem dual_apply (ν : List A → List E → ℝ≥0∞) (π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) :
    dual ν π h = π (h.map Prod.fst) (h.map Prod.snd) * ν (h.map Prod.fst) (h.map Prod.snd) :=
  rfl

/-- Telescoping factorization of `dual ν π` into step-by-step action and percept conditionals
`∏_{i < t} (π(a_{≤i} ‖ e_{<i}) / π(a_{<i} ‖ e_{<i})) * (ν(e_{≤i} ‖ a_{≤i}) / ν(e_{<i} ‖ a_{<i}))`. -/
theorem dual_eq_prod_cond [Fintype A] [Fintype E] {ν π : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hν1 : ν [] [] = 1)
    (hπ : IsPolicy π) (hπ1 : π [] [] = 1) (h : List (A × E)) :
    dual ν π h =
      ∏ i ∈ Finset.range h.length,
        ((π ((h.take (i + 1)).map Prod.fst) ((h.take i).map Prod.snd) /
            π ((h.take i).map Prod.fst) ((h.take i).map Prod.snd)) *
          (ν ((h.take (i + 1)).map Prod.fst) ((h.take (i + 1)).map Prod.snd) /
            ν ((h.take i).map Prod.fst) ((h.take i).map Prod.snd))) := by
  induction h using List.reverseRecOn with
  | nil => simp [dual, hν1, hπ1]
  | append_singleton h₀ p ih =>
    rcases p with ⟨a, e⟩
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
    have hprev :
        ∏ x ∈ Finset.range h₀.length,
          ((π (((h₀ ++ [(a, e)]).take (x + 1)).map Prod.fst)
              (((h₀ ++ [(a, e)]).take x).map Prod.snd) /
            π (((h₀ ++ [(a, e)]).take x).map Prod.fst)
              (((h₀ ++ [(a, e)]).take x).map Prod.snd)) *
          (ν (((h₀ ++ [(a, e)]).take (x + 1)).map Prod.fst)
              (((h₀ ++ [(a, e)]).take (x + 1)).map Prod.snd) /
            ν (((h₀ ++ [(a, e)]).take x).map Prod.fst)
              (((h₀ ++ [(a, e)]).take x).map Prod.snd))) = dual ν π h₀ := by
      rw [ih]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [List.take_append_of_le_length hx.le, List.take_append_of_le_length (by omega)]
    rw [hprev]
    have htake0 : (h₀ ++ [(a, e)]).take h₀.length = h₀ := List.take_left' rfl
    have htake1 : (h₀ ++ [(a, e)]).take (h₀.length + 1) = h₀ ++ [(a, e)] := by simp
    rw [htake0, htake1]
    set as := h₀.map Prod.fst
    set es := h₀.map Prod.snd
    have hlen : as.length = es.length := by simp [as, es]
    simp only [dual, List.map_append, List.map_singleton]
    change π (as ++ [a]) (es ++ [e]) * ν (as ++ [a]) (es ++ [e]) =
      (π as es * ν as es) *
        ((π (as ++ [a]) es / π as es) * (ν (as ++ [a]) (es ++ [e]) / ν as es))
    rw [hπ.percept_invariant as es hlen a e]
    by_cases hπ0 : π as es = 0
    · have hπa0 : π (as ++ [a]) es = 0 :=
        le_antisymm ((hπ.append_action_le hlen a).trans hπ0.le) zero_le
      simp [hπ0, hπa0]
    · by_cases hν0 : ν as es = 0
      · have hνa0 : ν (as ++ [a]) (es ++ [e]) = 0 :=
          le_antisymm ((hν.append_singleton_le as es a e).trans hν0.le) zero_le
        simp [hν0, hνa0]
      · have hcπ : π as es * (π (as ++ [a]) es / π as es) = π (as ++ [a]) es :=
          ENNReal.mul_div_cancel hπ0 (hπ.ne_top_of_length_eq hlen)
        have hcν : ν as es * (ν (as ++ [a]) (es ++ [e]) / ν as es) = ν (as ++ [a]) (es ++ [e]) :=
          ENNReal.mul_div_cancel hν0 (hν.ne_top as es)
        calc π (as ++ [a]) es * ν (as ++ [a]) (es ++ [e])
            = (π as es * (π (as ++ [a]) es / π as es)) *
                (ν as es * (ν (as ++ [a]) (es ++ [e]) / ν as es)) := by
              rw [hcπ, hcν]
          _ = (π as es * ν as es) *
                ((π (as ++ [a]) es / π as es) * (ν (as ++ [a]) (es ++ [e]) / ν as es)) := by
              ring

theorem isSemimeasure_dual [Fintype A] [Fintype E] {ν π : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hπ : IsPolicy π) : IsSemimeasure (dual ν π) where
  nil_le := by
    simp only [dual, List.map_nil]
    exact mul_le_one' hπ.nil_le hν.nil_le
  superadditive h s := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans ?_
    rw [Fintype.sum_prod_type]
    set as := h.map Prod.fst
    set es := h.map Prod.snd
    have hlen : as.length = es.length := by simp [as, es]
    have hstep : ∀ a : A, ∑ e : E, dual ν π (h ++ [(a, e)]) =
        π (as ++ [a]) es * ∑ e : E, ν (as ++ [a]) (es ++ [e]) := by
      intro a
      simp only [dual, List.map_append, List.map_singleton]
      change ∑ e : E, π (as ++ [a]) (es ++ [e]) * ν (as ++ [a]) (es ++ [e]) = _
      simp only [hπ.percept_invariant as es hlen a, ← Finset.mul_sum]
    simp only [hstep]
    calc ∑ a : A, π (as ++ [a]) es * ∑ e : E, ν (as ++ [a]) (es ++ [e])
        ≤ ∑ a : A, π (as ++ [a]) es * ν as es :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right (hν.chron_superadditive as es hlen a) _
      _ = (∑ a : A, π (as ++ [a]) es) * ν as es := (Finset.sum_mul ..).symm
      _ ≤ π as es * ν as es := mul_le_mul_left (hπ.action_superadditive as es hlen) _

theorem isMeasure_dual [Fintype A] [Fintype E] {ν π : List A → List E → ℝ≥0∞}
    (hν : IsChronMeasure ν) (hπ : IsPolicyMeasure π) : IsMeasure (dual ν π) where
  nil := by simp [dual, hν.nil, hπ.nil]
  additive h := by
    rw [Fintype.sum_prod_type]
    set as := h.map Prod.fst
    set es := h.map Prod.snd
    have hlen : as.length = es.length := by simp [as, es]
    have hstep : ∀ a : A, ∑ e : E, dual ν π (h ++ [(a, e)]) =
        π (as ++ [a]) es * ∑ e : E, ν (as ++ [a]) (es ++ [e]) := by
      intro a
      simp only [dual, List.map_append, List.map_singleton]
      change ∑ e : E, π (as ++ [a]) (es ++ [e]) * ν (as ++ [a]) (es ++ [e]) = _
      simp only [hπ.percept_invariant as es hlen a, ← Finset.mul_sum]
    simp only [hstep, hν.chron_additive as es hlen, ← Finset.sum_mul,
      hπ.action_additive as es hlen]
    rfl

theorem lowerSemicomputable_dual {A E : Type} [Primcodable A] [Primcodable E]
    {ν π : List A → List E → ℝ≥0∞}
    (hν : LowerSemicomputable fun p : List A × List E => ν p.1 p.2)
    (hπ : LowerSemicomputable fun p : List A × List E => π p.1 p.2) :
    LowerSemicomputable (dual ν π) := by
  have hproj : Computable fun h : List (A × E) => (h.map Prod.fst, h.map Prod.snd) := by
    computable_tac
  exact (hπ.comp hproj).mul (hν.comp hproj)

/-! ### Alternating streams (`interleave`, `splitAlt`, `dualSeq`, `env`) -/

/-- Interleave equal-length action and percept lists `[a_1, e_1, ..., a_t, e_t]`. -/
def interleave : List α → List α → List α
  | [], [] => []
  | a :: as, e :: es => a :: e :: interleave as es
  | _, _ => []

/-- Split an alternating sequence `[a_1, e_1, a_2, e_2, ...]` into `(actions, percepts)`.
On odd-length lists `interleave as es ++ [a]`, returns `(as ++ [a], es)`. -/
def splitAlt : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: e :: rest => (a :: (splitAlt rest).1, e :: (splitAlt rest).2)

@[simp] theorem interleave_nil : interleave ([] : List α) [] = [] := rfl

theorem interleave_append_singleton {as es : List α} (hlen : as.length = es.length)
    (a e : α) : interleave (as ++ [a]) (es ++ [e]) = interleave as es ++ [a, e] := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp [interleave, @ih es (by omega)]

theorem length_interleave {as es : List α} (hlen : as.length = es.length) :
    (interleave as es).length = 2 * as.length := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp only [interleave, List.length_cons, @ih es (by omega)]
      omega

@[simp] theorem splitAlt_interleave {as es : List α} (hlen : as.length = es.length) :
    splitAlt (interleave as es) = (as, es) := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp [interleave, splitAlt, @ih es (by omega)]

theorem splitAlt_interleave_append_action {as es : List α} (hlen : as.length = es.length)
    (a : α) : splitAlt (interleave as es ++ [a]) = (as ++ [a], es) := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp [interleave, splitAlt, @ih es (by omega)]

/-- Every list over `α` is either `interleave as es` (even length) or `interleave as es ++ [a]`
(odd length), with `as.length = es.length`. -/
theorem even_or_odd_interleave :
    ∀ x : List α,
      (∃ as es, as.length = es.length ∧ x = interleave as es) ∨
      (∃ as es a, as.length = es.length ∧ x = interleave as es ++ [a])
  | [] => .inl ⟨[], [], rfl, rfl⟩
  | [a] => .inr ⟨[], [], a, rfl, rfl⟩
  | a₀ :: e₀ :: rest => by
    rcases even_or_odd_interleave rest with ⟨as, es, hlen, rfl⟩ | ⟨as, es, a, hlen, rfl⟩
    · exact .inl ⟨a₀ :: as, e₀ :: es, by simp [hlen], rfl⟩
    · exact .inr ⟨a₀ :: as, e₀ :: es, a, by simp [hlen], rfl⟩

/-- **Alternating-stream dualistic coupling** (`dualSeq ν π : List α → ℝ≥0∞`, Wyeth–Hutter §§3–5):
places actions at even indices `0, 2, ...` and percepts at odd indices `1, 3, ...`. -/
noncomputable def dualSeq (ν π : List α → List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ :=
  let p := splitAlt x
  π p.1 p.2 * ν (p.1.take p.2.length) p.2

@[simp] theorem dualSeq_nil (ν π : List α → List α → ℝ≥0∞) :
    dualSeq ν π [] = π [] [] * ν [] [] := rfl

@[simp] theorem dualSeq_interleave {ν π : List α → List α → ℝ≥0∞} {as es : List α}
    (hlen : as.length = es.length) :
    dualSeq ν π (interleave as es) = π as es * ν as es := by
  simp [dualSeq, splitAlt_interleave hlen, ← hlen]

theorem dualSeq_interleave_append_action {ν π : List α → List α → ℝ≥0∞} {as es : List α}
    (hlen : as.length = es.length) (a : α) :
    dualSeq ν π (interleave as es ++ [a]) = π (as ++ [a]) es * ν as es := by
  have htake : (as ++ [a]).take es.length = as := by
    rw [← hlen]; exact List.take_left' rfl
  simp [dualSeq, splitAlt_interleave_append_action hlen, htake]

theorem isSemimeasure_dualSeq [Fintype α] {ν π : List α → List α → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hπ : IsPolicy π) : IsSemimeasure (dualSeq ν π) where
  nil_le := by
    rw [dualSeq_nil]
    exact mul_le_one' hπ.nil_le hν.nil_le
  superadditive x s := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans ?_
    rcases even_or_odd_interleave x with ⟨as, es, hlen, rfl⟩ | ⟨as, es, a, hlen, rfl⟩
    · simp only [dualSeq_interleave_append_action hlen, dualSeq_interleave hlen, ← Finset.sum_mul]
      exact mul_le_mul_left (hπ.action_superadditive as es hlen) _
    · have hterm : ∀ e : α,
          dualSeq ν π (interleave as es ++ [a] ++ [e]) =
            π (as ++ [a]) es * ν (as ++ [a]) (es ++ [e]) := by
        intro e
        rw [List.append_assoc, List.singleton_append, ← interleave_append_singleton hlen,
          dualSeq_interleave (by simp [hlen]), hπ.percept_invariant as es hlen a e]
      simp only [hterm, ← Finset.mul_sum, dualSeq_interleave_append_action hlen]
      exact mul_le_mul_right (hν.chron_superadditive as es hlen a) _

theorem isMeasure_dualSeq [Fintype α] {ν π : List α → List α → ℝ≥0∞}
    (hν : IsChronMeasure ν) (hπ : IsPolicyMeasure π) : IsMeasure (dualSeq ν π) where
  nil := by simp [hν.nil, hπ.nil]
  additive x := by
    rcases even_or_odd_interleave x with ⟨as, es, hlen, rfl⟩ | ⟨as, es, a, hlen, rfl⟩
    · simp only [dualSeq_interleave_append_action hlen, dualSeq_interleave hlen, ← Finset.sum_mul,
        hπ.action_additive as es hlen]
    · have hterm : ∀ e : α,
          dualSeq ν π (interleave as es ++ [a] ++ [e]) =
            π (as ++ [a]) es * ν (as ++ [a]) (es ++ [e]) := by
        intro e
        rw [List.append_assoc, List.singleton_append, ← interleave_append_singleton hlen,
          dualSeq_interleave (by simp [hlen]), hπ.percept_invariant as es hlen a e]
      simp only [hterm, ← Finset.mul_sum, dualSeq_interleave_append_action hlen,
        hν.chron_additive as es hlen a]

private theorem foldr_swap_eq_splitAlt :
    ∀ l : List α, l.foldr (fun x (p : List α × List α) => (x :: p.2, p.1)) ([], []) = splitAlt l
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [splitAlt, foldr_swap_eq_splitAlt rest]

theorem primrec_splitAlt {α : Type} [Primcodable α] : Primrec (splitAlt (α := α)) := by
  have h := Primrec.list_foldr (f := fun l : List α => l)
    (g := fun _ => (([] : List α), ([] : List α)))
    (h := fun _ (xp : α × (List α × List α)) => (xp.1 :: xp.2.2, xp.2.1))
    Primrec.id (Primrec.const ([], []))
    (Primrec.pair
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact h.of_eq foldr_swap_eq_splitAlt

theorem lowerSemicomputable_dualSeq {α : Type} [Primcodable α]
    {ν π : List α → List α → ℝ≥0∞}
    (hν : LowerSemicomputable fun p : List α × List α => ν p.1 p.2)
    (hπ : LowerSemicomputable fun p : List α × List α => π p.1 p.2) :
    LowerSemicomputable (dualSeq ν π) := by
  have hsp : Computable (splitAlt (α := α)) := primrec_splitAlt.to_comp
  have hargν : Computable fun x : List α =>
      ((splitAlt x).1.take (splitAlt x).2.length, (splitAlt x).2) := by
    computable_tac [hsp]
  exact (hπ.comp hsp).mul (hν.comp hargν)

/-! ### Environment extraction `env` (and general-alphabet `envAlt`, `dualAlt`) -/

/-- Auxiliary environment extraction from prefix `pre` along alternating lists. -/
noncomputable def envAt (ξ : List α → ℝ≥0∞) : List α → List α → List α → ℝ≥0∞
  | _, [], [] => 1
  | pre, a :: as, e :: es =>
    (ξ (pre ++ [a, e]) / ξ (pre ++ [a])) * envAt ξ (pre ++ [a, e]) as es
  | _, _, _ => 0

/-- **Environment extraction** (`env ξ`, Wyeth–Hutter §4): converts a sequence distribution `ξ`
over interleaved action/percept histories into a chronological environment
`env(ξ)(e_{1:t} ‖ a_{1:t}) = ∏_{i=1}^t ξ(æ_{<i} a_i e_i) / ξ(æ_{<i} a_i)`. -/
noncomputable def env (ξ : List α → ℝ≥0∞) (as es : List α) : ℝ≥0∞ :=
  envAt ξ [] as es

@[simp] theorem env_nil (ξ : List α → ℝ≥0∞) : env ξ [] [] = 1 := rfl

theorem envAt_length_ne (ξ : List α → ℝ≥0∞) :
    ∀ (pre as es : List α), as.length ≠ es.length → envAt ξ pre as es = 0
  | _, [], [] => fun h => absurd rfl h
  | _, [], _ :: _ => fun _ => rfl
  | _, _ :: _, [] => fun _ => rfl
  | pre, a :: as, e :: es => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [envAt, envAt_length_ne ξ (pre ++ [a, e]) as es (by omega)]

theorem env_length_ne (ξ : List α → ℝ≥0∞) {as es : List α} (hlen : as.length ≠ es.length) :
    env ξ as es = 0 :=
  envAt_length_ne ξ [] as es hlen

theorem envAt_append_singleton (ξ : List α → ℝ≥0∞) :
    ∀ (pre as es : List α), as.length = es.length → ∀ (a e : α),
      envAt ξ pre (as ++ [a]) (es ++ [e]) =
        envAt ξ pre as es * (ξ (pre ++ interleave as es ++ [a, e]) /
          ξ (pre ++ interleave as es ++ [a]))
  | pre, [], [], _, a, e => by simp [envAt]
  | pre, a₀ :: as, e₀ :: es, hlen, a, e => by
    simp only [List.length_cons] at hlen
    have ih := envAt_append_singleton ξ (pre ++ [a₀, e₀]) as es (by omega) a e
    simp only [List.cons_append, envAt, interleave]
    rw [ih, ← mul_assoc]
    congr 2 <;> simp [List.append_assoc, List.cons_append]

theorem env_append_singleton (ξ : List α → ℝ≥0∞) {as es : List α}
    (hlen : as.length = es.length) (a e : α) :
    env ξ (as ++ [a]) (es ++ [e]) =
      env ξ as es * (ξ (interleave as es ++ [a, e]) / ξ (interleave as es ++ [a])) := by
  simpa [env] using envAt_append_singleton ξ [] as es hlen a e

/-- **`env ξ` is a chronological semimeasure** whenever `ξ` is an ordinary stream semimeasure
(with no positivity assumption needed: `0 / 0 = 0 ≤ 1` in `ℝ≥0∞`). -/
theorem isChronSemimeasure_env [Fintype α] {ξ : List α → ℝ≥0∞} (hξ : IsSemimeasure ξ) :
    IsChronSemimeasure (env ξ) where
  nil_le := by simp
  length_ne := env_length_ne ξ
  chron_superadditive as es hlen a := by
    simp only [env_append_singleton ξ hlen a, div_eq_mul_inv]
    have hsum : ∑ e : α, env ξ as es * (ξ (interleave as es ++ [a, e]) *
        (ξ (interleave as es ++ [a]))⁻¹) =
        env ξ as es * ((∑ e : α, ξ ((interleave as es ++ [a]) ++ [e])) *
          (ξ (interleave as es ++ [a]))⁻¹) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp [List.append_assoc]
    rw [hsum]
    calc env ξ as es * ((∑ e : α, ξ ((interleave as es ++ [a]) ++ [e])) *
            (ξ (interleave as es ++ [a]))⁻¹)
        ≤ env ξ as es * (ξ (interleave as es ++ [a]) * (ξ (interleave as es ++ [a]))⁻¹) :=
          mul_le_mul_right (mul_le_mul_left (hξ.superadditive _ Finset.univ) _) _
      _ ≤ env ξ as es * 1 := mul_le_mul_right (ENNReal.mul_inv_le_one _) _
      _ = env ξ as es := mul_one _

/-- **Left-inverse identity `env (dualSeq ν π) = ν`** (`2505.17882` §4–5): on every history `(as, es)`
where the policy assigns nonzero probability `π as es ≠ 0`, `env (dualSeq ν π) as es = ν as es`. -/
theorem env_dualSeq [Fintype α] {ν π : List α → List α → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hν1 : ν [] [] = 1) (hπ : IsPolicy π)
    {as es : List α} (hlen : as.length = es.length) (hπpos : π as es ≠ 0) :
    env (dualSeq ν π) as es = ν as es := by
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes
    simp [hν1]
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen₀ : as₀.length = es₀.length := by omega
    rw [hπ.percept_invariant as₀ es₀ hlen₀ a e] at hπpos
    have hπ₀ : π as₀ es₀ ≠ 0 :=
      fun h0 => hπpos (le_antisymm ((hπ.append_action_le hlen₀ a).trans h0.le) zero_le)
    rw [env_append_singleton _ hlen₀ a e, ih hlen₀ hπ₀,
      show interleave as₀ es₀ ++ [a, e] = interleave (as₀ ++ [a]) (es₀ ++ [e]) from
        (interleave_append_singleton hlen₀ a e).symm,
      dualSeq_interleave (by simp [hlen₀]), dualSeq_interleave_append_action hlen₀,
      hπ.percept_invariant as₀ es₀ hlen₀ a e]
    have hπtop : π (as₀ ++ [a]) es₀ ≠ ⊤ := hπ.append_action_ne_top hlen₀ a
    rw [ENNReal.mul_div_mul_left _ _ hπpos hπtop]
    by_cases hν0 : ν as₀ es₀ = 0
    · have hνa0 : ν (as₀ ++ [a]) (es₀ ++ [e]) = 0 :=
        le_antisymm ((hν.append_singleton_le as₀ es₀ a e).trans hν0.le) zero_le
      simp [hν0, hνa0]
    · exact ENNReal.mul_div_cancel hν0 (hν.ne_top as₀ es₀)

/-! ### Sum-alphabet (`A ⊕ E`) alternating streams for distinct alphabets `A` and `E` -/

/-- Interleave `as : List A` and `es : List E` into `List (A ⊕ E)`. -/
def interleaveSum : List A → List E → List (A ⊕ E)
  | [], [] => []
  | a :: as, e :: es => Sum.inl a :: Sum.inr e :: interleaveSum as es
  | _, _ => []

/-- Parse a well-formed alternating prefix in `List (A ⊕ E)` into either an even history
`some (as, es, none)` or an odd history `some (as, es, some a)` with `|as| = |es|`. -/
def parseAlt : List (A ⊕ E) → Option (List A × List E × Option A)
  | [] => some ([], [], none)
  | [Sum.inl a] => some ([], [], some a)
  | [Sum.inr _] => none
  | Sum.inl a :: Sum.inr e :: rest =>
    (parseAlt rest).map fun p => (a :: p.1, e :: p.2.1, p.2.2)
  | _ => none

theorem parseAlt_interleaveSum {as : List A} {es : List E} (hlen : as.length = es.length) :
    parseAlt (interleaveSum as es) = some (as, es, none) := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a as ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons] at hlen
      simp [interleaveSum, parseAlt, @ih es (by omega)]

theorem parseAlt_interleaveSum_append_inl {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) :
    parseAlt (interleaveSum as es ++ [Sum.inl a]) = some (as, es, some a) := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp [interleaveSum, parseAlt, @ih es (by omega)]

theorem interleaveSum_append_singleton {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) (e : E) :
    interleaveSum (as ++ [a]) (es ++ [e]) = interleaveSum as es ++ [Sum.inl a, Sum.inr e] := by
  induction as generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; rfl
  | cons a₀ as ih =>
    cases es with
    | nil => simp at hlen
    | cons e₀ es =>
      simp only [List.length_cons] at hlen
      simp [interleaveSum, @ih es (by omega)]

theorem parseAlt_spec :
    ∀ x : List (A ⊕ E),
      (parseAlt x = none ∧ ∀ s : A ⊕ E, parseAlt (x ++ [s]) = none) ∨
      (∃ as es, as.length = es.length ∧ x = interleaveSum as es) ∨
      (∃ as es a, as.length = es.length ∧ x = interleaveSum as es ++ [Sum.inl a])
  | [] => .inr (.inl ⟨[], [], rfl, rfl⟩)
  | [Sum.inl a] => .inr (.inr ⟨[], [], a, rfl, rfl⟩)
  | [Sum.inr _] => .inl ⟨rfl, fun s => by cases s <;> rfl⟩
  | Sum.inr _ :: _ :: _ => .inl ⟨rfl, fun _ => rfl⟩
  | Sum.inl _ :: Sum.inl _ :: _ => .inl ⟨rfl, fun _ => rfl⟩
  | Sum.inl a₀ :: Sum.inr e₀ :: rest => by
    rcases parseAlt_spec rest with ⟨hnone, hnone_ext⟩ | ⟨as, es, hlen, rfl⟩ | ⟨as, es, a, hlen, rfl⟩
    · refine .inl ⟨by simp [parseAlt, hnone], fun s => ?_⟩
      show Option.map _ (parseAlt (rest ++ [s])) = none
      rw [hnone_ext s]; rfl
    · exact .inr (.inl ⟨a₀ :: as, e₀ :: es, by simp [hlen], rfl⟩)
    · exact .inr (.inr ⟨a₀ :: as, e₀ :: es, a, by simp [hlen], rfl⟩)

/-- Alternating-stream dualistic coupling over arbitrary distinct alphabets `A` and `E`. -/
noncomputable def dualAlt (ν π : List A → List E → ℝ≥0∞) (x : List (A ⊕ E)) : ℝ≥0∞ :=
  match parseAlt x with
  | none => 0
  | some (as, es, none) => π as es * ν as es
  | some (as, es, some a) => π (as ++ [a]) es * ν as es

theorem isSemimeasure_dualAlt [Fintype A] [Fintype E] {ν π : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hπ : IsPolicy π) : IsSemimeasure (dualAlt ν π) where
  nil_le := by
    simp only [dualAlt, parseAlt]
    exact mul_le_one' hπ.nil_le hν.nil_le
  superadditive x s := by
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans ?_
    rw [Fintype.sum_sum_type]
    rcases parseAlt_spec x with ⟨hx, hxs⟩ | ⟨as, es, hlen, rfl⟩ | ⟨as, es, a, hlen, rfl⟩
    · simp [dualAlt, hx, hxs]
    · have hinr : ∀ e : E, parseAlt (interleaveSum as es ++ [Sum.inr e]) = none := by
        intro e
        induction as generalizing es with
        | nil =>
          have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
          subst hes; rfl
        | cons a₀ as ih =>
          cases es with
          | nil => simp at hlen
          | cons e₀ es =>
            simp only [List.length_cons] at hlen
            simp [interleaveSum, parseAlt, @ih es (by omega)]
      simp only [dualAlt, parseAlt_interleaveSum hlen, parseAlt_interleaveSum_append_inl hlen,
        hinr, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
      exact mul_le_mul_left (hπ.action_superadditive as es hlen) _
    · have hinl : ∀ a' : A,
          parseAlt (interleaveSum as es ++ [Sum.inl a] ++ [Sum.inl a']) = none := by
        intro a'
        induction as generalizing es with
        | nil =>
          have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
          subst hes; rfl
        | cons a₀ as ih =>
          cases es with
          | nil => simp at hlen
          | cons e₀ es =>
            simp only [List.length_cons] at hlen
            simpa [interleaveSum, parseAlt, List.append_assoc] using @ih es (by omega)
      have hterm : ∀ e : E,
          dualAlt ν π (interleaveSum as es ++ [Sum.inl a] ++ [Sum.inr e]) =
            π (as ++ [a]) es * ν (as ++ [a]) (es ++ [e]) := by
        intro e
        rw [List.append_assoc, List.singleton_append, ← interleaveSum_append_singleton hlen,
          dualAlt, parseAlt_interleaveSum (by simp [hlen])]
        dsimp only
        rw [hπ.percept_invariant as es hlen a e]
      simp only [hterm, ← Finset.mul_sum]
      simp only [dualAlt, hinl, Finset.sum_const_zero, zero_add,
        parseAlt_interleaveSum_append_inl hlen]
      exact mul_le_mul_right (hν.chron_superadditive as es hlen a) _

/-- Environment extraction from a distribution over `List (A ⊕ E)`. -/
noncomputable def envAltAt (ξ : List (A ⊕ E) → ℝ≥0∞) :
    List (A ⊕ E) → List A → List E → ℝ≥0∞
  | _, [], [] => 1
  | pre, a :: as, e :: es =>
    (ξ (pre ++ [Sum.inl a, Sum.inr e]) / ξ (pre ++ [Sum.inl a])) *
      envAltAt ξ (pre ++ [Sum.inl a, Sum.inr e]) as es
  | _, _, _ => 0

noncomputable def envAlt (ξ : List (A ⊕ E) → ℝ≥0∞) (as : List A) (es : List E) : ℝ≥0∞ :=
  envAltAt ξ [] as es

theorem envAltAt_length_ne (ξ : List (A ⊕ E) → ℝ≥0∞) :
    ∀ pre (as : List A) (es : List E), as.length ≠ es.length → envAltAt ξ pre as es = 0
  | _, [], [] => fun h => absurd rfl h
  | _, [], _ :: _ => fun _ => rfl
  | _, _ :: _, [] => fun _ => rfl
  | pre, a :: as, e :: es => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [envAltAt, envAltAt_length_ne ξ (pre ++ [Sum.inl a, Sum.inr e]) as es (by omega)]

theorem envAltAt_append_singleton (ξ : List (A ⊕ E) → ℝ≥0∞) :
    ∀ pre (as : List A) (es : List E), as.length = es.length → ∀ (a : A) (e : E),
      envAltAt ξ pre (as ++ [a]) (es ++ [e]) =
        envAltAt ξ pre as es *
          (ξ (pre ++ interleaveSum as es ++ [Sum.inl a, Sum.inr e]) /
            ξ (pre ++ interleaveSum as es ++ [Sum.inl a]))
  | pre, [], [], _, a, e => by simp [envAltAt, interleaveSum]
  | pre, a₀ :: as, e₀ :: es, hlen, a, e => by
    simp only [List.length_cons] at hlen
    have ih := envAltAt_append_singleton ξ (pre ++ [Sum.inl a₀, Sum.inr e₀]) as es (by omega) a e
    simp only [List.cons_append, envAltAt, interleaveSum]
    rw [ih, ← mul_assoc]
    congr 2 <;> simp [List.append_assoc, List.cons_append]

theorem envAlt_append_singleton (ξ : List (A ⊕ E) → ℝ≥0∞) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) (e : E) :
    envAlt ξ (as ++ [a]) (es ++ [e]) =
      envAlt ξ as es *
        (ξ (interleaveSum as es ++ [Sum.inl a, Sum.inr e]) /
          ξ (interleaveSum as es ++ [Sum.inl a])) := by
  simpa [envAlt] using envAltAt_append_singleton ξ [] as es hlen a e

theorem isChronSemimeasure_envAlt [Fintype E] {ξ : List (A ⊕ E) → ℝ≥0∞} (hξ : IsSemimeasure ξ) :
    IsChronSemimeasure (envAlt ξ) where
  nil_le := by simp [envAlt, envAltAt]
  length_ne := envAltAt_length_ne ξ [] _ _
  chron_superadditive as es hlen a := by
    simp only [envAlt_append_singleton ξ hlen a, div_eq_mul_inv]
    have hsum : ∑ e : E, envAlt ξ as es *
        (ξ (interleaveSum as es ++ [Sum.inl a, Sum.inr e]) *
          (ξ (interleaveSum as es ++ [Sum.inl a]))⁻¹) =
        envAlt ξ as es *
          ((∑ s ∈ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩,
              ξ ((interleaveSum as es ++ [Sum.inl a]) ++ [s])) *
            (ξ (interleaveSum as es ++ [Sum.inl a]))⁻¹) := by
      rw [Finset.sum_map, ← Finset.mul_sum, ← Finset.sum_mul]
      simp [List.append_assoc]
    rw [hsum]
    calc _ ≤ envAlt ξ as es *
            (ξ (interleaveSum as es ++ [Sum.inl a]) *
              (ξ (interleaveSum as es ++ [Sum.inl a]))⁻¹) :=
          mul_le_mul_right (mul_le_mul_left (hξ.superadditive _ _) _) _
      _ ≤ envAlt ξ as es * 1 := mul_le_mul_right (ENNReal.mul_inv_le_one _) _
      _ = envAlt ξ as es := mul_one _

theorem envAlt_dualAlt [Fintype A] [Fintype E] {ν π : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hν1 : ν [] [] = 1) (hπ : IsPolicy π)
    {as : List A} {es : List E} (hlen : as.length = es.length) (hπpos : π as es ≠ 0) :
    envAlt (dualAlt ν π) as es = ν as es := by
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes
    simp [envAlt, envAltAt, hν1]
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen₀ : as₀.length = es₀.length := by omega
    rw [hπ.percept_invariant as₀ es₀ hlen₀ a e] at hπpos
    have hπ₀ : π as₀ es₀ ≠ 0 :=
      fun h0 => hπpos (le_antisymm ((hπ.append_action_le hlen₀ a).trans h0.le) zero_le)
    rw [envAlt_append_singleton _ hlen₀ a e, ih hlen₀ hπ₀,
      show interleaveSum as₀ es₀ ++ [Sum.inl a, Sum.inr e] =
        interleaveSum (as₀ ++ [a]) (es₀ ++ [e]) from
        (interleaveSum_append_singleton hlen₀ a e).symm]
    simp only [dualAlt,
      parseAlt_interleaveSum (by simp [hlen₀] : (as₀ ++ [a]).length = (es₀ ++ [e]).length),
      parseAlt_interleaveSum_append_inl hlen₀, hπ.percept_invariant as₀ es₀ hlen₀ a e]
    rw [ENNReal.mul_div_mul_left _ _ hπpos (hπ.append_action_ne_top hlen₀ a)]
    by_cases hν0 : ν as₀ es₀ = 0
    · have hνa0 : ν (as₀ ++ [a]) (es₀ ++ [e]) = 0 :=
        le_antisymm ((hν.append_singleton_le as₀ es₀ a e).trans hν0.le) zero_le
      simp [hν0, hνa0]
    · exact ENNReal.mul_div_cancel hν0 (hν.ne_top as₀ es₀)

end DualAndEnv

end SOA.Agency
