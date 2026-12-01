import SOA.Stream.Semimeasure
import SOA.Stream.Mixture
import SOA.Solomonoff.Levin
import SOA.Solomonoff.Prefix.Bounds
import SOA.Stream.UniversalSemicomputable

/-!
# Chronological semimeasures, policies, dualistic coupling, `ξ^AI`, and Bellman expectimax

In Universal Artificial Intelligence (Hutter 2000, 2005; Wyeth and Hutter 2025), an agent and an
environment interact sequentially by exchanging actions `a_t : A` and percepts `e_t : E`. Unlike
passive sequence prediction (`SOA.Stream.IsSemimeasure`), an environment `ν(e_{1:t} ‖ a_{1:t})`
takes the action sequence as causal input and is superadditive only over the next percept `e`, not
over the next action `a`. Symmetrically, a chronological policy `π(a_{1:t} ‖ e_{1:t-1})` is
superadditive over the next action `a` and causally invariant with respect to the not-yet-observed
percept `e_t`.

## Main definitions

* `IsChronSemimeasure ν`, `IsChronMeasure μ`: chronological semimeasures and measures over action
  alphabet `A` and percept alphabet `E`.
* `ChronDominates ξ ν`: multiplicative dominance `∃ c > 0, c ≠ ⊤ ∧ ∀ as es, c * ν as es ≤ ξ as es`
  uniformly across all action and percept histories.
* `echoEnv A` (`μ_id`): the deterministic identity/echo environment `[[as = es]]`.
* `IsPolicy π`, `IsPolicyMeasure π`, `uniformPolicy`, `detPolicy`: chronological policies.
* `dual ν π` (on `List (A × E)`), `dualSeq ν π` (on interleaved `List α`), and `dualAlt ν π`
  (on `List (A ⊕ E)`): Wyeth and Hutter's dualistic coupling `ν^π`.
* `env ξ` (on interleaved `List α`) and `envAlt ξ` (on `List (A ⊕ E)`): environment extraction
  `∏_{i=1}^t ξ(e_i | æ_{<i} a_i)` converting a sequence semimeasure to a chronological semimeasure.
* `ChronMachine A E`, `chronM`, `universalChronMachine`, `ξAI`: causal monotone machines,
  chronological Levin's theorem, and Hutter's universal chronological semimeasure `ξ^AI`.
* `policyValue`, `policyValueFlat`, `value`, `optPolicy`: finite-horizon value function, Bellman
  expectimax recursion, and optimal deterministic policy `π*_ν`.

## Main results

* `echoEnv_sum_actions_gt_one`: chronological measures fail ordinary action-subadditivity as soon
  as `|A| ≥ 2` (`∑_a μ_id [a] [a] = |A| > 1`).
* `isSemimeasure_dual`, `isMeasure_dual`, `lowerSemicomputable_dual` (and the interleaved
  counterparts `isSemimeasure_dualSeq`, `isMeasure_dualSeq`, `lowerSemicomputable_dualSeq`):
  coupling a chronological environment and policy yields an ordinary stream semimeasure, and
  preserves lower semicomputability.
* `isChronSemimeasure_env`, `env_dualSeq`: `env ξ` is always a chronological semimeasure when `ξ`
  is a stream semimeasure, and `env (dualSeq ν π) = ν` on all histories of positive `π`-mass.
* `exists_chronMachine_chronM_eq_of_ne_nil`, `exists_chronMachine_chronM_eq`: **chronological
  Levin's theorem** — every lower semicomputable chronological semimeasure is realised by a causal
  monotone machine `ChronMachine A E`.
* `ξAI_dominates`: `ξAI A E` is a lower semicomputable chronological semimeasure that
  multiplicatively dominates every lower semicomputable chronological semimeasure.
* `policyValue_eq_flat`, `policyValue_optPolicy`, `policyValue_le_optPolicy_of_measure`,
  `policyValue_le_optPolicy_of_nonneg`: Bellman expectimax optimality of `optPolicy`.

## Fidelity

* Wyeth and Hutter, arXiv:2505.17882, §3–4: chronological semimeasures (`IsChronSemimeasure`),
  failure of action-subadditivity (`echoEnv_sum_actions_gt_one`), dualistic coupling (`dual`,
  `dualSeq`, `dualAlt`), environment extraction (`env`, `envAlt`), Hutter's universal chronological
  mixture `ξ^AI` (`ξAI`, backed by both machine universality `universalChronMachine` and Levin
  realisation `exists_chronMachine_chronM_eq_of_ne_nil`), and finite-horizon Bellman optimality
  (eqs. (5)–(6), `policyValue_eq_flat`, `policyValue_optPolicy`).
* Negative/sharpness tests: `echoEnv_sum_actions_gt_one` (chronological measures exceed `1` when
  summed over actions) and `defective_policy_beats_measure_of_neg_reward` (under negative rewards,
  defective semimeasure policies strictly outperform proper policy measures by halting early, matching
  Wyeth and Hutter, arXiv:2512.17086, §§6–7).

## References

* M. Hutter, *Universal Artificial Intelligence: Sequential Decisions Based on Algorithmic
  Probability*, Springer (2005), Chapter 5.
* C. Wyeth, M. Hutter, *Formalizing Embeddedness Failures in Universal Artificial Intelligence*,
  arXiv:2505.17882 (2025), §§3–4.
* C. Wyeth, M. Hutter, *Value Under Ignorance in Universal Artificial Intelligence*,
  arXiv:2512.17086 (2026), §§3, 6–7.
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
  have heq : Computable fun p : List α × List α => decide (p.1 = p.2) :=
    (Primrec.eq.decide.comp Primrec.fst Primrec.snd).to_comp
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
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hg : Computable fun p : List A × List E => (1, Fintype.card A ^ p.1.length) :=
    Computable.pair (Computable.const 1)
      (hpow.to_comp.comp (Computable.const (Fintype.card A))
        (Computable.list_length.comp Computable.fst))
  refine ⟨fun p _ => (1, Fintype.card A ^ p.1.length), hg.comp Computable.fst,
    fun _ => monotone_const, fun p => ?_⟩
  rw [iSup_const]
  simp [uniformPolicy, ENNReal.inv_pow, div_eq_mul_inv]

/-- A deterministic policy induced by an action-selection rule `act : List A → List E → A`. -/
def detPolicy [DecidableEq A] [Inhabited A] (act : List A → List E → A)
    (as : List A) (es : List E) : ℝ≥0∞ :=
  if (List.range as.length).all (fun i => decide (as.getI i = act (as.take i) (es.take i)))
  then 1 else 0

theorem detPolicy_nil [DecidableEq A] [Inhabited A] (act : List A → List E → A) :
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
  have hproj : Computable fun h : List (A × E) => (h.map Prod.fst, h.map Prod.snd) :=
    Computable.pair
      (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp
      (Primrec.list_map Primrec.id (Primrec.snd.comp Primrec.snd).to₂).to_comp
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

theorem splitAlt_interleave {as es : List α} (hlen : as.length = es.length) :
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

theorem dualSeq_interleave {ν π : List α → List α → ℝ≥0∞} {as es : List α}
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
      ((splitAlt x).1.take (splitAlt x).2.length, (splitAlt x).2) :=
    Computable.pair
      (Primrec.list_take.to_comp.comp
        (Computable.list_length.comp (Computable.snd.comp hsp))
        (Computable.fst.comp hsp))
      (Computable.snd.comp hsp)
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

/-! ## 3. Chronological monotone machines, Chronological Levin's theorem, and `ξ^AI` -/

section ChronMachines

/-- A **chronological monotone machine** (`U^C` in Hutter 2005 / Wyeth–Hutter `2505.17882` eq. (4)):
given a finite random-tape prefix `p : List Bool` and an action history `as : List A` of length `t`,
it outputs a percept prefix `run p as : List E` of length `≤ t`, monotonically in `p`, and
causally in `as` (`(run p (as ++ [a])).take |as| = run p as`: supplying a future action `a_{t+1}`
can neither retract nor retroactively supply any percept from steps `1..t`). -/
structure ChronMachine (A E : Type) [Primcodable A] [Primcodable E] where
  run : List Bool → List A → List E
  len_le : ∀ (p : List Bool) (as : List A), (run p as).length ≤ as.length
  mono_tape : ∀ (p q : List Bool) (as : List A), p <+: q → run p as <+: run q as
  causal : ∀ (p : List Bool) (as : List A) (a : A), (run p (as ++ [a])).take as.length = run p as
  comp : Computable₂ run

section BasicMachine

variable {A E : Type} [Primcodable A] [Primcodable E]

theorem ChronMachine.run_nil (M : ChronMachine A E) (p : List Bool) : M.run p [] = [] :=
  List.length_eq_zero_iff.1 (Nat.le_zero.1 (M.len_le p []))

theorem ChronMachine.run_take_prefix (M : ChronMachine A E) (ω : Tape) (as : List A)
    {n m : ℕ} (h : n ≤ m) : M.run (ω.take n) as <+: M.run (ω.take m) as :=
  M.mono_tape _ _ as (ω.take_prefix_take h)

theorem ChronMachine.run_eq_of_len_eq (M : ChronMachine A E) {p q : List Bool} {as : List A}
    {es : List E} (hpq : p <+: q) (hp : M.run p as = es) (hlen : es.length = as.length) :
    M.run q as = es := by
  have hpre : es <+: M.run q as := hp ▸ M.mono_tape p q as hpq
  exact (hpre.eq_of_length_le ((M.len_le q as).trans_eq hlen.symm)).symm

/-- The tapes on which `M` under actions `as` eventually outputs `es`. -/
def ChronProduces (M : ChronMachine A E) (as : List A) (es : List E) : Set Tape :=
  {ω | ∃ n, M.run (ω.take n) as = es}

/-- The chronological semimeasure generated by `M : ChronMachine A E`. -/
noncomputable def chronM (M : ChronMachine A E) (as : List A) (es : List E) : ℝ≥0∞ :=
  let : DecidableEq (List E) := Encodable.decidableEqOfEncodable _
  if as.length = es.length then tapeMeasure (ChronProduces M as es) else 0

theorem measurableSet_chronProduces (M : ChronMachine A E) (as : List A) (es : List E) :
    MeasurableSet (ChronProduces M as es) := by
  have : ChronProduces M as es = ⋃ n, {ω : Tape | ω.take n ∈ {p | M.run p as = es}} := by
    ext ω; simp [ChronProduces]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_take_mem n _

@[simp] theorem chronM_nil (M : ChronMachine A E) : chronM M [] [] = 1 := by
  have huniv : ChronProduces M [] [] = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨0, M.run_nil _⟩
  simp [chronM, huniv]

theorem chronM_length_ne (M : ChronMachine A E) {as : List A} {es : List E}
    (hlen : as.length ≠ es.length) : chronM M as es = 0 := by
  simp [chronM, hlen]

theorem chronProduces_subset_parent (M : ChronMachine A E) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) (e : E) :
    ChronProduces M (as ++ [a]) (es ++ [e]) ⊆ ChronProduces M as es := by
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have := congrArg (List.take as.length) hn
  rwa [M.causal, hlen, List.take_left' rfl] at this

theorem chronProduces_disjoint (M : ChronMachine A E) {as : List A} {es : List E}
    (hlen : as.length = es.length) (a : A) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Disjoint (ChronProduces M (as ++ [a]) (es ++ [e₁]))
      (ChronProduces M (as ++ [a]) (es ++ [e₂])) := by
  rw [Set.disjoint_left]
  rintro ω ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
  have hlen₁ : (es ++ [e₁]).length = (as ++ [a]).length := by simp [hlen]
  have hlen₂ : (es ++ [e₂]).length = (as ++ [a]).length := by simp [hlen]
  have e1 := M.run_eq_of_len_eq (ω.take_prefix_take (le_max_left n₁ n₂)) h₁ hlen₁
  have e2 := M.run_eq_of_len_eq (ω.take_prefix_take (le_max_right n₁ n₂)) h₂ hlen₂
  have := e1.symm.trans e2
  exact hne (by simpa using this)

theorem isChronSemimeasure_chronM [Fintype E] (M : ChronMachine A E) :
    IsChronSemimeasure (chronM M) where
  nil_le := (chronM_nil M).le
  length_ne := chronM_length_ne M
  chron_superadditive as es hlen a := by
    have hch : ∀ e : E, chronM M (as ++ [a]) (es ++ [e]) =
        tapeMeasure (ChronProduces M (as ++ [a]) (es ++ [e])) :=
      fun _ => by simp [chronM, hlen]
    have hch0 : chronM M as es = tapeMeasure (ChronProduces M as es) := by
      simp [chronM, hlen]
    simp only [hch, hch0]
    rw [← measure_biUnion_finset]
    · exact measure_mono (Set.iUnion₂_subset fun e _ => chronProduces_subset_parent M hlen a e)
    · intro e₁ _ e₂ _ hne
      exact chronProduces_disjoint M hlen a hne
    · intro e _
      exact measurableSet_chronProduces M _ _

/-- Stage-`n` prefix count for `chronM M`. -/
def chronPrefixCount (M : ChronMachine A E) (as : List A) (es : List E) (n : ℕ) : ℕ :=
  let : DecidableEq (List E) := Encodable.decidableEqOfEncodable _
  if as.length = es.length then (bitWords n).countP fun p => decide (M.run p as = es) else 0

theorem computable_chronPrefixCount (M : ChronMachine A E) :
    Computable fun x : (List A × List E) × ℕ => chronPrefixCount M x.1.1 x.1.2 x.2 := by
  let : DecidableEq (List E) := Encodable.decidableEqOfEncodable _
  have hlen : Computable fun x : (List A × List E) × ℕ =>
      decide (x.1.1.length = x.1.2.length) :=
    (Primrec.eq.decide.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have hcnt : Computable fun x : (List A × List E) × ℕ =>
      (bitWords x.2).countP fun p => decide (M.run p x.1.1 = x.1.2) :=
    Computable.list_countP
      (f := fun x : (List A × List E) × ℕ => bitWords x.2)
      (p := fun x p => decide (M.run p x.1.1 = x.1.2))
      (primrec_bitWords.to_comp.comp Computable.snd)
      (Primrec.eq.decide.to_comp.comp
        (M.comp.comp Computable.snd (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp (Computable.fst.comp Computable.fst))).to₂
  refine (Computable.cond hlen hcnt (Computable.const 0)).of_eq fun x => ?_
  simp only [chronPrefixCount]
  by_cases h : x.1.1.length = x.1.2.length <;> simp [h]

theorem monotone_setOf_chron_run (M : ChronMachine A E) {as : List A} {es : List E}
    (hlen : as.length = es.length) :
    Monotone fun n => {ω : Tape | ω.take n ∈ {p | M.run p as = es}} :=
  fun _ _ hnm ω hω => M.run_eq_of_len_eq (ω.take_prefix_take hnm) hω hlen.symm

theorem tapeMeasure_chronPrefix_run (M : ChronMachine A E) {as : List A} {es : List E}
    (hlen : as.length = es.length) (n : ℕ) :
    tapeMeasure {ω : Tape | ω.take n ∈ {p | M.run p as = es}} =
      chronPrefixCount M as es n * 2⁻¹ ^ n := by
  let : DecidableEq (List E) := Encodable.decidableEqOfEncodable _
  rw [tapeMeasure_take_mem]
  simp [chronPrefixCount, hlen]

theorem monotone_chronPrefixCount_mul (M : ChronMachine A E) (as : List A) (es : List E) :
    Monotone fun n => (chronPrefixCount M as es n : ℝ≥0∞) * 2⁻¹ ^ n := by
  by_cases hlen : as.length = es.length
  · intro n m hnm
    simp only [← tapeMeasure_chronPrefix_run M hlen]
    exact measure_mono (monotone_setOf_chron_run M hlen hnm)
  · simp [chronPrefixCount, hlen, monotone_const]

theorem chronM_eq_iSup_chronPrefixCount (M : ChronMachine A E) (as : List A) (es : List E) :
    chronM M as es = ⨆ n, (chronPrefixCount M as es n : ℝ≥0∞) * 2⁻¹ ^ n := by
  by_cases hlen : as.length = es.length
  · have hset : ChronProduces M as es = ⋃ n, {ω : Tape | ω.take n ∈ {p | M.run p as = es}} := by
      ext ω; simp [ChronProduces]
    simp only [chronM, hlen, ↓reduceIte, hset, (monotone_setOf_chron_run M hlen).measure_iUnion,
      tapeMeasure_chronPrefix_run M hlen]
  · simp [chronM, chronPrefixCount, hlen]

theorem lowerSemicomputable_chronM (M : ChronMachine A E) :
    LowerSemicomputable (fun p : List A × List E => chronM M p.1 p.2) := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hq : Computable₂ fun (p : List A × List E) (n : ℕ) =>
      (chronPrefixCount M p.1 p.2 n, 2 ^ n) :=
    Computable.pair (computable_chronPrefixCount M)
      (hpow.to_comp.comp (Computable.const 2) Computable.snd)
  have hdiv : ∀ (c n : ℕ), (c : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) = (c : ℝ≥0∞) * 2⁻¹ ^ n := by
    intro c n
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  refine ⟨_, hq, fun p => ?_, fun p => ?_⟩
  · simpa only [hdiv] using monotone_chronPrefixCount_mul M p.1 p.2
  · simpa only [hdiv] using chronM_eq_iSup_chronPrefixCount M p.1 p.2

/-- Chronological simulation after tape header `w : List Bool`. -/
def ChronSimulates (U M : ChronMachine A E) (w : List Bool) : Prop :=
  ∀ (ω : Tape) (as : List A) (es : List E), as.length = es.length →
    ((∃ n, U.run ((Tape.prepend w ω).take n) as = es) ↔ (∃ n, M.run (ω.take n) as = es))

theorem ChronSimulates.dominates {U M : ChronMachine A E} {w : List Bool}
    (hs : ChronSimulates U M w) (as : List A) (es : List E) :
    2⁻¹ ^ w.length * chronM M as es ≤ chronM U as es := by
  by_cases hlen : as.length = es.length
  · simp only [chronM, hlen, ↓reduceIte]
    rw [← tapeMeasure_take_eq_shift_mem rfl (measurableSet_chronProduces M as es)]
    apply measure_mono
    rintro ω ⟨h1, h2⟩
    have := (hs (Tape.shift w.length ω) as es hlen).2 h2
    rwa [Tape.prepend_shift_of_take_eq h1] at this
  · simp [chronM, hlen]

end BasicMachine

/-! ### Chronological Levin's theorem -/

namespace ChronLevin

section Sync

variable {E : Type} [DecidableEq E]

/-- Synchronise the inherited `(as ++ [a])`-table with the next-stage `as`-table: entries already
promoted to length `d + 1` keep their output, while unpromoted entries adopt their parent's
updated output in `Lp`. -/
def sync (d : ℕ) : List (Levin.Entry E) → List (Levin.Entry E) → List (Levin.Entry E)
  | [], _ => []
  | _, [] => []
  | ec :: Lc, ep :: Lp =>
    (ec.1, if ec.2.length = d + 1 then ec.2 else ep.2) :: sync d Lc Lp

omit [DecidableEq E] in
theorem map_fst_sync (d : ℕ) :
    ∀ {Lc Lp : List (Levin.Entry E)}, Lc.map Prod.fst = Lp.map Prod.fst →
      (sync d Lc Lp).map Prod.fst = Lc.map Prod.fst
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ec :: Lc, ep :: Lp, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [sync, map_fst_sync d h.2]

/-- Entrywise invariant between a child table at depth `d + 1` and its parent table at depth `d`. -/
def SyncRel (d : ℕ) (ec ep : Levin.Entry E) : Prop :=
  ec.1 = ep.1 ∧ ec.2.length ≤ d + 1 ∧ ec.2.take d = ep.2

/-- Entrywise prefix growth between two tables with matching keys. -/
def MonoRel (e₁ e₂ : Levin.Entry E) : Prop :=
  e₁.1 = e₂.1 ∧ e₁.2 <+: e₂.2

omit [DecidableEq E] in
theorem forall₂_inherit {R : Levin.Entry E → Levin.Entry E → Prop}
    (hR : ∀ {a b} (bit : Bool), R a b → R (a.1 ++ [bit], a.2) (b.1 ++ [bit], b.2))
    {L₁ L₂ : List (Levin.Entry E)} (h : List.Forall₂ R L₁ L₂) :
    List.Forall₂ R (Levin.inherit L₁) (Levin.inherit L₂) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [Levin.inherit, List.flatMap_cons, List.cons_append, List.nil_append]
    exact .cons (hR false hr) (.cons (hR true hr) ih)

theorem forall₂_promote_mono {y x : List E} (hyx : y <+: x) :
    ∀ (k : ℕ) (L : List (Levin.Entry E)), List.Forall₂ MonoRel L (Levin.promote k y x L)
  | _, [] => .nil
  | k, e :: L => by
    by_cases hk : e.2 = y ∧ 0 < k
    · rw [Levin.promote_cons_pos L hk]
      exact .cons ⟨rfl, hk.1 ▸ hyx⟩ (forall₂_promote_mono hyx (k - 1) L)
    · rw [Levin.promote_cons_neg L hk]
      exact .cons ⟨rfl, List.prefix_rfl⟩ (forall₂_promote_mono hyx k L)

omit [DecidableEq E] in
theorem forall₂_sync_syncRel {d : ℕ} :
    ∀ {Lc Lp Lp' : List (Levin.Entry E)},
      List.Forall₂ (SyncRel d) Lc Lp →
      List.Forall₂ MonoRel Lp Lp' →
      (∀ ep' ∈ Lp', ep'.2.length ≤ d) →
      List.Forall₂ (SyncRel d) (sync d Lc Lp') Lp'
  | [], [], [], .nil, .nil, _ => .nil
  | ec :: Lc, ep :: Lp, ep' :: Lp', .cons hsync hrest1, .cons hmono hrest2, hlen => by
    refine .cons ?_ (forall₂_sync_syncRel hrest1 hrest2 fun z hz => hlen z (List.mem_cons_of_mem _ hz))
    have hep' : ep'.2.length ≤ d := hlen ep' List.mem_cons_self
    rcases hsync with ⟨hk1, hclen, hctake⟩
    rcases hmono with ⟨hk2, hppre⟩
    dsimp only [sync, SyncRel]
    split_ifs with hc
    · have hplen : ep.2.length = d := by
        have := congrArg List.length hctake
        rw [List.length_take, min_eq_left (by omega)] at this
        exact this.symm
      have hpeq : ep'.2 = ep.2 :=
        (hppre.eq_of_length_le (hep'.trans_eq hplen.symm)).symm
      exact ⟨hk1.trans hk2, hc.le, hctake.trans hpeq.symm⟩
    · exact ⟨hk1.trans hk2, hep'.trans (Nat.le_succ d), List.take_of_length_le hep'⟩

omit [DecidableEq E] in
theorem forall₂_sync_monoRel {d : ℕ} :
    ∀ {Lc Lp Lp' : List (Levin.Entry E)},
      List.Forall₂ (SyncRel d) Lc Lp →
      List.Forall₂ MonoRel Lp Lp' →
      List.Forall₂ MonoRel Lc (sync d Lc Lp')
  | [], [], [], .nil, .nil => .nil
  | ec :: Lc, ep :: Lp, ep' :: Lp', .cons hsync hrest1, .cons hmono hrest2 => by
    refine .cons ?_ (forall₂_sync_monoRel hrest1 hrest2)
    rcases hsync with ⟨_, hclen, hctake⟩
    rcases hmono with ⟨_, hppre⟩
    dsimp only [sync, MonoRel]
    split_ifs with hc
    · exact ⟨rfl, List.prefix_rfl⟩
    · have hle : ec.2.length ≤ d := by omega
      have heceq : ec.2 = ep.2 := by rw [← hctake, List.take_of_length_le hle]
      exact ⟨rfl, heceq ▸ hppre⟩

theorem forall₂_promote_syncRel {d : ℕ} {es : List E} (hes : es.length = d) (e : E) :
    ∀ (k : ℕ) {Lc Lp : List (Levin.Entry E)},
      List.Forall₂ (SyncRel d) Lc Lp →
      List.Forall₂ (SyncRel d) (Levin.promote k es (es ++ [e]) Lc) Lp
  | _, [], [], .nil => .nil
  | k, ec :: Lc, ep :: Lp, .cons hsync hrest => by
    by_cases hk : ec.2 = es ∧ 0 < k
    · rw [Levin.promote_cons_pos Lc hk]
      refine .cons ?_ (forall₂_promote_syncRel hes e (k - 1) hrest)
      rcases hsync with ⟨hkey, _, htake⟩
      have hpeq : ep.2 = es := by
        rw [← htake, hk.1, ← hes, List.take_length]
      exact ⟨hkey, by simp [hes], by rw [hpeq, ← hes, List.take_left' rfl]⟩
    · rw [Levin.promote_cons_neg Lc hk]
      exact .cons hsync (forall₂_promote_syncRel hes e k hrest)

omit [DecidableEq E] in
theorem monoRel_trans {L₁ L₂ L₃ : List (Levin.Entry E)}
    (h₁ : List.Forall₂ MonoRel L₁ L₂) (h₂ : List.Forall₂ MonoRel L₂ L₃) :
    List.Forall₂ MonoRel L₁ L₃ := by
  induction h₁ generalizing L₃ with
  | nil => cases h₂; exact .nil
  | cons ha _ ih =>
    cases h₂ with
    | cons hb hrest => exact .cons ⟨ha.1.trans hb.1, ha.2.trans hb.2⟩ (ih hrest)

theorem countP_sync_singleton {d : ℕ} {es : List E} (hes : es.length = d) (e : E) :
    ∀ {Lc Lp : List (Levin.Entry E)},
      Lc.length = Lp.length →
      (∀ ep ∈ Lp, ep.2.length ≤ d) →
      (sync d Lc Lp).countP (fun x => decide (x.2 = es ++ [e])) =
        Lc.countP (fun x => decide (x.2 = es ++ [e]))
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | ec :: Lc, ep :: Lp, hlen, hplen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hep : ep.2.length ≤ d := hplen ep List.mem_cons_self
    have ih := countP_sync_singleton hes e hlen fun z hz => hplen z (List.mem_cons_of_mem _ hz)
    simp only [sync, List.countP_cons, ih]
    congr 1
    by_cases hc : ec.2.length = d + 1
    · simp [hc]
    · have hne1 : ec.2 ≠ es ++ [e] := fun h => hc (by simp [h, hes])
      have hne2 : ep.2 ≠ es ++ [e] := fun h => by
        have := hep; simp [h, hes] at this
      simp [hc, hne1, hne2]

/-- Partition of parent owners of `es` into free child owners of `es` and promoted child owners of
`es ++ [e]` across `e : E`. -/
theorem countP_parent_eq_free_add_sum [Fintype E] {d : ℕ} {es : List E} (hes : es.length = d) :
    ∀ {Lc Lp : List (Levin.Entry E)},
      List.Forall₂ (SyncRel d) Lc Lp →
      (Lp.countP (fun x => decide (x.2 = es)) : ℝ≥0∞) =
        (Lc.countP (fun x => decide (x.2 = es)) : ℝ≥0∞) +
          ∑ e : E, (Lc.countP (fun x => decide (x.2 = es ++ [e])) : ℝ≥0∞)
  | [], [], .nil => by simp
  | ec :: Lc, ep :: Lp, .cons hsync hrest => by
    have ih := countP_parent_eq_free_add_sum hes hrest
    rcases hsync with ⟨_, hclen, hctake⟩
    have hcase : (if ep.2 = es then (1 : ℝ≥0∞) else 0) =
        (if ec.2 = es then 1 else 0) + ∑ e : E, (if ec.2 = es ++ [e] then (1 : ℝ≥0∞) else 0) := by
      by_cases hep : ep.2 = es
      · have hpre : es <+: ec.2 := by
          rw [← hep, ← hctake]; exact List.take_prefix d ec.2
        obtain ⟨tail, htail⟩ := hpre
        rcases tail with _ | ⟨e₀, _ | _⟩
        · rw [List.append_nil] at htail
          have hno : ∀ e : E, ec.2 ≠ es ++ [e] := fun e he => by
            have := congrArg List.length (htail.trans he); simp at this
          simp [hep, ← htail]
        · have hne : ec.2 ≠ es := fun he => by
            have := congrArg List.length (htail.trans he); simp at this
          have hiff : ∀ e : E, ec.2 = es ++ [e] ↔ e = e₀ := fun e => by
            rw [← htail, List.append_cancel_left_eq, List.singleton_inj, eq_comm]
          simp [hep, hne, hiff]
        · exfalso
          have := hclen
          rw [← htail] at this
          simp [hes] at this
      · have hne : ec.2 ≠ es := fun h => hep (by rw [← hctake, h, ← hes, List.take_length])
        have hno : ∀ e : E, ec.2 ≠ es ++ [e] := fun e h =>
          hep (by rw [← hctake, h, ← hes, List.take_left' rfl])
        simp [hep, hne, hno]
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_add_distrib, ih]
    calc _ + (if ep.2 = es then (1 : ℝ≥0∞) else 0)
        = (Lc.countP (fun x => decide (x.2 = es)) : ℝ≥0∞) +
            ∑ x : E, (Lc.countP (fun x_1 => decide (x_1.2 = es ++ [x])) : ℝ≥0∞) +
            ((if ec.2 = es then 1 else 0) + ∑ e : E, if ec.2 = es ++ [e] then 1 else 0) := by
          rw [hcase]
      _ = _ := by ring

end Sync

section Machine

variable {A E : Type} [Primcodable A] [Primcodable E] [DecidableEq E]

/-- Target owner count `⌊(q (as, x) t).1 * N / (q (as, x) t).2⌋`. -/
def cTarget (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) (as : List A) (x : List E) (N : ℕ) : ℕ :=
  (q (as, x) t).1 * N / (q (as, x) t).2

/-- One chronological stage `t → t + 1` on `as ++ [a]`, using `Levin.req E t : List E`. -/
def cStep (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) (as : List A) (a : A)
    (Lc Lp_next : List (Levin.Entry E)) : List (Levin.Entry E) :=
  let Ls := sync as.length (Levin.inherit Lc) Lp_next
  let x := Levin.req E t
  if x.length = as.length + 1 then
    Levin.promote
      (cTarget q t (as ++ [a]) x Ls.length - Ls.countP fun entry => decide (entry.2 = x))
      x.dropLast x Ls
  else Ls

/-- Base table at `as = []`: every input word of length `t` owns `[]`. -/
def clevNil (E : Type) : ℕ → List (Levin.Entry E)
  | 0 => [([], [])]
  | t + 1 => Levin.inherit (clevNil E t)

/-- Chronological Levin table indexed by reversed action history `as.reverse`. -/
def clevRev (q : List A × List E → ℕ → ℕ × ℕ) : List A → ℕ → List (Levin.Entry E)
  | [], t => clevNil E t
  | _ :: _, 0 => [([], [])]
  | a :: revAs, t + 1 =>
    cStep q t revAs.reverse a (clevRev q (a :: revAs) t) (clevRev q revAs (t + 1))
termination_by l t => (l.length, t)

/-- Chronological Levin table at action history `as` and input length `t`. -/
def clev (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) : List (Levin.Entry E) :=
  clevRev q as.reverse t

/-- Run function of the chronological Levin machine. -/
def crun (q : List A × List E → ℕ → ℕ × ℕ) (p : List Bool) (as : List A) : List E :=
  Levin.lookup (clev q as p.length) p

omit [Primcodable A] in
@[simp] theorem clev_nil (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) :
    clev q [] t = clevNil E t := by
  simp [clev, clevRev]

omit [Primcodable A] in
@[simp] theorem clev_zero (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) :
    clev q as 0 = [([], [])] := by
  unfold clev
  cases as.reverse <;> simp [clevRev, clevNil]

omit [Primcodable A] in
theorem clev_append_succ (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (a : A) (t : ℕ) :
    clev q (as ++ [a]) (t + 1) = cStep q t as a (clev q (as ++ [a]) t) (clev q as (t + 1)) := by
  simp [clev, clevRev]

omit [Primcodable A] [Primcodable E] [DecidableEq E] in
theorem map_fst_inherit_congr {L₁ L₂ : List (Levin.Entry E)}
    (h : L₁.map Prod.fst = L₂.map Prod.fst) :
    (Levin.inherit L₁).map Prod.fst = (Levin.inherit L₂).map Prod.fst := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons e₁ L₁ ih =>
    cases L₂ with
    | nil => simp at h
    | cons e₂ L₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      have ih' := ih h.2
      simp only [Levin.inherit, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil] at ih' ⊢
      rw [h.1, ih']

omit [Primcodable A] in
theorem map_fst_cStep (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) (as : List A) (a : A)
    {Lc Lp_next : List (Levin.Entry E)}
    (h : (Levin.inherit Lc).map Prod.fst = Lp_next.map Prod.fst) :
    (cStep q t as a Lc Lp_next).map Prod.fst = (Levin.inherit Lc).map Prod.fst := by
  unfold cStep
  dsimp only
  split_ifs
  · rw [Levin.map_fst_promote, map_fst_sync as.length h]
  · exact map_fst_sync as.length h

omit [Primcodable A] in
theorem map_fst_clev_eq_nil (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    (clev q as t).map Prod.fst = (clevNil E t).map Prod.fst := by
  induction as using List.reverseRecOn generalizing t with
  | nil => rw [clev_nil]
  | append_singleton as a ih =>
    induction t with
    | zero => simp [clevNil]
    | succ t iht =>
      rw [clev_append_succ, map_fst_cStep]
      · exact map_fst_inherit_congr iht
      · rw [ih (t + 1), clevNil]
        exact map_fst_inherit_congr iht

omit [Primcodable E] [DecidableEq E] in
theorem nodup_map_fst_clevNil (t : ℕ) : ((clevNil E t).map Prod.fst).Nodup := by
  induction t with
  | zero => simp [clevNil]
  | succ t ih => exact Levin.nodup_map_fst_inherit ih

omit [Primcodable A] in
theorem nodup_map_fst_clev (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    ((clev q as t).map Prod.fst).Nodup := by
  rw [map_fst_clev_eq_nil]
  exact nodup_map_fst_clevNil t

omit [Primcodable E] [DecidableEq E] in
theorem mem_map_fst_clevNil {t : ℕ} {w : List Bool} :
    w ∈ (clevNil E t).map Prod.fst ↔ w.length = t := by
  induction t generalizing w with
  | zero => simp [clevNil]
  | succ t ih =>
    rw [clevNil, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', he', b, rfl⟩ := Levin.mem_inherit.1 he
      have := ih.1 (List.mem_map_of_mem (f := Prod.fst) he')
      simp [this]
    · intro hw
      have hne : w ≠ [] := by rintro rfl; simp at hw
      obtain ⟨e', he', he⟩ := List.mem_map.1 (ih.2 (show w.dropLast.length = t by simp [hw]))
      exact ⟨(e'.1 ++ [w.getLast hne], e'.2), Levin.mem_inherit.2 ⟨e', he', _, rfl⟩, by
        rw [he, List.dropLast_append_getLast]⟩

omit [Primcodable A] in
theorem mem_map_fst_clev (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) {t : ℕ} {w : List Bool} :
    w ∈ (clev q as t).map Prod.fst ↔ w.length = t := by
  rw [map_fst_clev_eq_nil, mem_map_fst_clevNil]

omit [Primcodable A] in
theorem length_clev (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    (clev q as t).length = 2 ^ t := by
  have h1 : ((clev q as t).map Prod.fst).length = ((clevNil E t).map Prod.fst).length :=
    congrArg List.length (map_fst_clev_eq_nil q as t)
  simp only [List.length_map] at h1
  suffices hnil : ∀ s, (clevNil E s).length = 2 ^ s from h1.trans (hnil t)
  intro s
  induction s with
  | zero => rfl
  | succ s ih => rw [clevNil, Levin.length_inherit, ih, pow_succ, mul_comm]

omit [Primcodable A] in
theorem crun_eq {q : List A × List E → ℕ → ℕ × ℕ} {p : List Bool} {as : List A} {o : List E}
    (h : (p, o) ∈ clev q as p.length) : crun q p as = o :=
  Levin.lookup_eq (nodup_map_fst_clev q as _) h

omit [Primcodable A] in
theorem mem_clev_crun (q : List A × List E → ℕ → ℕ × ℕ) (p : List Bool) (as : List A) :
    (p, crun q p as) ∈ clev q as p.length := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((mem_map_fst_clev q as).2 (rfl : p.length = p.length))
  rwa [crun_eq he]

omit [Primcodable E] [DecidableEq E] in
theorem clevNil_snd_eq_nil : ∀ (t : ℕ) (e : Levin.Entry E), e ∈ clevNil E t → e.2 = []
  | 0, _, he => by
    simp only [clevNil, List.mem_singleton] at he
    rw [he]
  | t + 1, _, he => by
    obtain ⟨e', he', _, rfl⟩ := Levin.mem_inherit.1 he
    exact clevNil_snd_eq_nil t e' he'

omit [Primcodable E] [DecidableEq E] in
private theorem forall₂_exists_right {R : Levin.Entry E → Levin.Entry E → Prop}
    {L₁ L₂ : List (Levin.Entry E)} (hf : List.Forall₂ R L₁ L₂) :
    ∀ x ∈ L₁, ∃ y ∈ L₂, R x y := by
  induction hf with
  | nil => intro _ h; simp at h
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

omit [Primcodable A] in
/-- Mutual induction establishing length bound, causal sync with parent, and stage monotonicity
for `clev`. -/
theorem clev_invariants (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) :
    (∀ t (e : Levin.Entry E), e ∈ clev q as t → e.2.length ≤ as.length) ∧
    (∀ t, List.Forall₂ MonoRel (Levin.inherit (clev q as t)) (clev q as (t + 1))) ∧
    (∀ (a : A) t, List.Forall₂ (SyncRel as.length) (clev q (as ++ [a]) t) (clev q as t)) := by
  induction as using List.reverseRecOn with
  | nil =>
    have hlen0 : ∀ t (e : Levin.Entry E), e ∈ clev q [] t → e.2.length ≤ 0 := by
      intro t e he
      rw [clev_nil] at he
      rw [clevNil_snd_eq_nil t e he]; simp
    have hmono0 : ∀ t, List.Forall₂ MonoRel (Levin.inherit (clev q [] t)) (clev q [] (t + 1)) := by
      intro t
      rw [clev_nil, clev_nil, clevNil]
      exact List.forall₂_same.2 fun _ _ => ⟨rfl, List.prefix_rfl⟩
    refine ⟨hlen0, hmono0, fun a t => ?_⟩
    induction t with
    | zero =>
      rw [clev_zero, clev_zero]
      exact .cons ⟨rfl, by simp, rfl⟩ .nil
    | succ t iht =>
      rw [clev_append_succ, cStep]
      have hsync : List.Forall₂ (SyncRel 0)
          (sync 0 (Levin.inherit (clev q [a] t)) (clev q [] (t + 1))) (clev q [] (t + 1)) :=
        forall₂_sync_syncRel
          (forall₂_inherit (fun _ hr => ⟨congrArg (· ++ [_]) hr.1, hr.2.1, hr.2.2⟩) iht)
          (hmono0 t) (hlen0 (t + 1))
      split_ifs with hxlen
      · have hne : Levin.req E t ≠ [] := by intro h; simp [h] at hxlen
        have hcat := (List.dropLast_append_getLast hne).symm
        have hdlen : (Levin.req E t).dropLast.length = 0 := by simp [hxlen]
        rw [hcat, List.dropLast_concat]
        exact forall₂_promote_syncRel hdlen ((Levin.req E t).getLast hne) _ hsync
      · exact hsync
  | append_singleton as₀ a₀ ih =>
    obtain ⟨_, hmono0, hsync₀⟩ := ih
    have hlen1 : ∀ t (e : Levin.Entry E),
        e ∈ clev q (as₀ ++ [a₀]) t → e.2.length ≤ (as₀ ++ [a₀]).length := by
      intro t e he
      obtain ⟨_, _, hrel⟩ := forall₂_exists_right (hsync₀ a₀ t) e he
      simpa using hrel.2.1
    have hmono1 : ∀ t, List.Forall₂ MonoRel
        (Levin.inherit (clev q (as₀ ++ [a₀]) t)) (clev q (as₀ ++ [a₀]) (t + 1)) := by
      intro t
      rw [clev_append_succ, cStep]
      have hinh := forall₂_inherit (fun _ hr => ⟨congrArg (· ++ [_]) hr.1, hr.2.1, hr.2.2⟩)
        (hsync₀ a₀ t)
      have hm_sync := forall₂_sync_monoRel hinh (hmono0 t)
      split_ifs with hxlen
      · exact monoRel_trans hm_sync (forall₂_promote_mono (List.dropLast_prefix _) _ _)
      · exact hm_sync
    refine ⟨hlen1, hmono1, fun a t => ?_⟩
    induction t with
    | zero =>
      rw [clev_zero, clev_zero]
      exact .cons ⟨rfl, by simp, by simp⟩ .nil
    | succ t iht =>
      rw [clev_append_succ, cStep]
      have hinh := forall₂_inherit (fun _ hr => ⟨congrArg (· ++ [_]) hr.1, hr.2.1, hr.2.2⟩) iht
      have hsync := forall₂_sync_syncRel hinh (hmono1 t) (hlen1 (t + 1))
      split_ifs with hxlen
      · have hne : Levin.req E t ≠ [] := by intro h; simp [h] at hxlen
        have hcat := (List.dropLast_append_getLast hne).symm
        have hdlen : (Levin.req E t).dropLast.length = (as₀ ++ [a₀]).length := by simp [hxlen]
        rw [hcat, List.dropLast_concat]
        exact forall₂_promote_syncRel hdlen ((Levin.req E t).getLast hne) _ hsync
      · exact hsync

omit [Primcodable A] in
theorem crun_len_le (q : List A × List E → ℕ → ℕ × ℕ) (p : List Bool) (as : List A) :
    (crun q p as).length ≤ as.length :=
  (clev_invariants q as).1 p.length (p, crun q p as) (mem_clev_crun q p as)

omit [Primcodable A] in
theorem crun_causal (q : List A × List E → ℕ → ℕ × ℕ) (p : List Bool) (as : List A) (a : A) :
    (crun q p (as ++ [a])).take as.length = crun q p as := by
  have hc := mem_clev_crun q p (as ++ [a])
  have hsync := (clev_invariants q as).2.2 a p.length
  -- Find the matching entry in `clev q as p.length`:
  have hex : ∀ {L₁ L₂ : List (Levin.Entry E)},
      List.Forall₂ (SyncRel as.length) L₁ L₂ → ∀ ec ∈ L₁,
      ∃ ep ∈ L₂, SyncRel as.length ec ep := by
    intro L₁ L₂ hf
    induction hf with
    | nil => intro _ h; simp at h
    | cons hr _ ih =>
      intro ec hec
      rcases List.mem_cons.1 hec with rfl | hec'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨ep, hep, hsr⟩ := ih ec hec'
        exact ⟨ep, List.mem_cons_of_mem _ hep, hsr⟩
  obtain ⟨ep, hep, hk, _, htake⟩ := hex hsync _ hc
  have hkp : ep = (p, ep.2) := Prod.ext hk.symm rfl
  rw [hkp] at hep
  rw [htake, crun_eq hep]

omit [Primcodable A] in
theorem crun_prefix_append_singleton (q : List A × List E → ℕ → ℕ × ℕ) (p : List Bool)
    (b : Bool) (as : List A) :
    crun q p as <+: crun q (p ++ [b]) as := by
  have hnext := mem_clev_crun q (p ++ [b]) as
  rw [List.length_append, List.length_singleton] at hnext
  have hmono := (clev_invariants q as).2.1 p.length
  have hex : ∀ {L₁ L₂ : List (Levin.Entry E)},
      List.Forall₂ MonoRel L₁ L₂ → ∀ e₂ ∈ L₂, ∃ e₁ ∈ L₁, MonoRel e₁ e₂ := by
    intro L₁ L₂ hf
    induction hf with
    | nil => intro _ h; simp at h
    | cons hr _ ih =>
      intro e₂ he₂
      rcases List.mem_cons.1 he₂ with rfl | he₂'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨e₁, he₁, hmr⟩ := ih e₂ he₂'
        exact ⟨e₁, List.mem_cons_of_mem _ he₁, hmr⟩
  obtain ⟨e₁, he₁, hk, hpre⟩ := hex hmono _ hnext
  obtain ⟨ep, hep, b', rfl⟩ := Levin.mem_inherit.1 he₁
  dsimp only at hk hpre
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.1 hk
  rwa [crun_eq hep]

omit [Primcodable A] in
theorem crun_mono_tape (q : List A × List E → ℕ → ℕ × ℕ) (p r : List Bool) (as : List A)
    (h : p <+: r) : crun q p as <+: crun q r as := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [← List.append_assoc]
    exact ih.trans (crun_prefix_append_singleton q _ b as)

/-! #### Computability of `crun` via first-order prefix chains -/

/-- Advance the chain `[clev (as.take 0) t, ..., clev (as.take |as|) t]` to stage `t + 1`. -/
def chainAdvance (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ)
    (chain : List (List (Levin.Entry E))) : List (List (Levin.Entry E)) :=
  (List.range as.length).foldl
    (fun (acc : List (List (Levin.Entry E))) (j : ℕ) =>
      match as[j]? with
      | some a =>
        acc ++ [cStep q t (as.take j) a (chain.getD (j + 1) []) (acc.getLastD [])]
      | none => acc)
    [Levin.inherit (chain.getD 0 [])]

/-- All prefix tables `[clev (as.take 0) t, ..., clev (as.take |as|) t]` at stage `t`. -/
def clevChain (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) : ℕ → List (List (Levin.Entry E))
  | 0 => List.replicate (as.length + 1) [([], [])]
  | t + 1 => chainAdvance q as t (clevChain q as t)

omit [Primcodable A] in
theorem clevChain_eq (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    clevChain q as t = (List.range (as.length + 1)).map fun j => clev q (as.take j) t := by
  induction t with
  | zero =>
    simp only [clevChain, clev_zero]
    symm
    simp
  | succ t ih =>
    rw [clevChain, ih, chainAdvance]
    have h0 : ((List.range (as.length + 1)).map fun j => clev q (as.take j) t).getD 0 [] =
        clev q [] t := by
      simp [List.getD_eq_getElem?_getD]
    rw [h0]
    have hfold : ∀ k ≤ as.length,
        (List.range k).foldl
          (fun (acc : List (List (Levin.Entry E))) (j : ℕ) =>
            match as[j]? with
            | some a =>
              acc ++ [cStep q t (as.take j) a
                (((List.range (as.length + 1)).map fun i => clev q (as.take i) t).getD (j + 1) [])
                (acc.getLastD [])]
            | none => acc)
          [Levin.inherit (clev q [] t)] =
          (List.range (k + 1)).map fun j => clev q (as.take j) (t + 1) := by
      intro k hk
      induction k with
      | zero => simp [clev_nil, clevNil]
      | succ k ihk =>
        have hklt : k < as.length := hk
        rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
          ihk hklt.le, List.getElem?_eq_getElem hklt]
        dsimp only
        have hgetD : ((List.range (as.length + 1)).map fun i => clev q (as.take i) t).getD
            (k + 1) [] = clev q (as.take (k + 1)) t := by
          have hk1 : k + 1 < as.length + 1 := by omega
          simp [List.getD_eq_getElem?_getD, hk1]
        have hlast : ((List.range (k + 1)).map fun j => clev q (as.take j) (t + 1)).getLastD [] =
            clev q (as.take k) (t + 1) := by
          rw [List.range_succ (n := k), List.map_append, List.map_singleton,
            List.getLastD_concat]
        have htake_succ : as.take (k + 1) = as.take k ++ [as[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some]
        rw [hgetD, hlast, htake_succ, ← clev_append_succ]
        rw [List.range_succ (n := k + 1), List.map_append, List.map_singleton, htake_succ]
    exact hfold as.length le_rfl

omit [Primcodable A] in
theorem clev_eq_chain_getLastD (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    clev q as t = (clevChain q as t).getLastD [] := by
  rw [clevChain_eq, List.range_succ, List.map_append, List.map_singleton,
    List.getLastD_concat, List.take_length]

omit [DecidableEq E] in
theorem primrec_sync :
    Primrec fun x : ℕ × List (Levin.Entry E) × List (Levin.Entry E) =>
      sync x.1 x.2.1 x.2.2 := by
  -- Express `sync d L₁ L₂` via index scan over `min L₁.length L₂.length`:
  have hsync_eq : ∀ (d : ℕ) (L₁ L₂ : List (Levin.Entry E)),
      sync d L₁ L₂ = (List.range (min L₁.length L₂.length)).map fun i =>
        let ec := L₁.getD i ([], [])
        let ep := L₂.getD i ([], [])
        (ec.1, if ec.2.length = d + 1 then ec.2 else ep.2) := by
    intro d L₁ L₂
    induction L₁ generalizing L₂ with
    | nil => simp [sync]
    | cons ec L₁ ih =>
      cases L₂ with
      | nil => simp [sync]
      | cons ep L₂ =>
        simp only [sync, List.length_cons, Nat.succ_min_succ, Nat.succ_eq_add_one,
          List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        rw [ih L₂]
        refine List.map_congr_left fun i _ => ?_
        simp [List.getD_eq_getElem?_getD]
  have hd : Primrec fun p : (ℕ × List (Levin.Entry E) × List (Levin.Entry E)) × ℕ => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hL1 : Primrec fun p : (ℕ × List (Levin.Entry E) × List (Levin.Entry E)) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hL2 : Primrec fun p : (ℕ × List (Levin.Entry E) × List (Levin.Entry E)) × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hgetD : Primrec₂ fun (L : List (Levin.Entry E)) (i : ℕ) => L.getD i ([], []) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const (([], []) : Levin.Entry E))).of_eq fun ⟨L, i⟩ => by
      simp [List.getD_eq_getElem?_getD]
  have hec := hgetD.comp hL1 Primrec.snd
  have hep := hgetD.comp hL2 Primrec.snd
  have hlen : Primrec fun x : ℕ × List (Levin.Entry E) × List (Levin.Entry E) =>
      List.range (min x.2.1.length x.2.2.length) :=
    Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.list_map hlen
    (Primrec.pair (Primrec.fst.comp hec)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp hec))
          (Primrec.succ.comp hd))
        (Primrec.snd.comp hec) (Primrec.snd.comp hep))).to₂).of_eq
    (g := fun x : ℕ × List (Levin.Entry E) × List (Levin.Entry E) => sync x.1 x.2.1 x.2.2)
    fun ⟨d, L₁, L₂⟩ => (hsync_eq d L₁ L₂).symm

omit [Primcodable A] [Primcodable E] in
theorem promote_zero (y x : List E) :
    ∀ L : List (Levin.Entry E), Levin.promote 0 y x L = L
  | [] => rfl
  | _ :: L => by rw [Levin.promote_cons_neg L (by simp), promote_zero y x L]

omit [Primcodable A] [Primcodable E] [DecidableEq E] in
theorem primrec_list_countP {β γ : Type} [Primcodable β] [Primcodable γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun b => (f b).countP (p b) := by
  have hsum : ∀ (l : List γ) (g : γ → Bool),
      (l.map fun c => if g c = true then 1 else 0).sum = l.countP g := by
    intro l g
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      cases g c <;> simp [Nat.add_comm]
  exact (Primrec.list_sum (Primrec.list_map hf
    (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).to₂)).of_eq fun b => hsum (f b) (p b)

/-- Primitive-recursive core of `cStep` given a precomputed rational pair `qv = q (as ++ [a], x) t`. -/
def cStepPrim (d : ℕ) (x : List E) (qv : ℕ × ℕ)
    (Lc Lp_next : List (Levin.Entry E)) : List (Levin.Entry E) :=
  let Ls := sync d (Levin.inherit Lc) Lp_next
  Levin.promote
    (if x.length = d + 1 then
      qv.1 * Ls.length / qv.2 - Ls.countP fun entry => decide (entry.2 = x)
    else 0)
    x.dropLast x Ls

omit [Primcodable A] in
theorem cStep_eq_cStepPrim (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) (as : List A) (a : A)
    (Lc Lp_next : List (Levin.Entry E)) :
    cStep q t as a Lc Lp_next =
      cStepPrim as.length (Levin.req E t) (q (as ++ [a], Levin.req E t) t) Lc Lp_next := by
  unfold cStep cStepPrim cTarget
  dsimp only
  split_ifs with h
  · rfl
  · exact (promote_zero _ _ _).symm

omit [Primcodable A] in
theorem primrec_cStepPrim :
    Primrec fun u : ℕ × List E × (ℕ × ℕ) × List (Levin.Entry E) × List (Levin.Entry E) =>
      cStepPrim u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 := by
  let U := ℕ × List E × (ℕ × ℕ) × List (Levin.Entry E) × List (Levin.Entry E)
  have hd : Primrec fun u : U => u.1 := Primrec.fst
  have hx : Primrec fun u : U => u.2.1 := Primrec.fst.comp Primrec.snd
  have hqv : Primrec fun u : U => u.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hLc : Primrec fun u : U => u.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hLp : Primrec fun u : U => u.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hLs : Primrec fun u : U => sync u.1 (Levin.inherit u.2.2.2.1) u.2.2.2.2 :=
    primrec_sync.comp (Primrec.pair hd (Primrec.pair (Levin.primrec_inherit.comp hLc) hLp))
  have hcnt : Primrec fun u : U =>
      (sync u.1 (Levin.inherit u.2.2.2.1) u.2.2.2.2).countP fun entry => decide (entry.2 = u.2.1) :=
    primrec_list_countP hLs
      (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (hx.comp Primrec.fst)).to₂
  have htar : Primrec fun u : U =>
      u.2.2.1.1 * (sync u.1 (Levin.inherit u.2.2.2.1) u.2.2.2.2).length / u.2.2.1.2 :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp hqv) (Primrec.list_length.comp hLs))
      (Primrec.snd.comp hqv)
  have hquota : Primrec fun u : U =>
      if u.2.1.length = u.1 + 1 then
        u.2.2.1.1 * (sync u.1 (Levin.inherit u.2.2.2.1) u.2.2.2.2).length / u.2.2.1.2 -
          (sync u.1 (Levin.inherit u.2.2.2.1) u.2.2.2.2).countP fun entry => decide (entry.2 = u.2.1)
      else 0 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp hx) (Primrec.succ.comp hd))
      (Primrec.nat_sub.comp htar hcnt)
      (Primrec.const 0)
  exact Levin.primrec_promote.comp
    (Primrec.pair hquota (Primrec.pair (Levin.primrec_dropLast.comp hx) (Primrec.pair hx hLs)))

/-- Primitive-recursive chain step consuming a list `qvs` of length `n = |as|` of `q`-values. -/
def chainAdvancePrim (n : ℕ) (x : List E) (qvs : List (ℕ × ℕ))
    (chain : List (List (Levin.Entry E))) : List (List (Levin.Entry E)) :=
  (List.range n).foldl
    (fun (acc : List (List (Levin.Entry E))) (j : ℕ) =>
      acc ++ [cStepPrim j x (qvs.getD j (0, 0)) (chain.getD (j + 1) []) (acc.getLastD [])])
    [Levin.inherit (chain.getD 0 [])]

omit [Primcodable A] in
theorem primrec_chainAdvancePrim :
    Primrec fun w : ℕ × List E × List (ℕ × ℕ) × List (List (Levin.Entry E)) =>
      chainAdvancePrim w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  let Chain := List (List (Levin.Entry E))
  let W := ℕ × List E × List (ℕ × ℕ) × Chain
  have hgetD_chain : Primrec₂ fun (c : Chain) (i : ℕ) => c.getD i [] :=
    Primrec.list_getD []
  have hlastD : Primrec fun c : Chain => c.getLastD [] :=
    (hgetD_chain.comp Primrec.id
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))).of_eq fun c => by
      rcases List.eq_nil_or_concat' c with rfl | ⟨init, last, rfl⟩
      · simp
      · simp [List.getD_eq_getElem?_getD]
  have hgetD_qv : Primrec₂ fun (l : List (ℕ × ℕ)) (i : ℕ) => l.getD i (0, 0) :=
    Primrec.list_getD (0, 0)
  have hstep : Primrec₂ fun (w : W) (aj : Chain × ℕ) =>
      aj.1 ++ [cStepPrim aj.2 w.2.1 (w.2.2.1.getD aj.2 (0, 0))
        (w.2.2.2.getD (aj.2 + 1) []) (aj.1.getLastD [])] := by
    have hj : Primrec fun z : W × (Chain × ℕ) => z.2.2 := Primrec.snd.comp Primrec.snd
    have hacc : Primrec fun z : W × (Chain × ℕ) => z.2.1 := Primrec.fst.comp Primrec.snd
    have hx : Primrec fun z : W × (Chain × ℕ) => z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hqvs : Primrec fun z : W × (Chain × ℕ) => z.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hch : Primrec fun z : W × (Chain × ℕ) => z.1.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hc : Primrec fun z : W × (Chain × ℕ) =>
        cStepPrim z.2.2 z.1.2.1 (z.1.2.2.1.getD z.2.2 (0, 0))
          (z.1.2.2.2.getD (z.2.2 + 1) []) (z.2.1.getLastD []) :=
      primrec_cStepPrim.comp (Primrec.pair hj
        (Primrec.pair hx
          (Primrec.pair (hgetD_qv.comp hqvs hj)
            (Primrec.pair (hgetD_chain.comp hch (Primrec.succ.comp hj))
              (hlastD.comp hacc)))))
    exact (Primrec.list_concat.comp hacc hc).to₂
  have hinit : Primrec fun w : W => [Levin.inherit (w.2.2.2.getD 0 [])] :=
    Primrec.list_cons.comp
      (Levin.primrec_inherit.comp
        (hgetD_chain.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)))
      (Primrec.const [])
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) hinit hstep

/-- List of rational bounds `[q (as.take 1, req E t) t, ..., q (as.take |as|, req E t) t]`. -/
def qvals (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) : List (ℕ × ℕ) :=
  Nat.rec [] (fun j acc => acc ++ [q (as.take (j + 1), Levin.req E t) t]) as.length

omit [Primcodable A] [DecidableEq E] in
theorem qvals_eq_map (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ) :
    qvals q as t = (List.range as.length).map fun j => q (as.take (j + 1), Levin.req E t) t := by
  unfold qvals
  generalize as.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, ← ih]

omit [Primcodable A] in
theorem chainAdvance_eq_prim (q : List A × List E → ℕ → ℕ × ℕ) (as : List A) (t : ℕ)
    (chain : List (List (Levin.Entry E))) :
    chainAdvance q as t chain =
      chainAdvancePrim as.length (Levin.req E t) (qvals q as t) chain := by
  rw [chainAdvance, chainAdvancePrim, qvals_eq_map]
  have hfold : ∀ k ≤ as.length, ∀ init : List (List (Levin.Entry E)),
      (List.range k).foldl
        (fun acc j =>
          match as[j]? with
          | some a => acc ++ [cStep q t (as.take j) a (chain.getD (j + 1) []) (acc.getLastD [])]
          | none => acc) init =
      (List.range k).foldl
        (fun acc j =>
          acc ++ [cStepPrim j (Levin.req E t)
            (((List.range as.length).map fun i => q (as.take (i + 1), Levin.req E t) t).getD j (0, 0))
            (chain.getD (j + 1) []) (acc.getLastD [])]) init := by
    intro k hk init
    induction k with
    | zero => rfl
    | succ k ih =>
      have hklt : k < as.length := hk
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
        List.foldl_nil, List.foldl_nil, ih hklt.le, List.getElem?_eq_getElem hklt]
      dsimp only
      have hqv : ((List.range as.length).map fun i =>
          q (as.take (i + 1), Levin.req E t) t).getD k (0, 0) =
          q (as.take (k + 1), Levin.req E t) t := by
        simp [List.getD_eq_getElem?_getD, hklt]
      have htake_len : (as.take k).length = k := List.length_take_of_le hklt.le
      have htake_succ : as.take k ++ [as[k]] = as.take (k + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some]
      rw [cStep_eq_cStepPrim, htake_len, htake_succ, hqv]
  exact hfold as.length le_rfl _

omit [DecidableEq E] in
theorem computable_qvals {q : List A × List E → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable₂ (qvals q) := by
  have hstep : Computable₂ fun (p : List A × ℕ) (ja : ℕ × List (ℕ × ℕ)) =>
      ja.2 ++ [q (p.1.take (ja.1 + 1), Levin.req E p.2) p.2] := by
    have hqcall : Computable fun z : (List A × ℕ) × (ℕ × List (ℕ × ℕ)) =>
        q (z.1.1.take (z.2.1 + 1), Levin.req E z.1.2) z.1.2 :=
      hq.comp
        (Computable.pair
          (Primrec.list_take.to_comp.comp
            (Computable.succ.comp (Computable.fst.comp Computable.snd))
            (Computable.fst.comp Computable.fst))
          (Levin.primrec_req.to_comp.comp (Computable.snd.comp Computable.fst)))
        (Computable.snd.comp Computable.fst)
    exact (Computable.list_concat.comp (Computable.snd.comp Computable.snd) hqcall).to₂
  exact ((Computable.nat_rec (Computable.list_length.comp Computable.fst)
    (Computable.const ([] : List (ℕ × ℕ))) hstep).of_eq
    (g := fun p : List A × ℕ => qvals q p.1 p.2) fun ⟨as, t⟩ => rfl).to₂

theorem computable_clev {q : List A × List E → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable₂ (clev q) := by
  let Chain := List (List (Levin.Entry E))
  have hlastD : Primrec fun c : Chain => c.getLastD [] :=
    ((Primrec.list_getD ([] : List (Levin.Entry E))).comp Primrec.id
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))).of_eq fun c => by
      rcases List.eq_nil_or_concat' c with rfl | ⟨init, last, rfl⟩
      · simp
      · simp [List.getD_eq_getElem?_getD]
  have hrep_init : Computable fun p : List A × ℕ =>
      List.replicate (p.1.length + 1) ([([], [])] : List (Levin.Entry E)) :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.list_length.comp Primrec.fst)))
      (Primrec.const ([([], [])] : List (Levin.Entry E))).to₂).to_comp.of_eq
      (g := fun p : List A × ℕ => List.replicate (p.1.length + 1) ([([], [])] : List (Levin.Entry E)))
      fun ⟨as, _⟩ => by simp [List.map_const']
  have hadv : Computable₂ fun (p : List A × ℕ) (tc : ℕ × Chain) =>
      chainAdvance q p.1 tc.1 tc.2 := by
    refine (primrec_chainAdvancePrim.to_comp.comp
      (Computable.pair (Computable.list_length.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (Levin.primrec_req.to_comp.comp (Computable.fst.comp Computable.snd))
          (Computable.pair
            ((computable_qvals hq).comp (Computable.fst.comp Computable.fst)
              (Computable.fst.comp Computable.snd))
            (Computable.snd.comp Computable.snd))))).of_eq
      (g := fun ptc : (List A × ℕ) × (ℕ × Chain) => chainAdvance q ptc.1.1 ptc.2.1 ptc.2.2)
      (fun ⟨p, tc⟩ => (chainAdvance_eq_prim q p.1 tc.1 tc.2).symm) |>.to₂
  have hchain : Computable fun p : List A × ℕ => clevChain q p.1 p.2 := by
    refine (Computable.nat_rec Computable.snd hrep_init hadv).of_eq
      (g := fun p : List A × ℕ => clevChain q p.1 p.2) fun ⟨as, t⟩ => ?_
    induction t with
    | zero => rfl
    | succ t ih => simp only [clevChain]; rw [← ih]
  exact ((hlastD.to_comp.comp hchain).of_eq
    (g := fun p : List A × ℕ => clev q p.1 p.2)
    fun ⟨as, t⟩ => (clev_eq_chain_getLastD q as t).symm).to₂

theorem computable_crun {q : List A × List E → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable₂ (crun q) :=
  Levin.primrec_lookup.to_comp.comp
    ((computable_clev hq).comp Computable.snd (Computable.list_length.comp Computable.fst))
    Computable.fst

end Machine

end ChronLevin

/-- **Chronological Levin machine** for a computable family `q` of rational lower approximations. -/
def chronLevinMachine {A E : Type} [Primcodable A] [Primcodable E]
    {q : List A × List E → ℕ → ℕ × ℕ} (hq : Computable₂ q) : ChronMachine A E :=
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  { run := ChronLevin.crun q
    len_le := ChronLevin.crun_len_le q
    mono_tape := ChronLevin.crun_mono_tape q
    causal := ChronLevin.crun_causal q
    comp := ChronLevin.computable_crun hq }

namespace ChronLevin

section Limit

variable {A E : Type} [Primcodable A] [Primcodable E] [Fintype E]
variable {q : List A × List E → ℕ → ℕ × ℕ}

/-- Number of length-`t` input words whose output on `as` is exactly `es`. -/
def exactCnt (q : List A × List E → ℕ → ℕ × ℕ) (t : ℕ) (as : List A) (es : List E) : ℕ :=
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  (clev q as t).countP fun entry => decide (entry.2 = es)

omit [Fintype E] in
theorem chronPrefixCount_chronLevinMachine (hq : Computable₂ q) {as : List A} {es : List E}
    (hlen : as.length = es.length) (t : ℕ) :
    chronPrefixCount (chronLevinMachine hq) as es t = exactCnt q t as es := by
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  let : DecidableEq (List E) := Encodable.decidableEqOfEncodable _
  have hperm : (bitWords t).Perm ((clev q as t).map Prod.fst) :=
    (List.perm_ext_iff_of_nodup (nodup_bitWords t) (nodup_map_fst_clev q as t)).2 fun w => by
      rw [mem_bitWords, mem_map_fst_clev]
  simp only [chronPrefixCount, hlen, ↓reduceIte, exactCnt]
  rw [hperm.countP_eq, List.countP_map]
  refine List.countP_congr fun entry he => ?_
  have hlen_entry : entry.1.length = t :=
    (mem_map_fst_clev q as).1 (List.mem_map_of_mem (f := Prod.fst) he)
  have hcrun : crun q entry.1 as = entry.2 :=
    crun_eq (show (entry.1, entry.2) ∈ clev q as entry.1.length by rwa [hlen_entry])
  simp only [Function.comp_apply, decide_eq_true_eq, chronLevinMachine, hcrun]

omit [Fintype E] in
theorem chronM_chronLevinMachine (hq : Computable₂ q) {as : List A} {es : List E}
    (hlen : as.length = es.length) :
    chronM (chronLevinMachine hq) as es = ⨆ t, (exactCnt q t as es : ℝ≥0∞) * 2⁻¹ ^ t := by
  rw [chronM_eq_iSup_chronPrefixCount]
  simp only [chronPrefixCount_chronLevinMachine hq hlen]

omit [Fintype E] in
theorem exactCnt_mul_le_chronM (hq : Computable₂ q) {as : List A} {es : List E}
    (hlen : as.length = es.length) (t : ℕ) :
    (exactCnt q t as es : ℝ≥0∞) * 2⁻¹ ^ t ≤ chronM (chronLevinMachine hq) as es := by
  rw [chronM_chronLevinMachine hq hlen]
  exact le_iSup (fun t => (exactCnt q t as es : ℝ≥0∞) * 2⁻¹ ^ t) t

omit [Fintype E] in
theorem monotone_exactCnt_mul (hq : Computable₂ q) {as : List A} {es : List E}
    (hlen : as.length = es.length) :
    Monotone fun t => (exactCnt q t as es : ℝ≥0∞) * 2⁻¹ ^ t := by
  simpa only [chronPrefixCount_chronLevinMachine hq hlen] using
    monotone_chronPrefixCount_mul (chronLevinMachine hq) as es

omit [Primcodable A] [Fintype E] in
theorem exactCnt_zero_of_ne_nil (as : List A) {es : List E} (hes : es ≠ []) :
    exactCnt q 0 as es = 0 := by
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  simp [exactCnt, hes]

omit [Primcodable A] [Fintype E] in
theorem exactCnt_succ_of_ne_cReq (as : List A) (a : A) {es : List E}
    (hlen : as.length = es.length) (e : E) (t : ℕ)
    (hne : Levin.req E t ≠ es ++ [e]) :
    exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) = 2 * exactCnt q t (as ++ [a]) (es ++ [e]) := by
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  simp only [exactCnt, clev_append_succ, cStep]
  have hsync_cnt :
      (sync as.length (Levin.inherit (clev q (as ++ [a]) t)) (clev q as (t + 1))).countP
        (fun x => decide (x.2 = es ++ [e])) =
      2 * (clev q (as ++ [a]) t).countP (fun x => decide (x.2 = es ++ [e])) := by
    rw [countP_sync_singleton hlen.symm e _ ((clev_invariants q as).1 (t + 1)),
      Levin.countP_inherit (fun o => decide (o = es ++ [e]))]
    rw [Levin.length_inherit, length_clev, length_clev, pow_succ, mul_comm]
  split_ifs with hxlen
  · have hdiff0 : (Levin.req E t).dropLast ≠ es ++ [e] := fun heq => by
      have := congrArg List.length heq
      simp [hxlen, hlen] at this
    rw [Levin.countP_promote_of_eq (fun o => decide (o = es ++ [e]))
      (by simp [hne, hdiff0]), hsync_cnt]
  · exact hsync_cnt

omit [Primcodable A] [Fintype E] in
theorem exactCnt_succ_cReq (as : List A) (a : A) {es : List E}
    (hlen : as.length = es.length) (e : E) (t : ℕ) (hreq : Levin.req E t = es ++ [e]) :
    let : DecidableEq E := Encodable.decidableEqOfEncodable E
    let freeSync :=
      (sync as.length (Levin.inherit (clev q (as ++ [a]) t)) (clev q as (t + 1))).countP
        fun x => decide (x.2 = es)
    exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) =
      2 * exactCnt q t (as ++ [a]) (es ++ [e]) +
        min (cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) -
              2 * exactCnt q t (as ++ [a]) (es ++ [e]))
            freeSync ∧
    ((clev q (as ++ [a]) (t + 1)).countP fun x => decide (x.2 = es)) +
      min (cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) -
            2 * exactCnt q t (as ++ [a]) (es ++ [e]))
          freeSync = freeSync := by
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  set Ls := sync as.length (Levin.inherit (clev q (as ++ [a]) t)) (clev q as (t + 1))
  have hLs_len : Ls.length = 2 ^ (t + 1) := by
    have := congrArg List.length (map_fst_sync as.length
      (Lc := Levin.inherit (clev q (as ++ [a]) t))
      (Lp := clev q as (t + 1)) (by
        rw [map_fst_clev_eq_nil q as (t + 1), clevNil]
        exact map_fst_inherit_congr (map_fst_clev_eq_nil q (as ++ [a]) t)))
    simp only [List.length_map, Levin.length_inherit, length_clev] at this
    rw [this, pow_succ, mul_comm]
  have hsync_cnt :
      Ls.countP (fun x => decide (x.2 = es ++ [e])) = 2 * exactCnt q t (as ++ [a]) (es ++ [e]) := by
    rw [countP_sync_singleton hlen.symm e _ ((clev_invariants q as).1 (t + 1)),
      Levin.countP_inherit (fun o => decide (o = es ++ [e]))]
    · rfl
    · rw [Levin.length_inherit, length_clev, length_clev, pow_succ, mul_comm]
  have hne : es ++ [e] ≠ es := fun h => by
    have := congrArg List.length h; simp at this
  have hstep_eq : clev q (as ++ [a]) (t + 1) =
      Levin.promote
        (cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) -
          2 * exactCnt q t (as ++ [a]) (es ++ [e]))
        es (es ++ [e]) Ls := by
    rw [clev_append_succ, cStep, hreq]
    have hxlen : (es ++ [e]).length = as.length + 1 := by simp [hlen]
    rw [ite_eq_left hxlen, List.dropLast_concat, hLs_len, hsync_cnt]
  constructor
  · simp only [exactCnt]
    rw [hstep_eq, Levin.countP_promote_gain (fun o => decide (o = es ++ [e]))
      (by simp) (by simp [hne.symm]), hsync_cnt]
    rfl
  · rw [hstep_eq]
    exact Levin.countP_promote_loss (fun o => decide (o = es))
      (by simp [hne]) (by simp) _ Ls

section WithNu

variable {ν : List A → List E → ℝ≥0∞}
  (hsup : ∀ x : List A × List E, ν x.1 x.2 = ⨆ n, ((q x n).1 : ℝ≥0∞) / (q x n).2)
  (hmono : ∀ x : List A × List E, Monotone fun n => ((q x n).1 : ℝ≥0∞) / (q x n).2)
  (hfin : ∀ x : List A × List E, ν x.1 x.2 ≠ ⊤)

omit [Primcodable A] [Primcodable E] [Fintype E] in
include hsup in
theorem cApprox_le (x : List A × List E) (n : ℕ) :
    ((q x n).1 : ℝ≥0∞) / (q x n).2 ≤ ν x.1 x.2 := by
  rw [hsup x]
  exact le_iSup (fun n => ((q x n).1 : ℝ≥0∞) / (q x n).2) n

omit [Primcodable A] [Primcodable E] [Fintype E] in
include hsup hfin in
theorem cApprox_ne_top (x : List A × List E) (n : ℕ) :
    ((q x n).1 : ℝ≥0∞) / (q x n).2 ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin x) (cApprox_le hsup x n)

omit [Primcodable A] [Fintype E] in
include hsup hfin in
theorem exactCnt_mul_le (as : List A) (a : A) {es : List E} (hlen : as.length = es.length)
    (e : E) (t : ℕ) :
    (exactCnt q t (as ++ [a]) (es ++ [e]) : ℝ≥0∞) * 2⁻¹ ^ t ≤ ν (as ++ [a]) (es ++ [e]) := by
  induction t with
  | zero =>
    have h0 := exactCnt_zero_of_ne_nil (q := q) (as ++ [a]) (es := es ++ [e]) (by simp)
    simp [h0]
  | succ t ih =>
    by_cases hreq : Levin.req E t = es ++ [e]
    · have ⟨hg, _⟩ := exactCnt_succ_cReq (q := q) as a hlen e t hreq
      have hmax : exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) ≤
          max (2 * exactCnt q t (as ++ [a]) (es ++ [e]))
              (cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1))) := by omega
      have htar : (cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) ≤
          ((q (as ++ [a], es ++ [e]) t).1 : ℝ≥0∞) / (q (as ++ [a], es ++ [e]) t).2 :=
        (Levin.floor_bounds _ _ (t + 1) (cApprox_ne_top hsup hfin (as ++ [a], es ++ [e]) t)).1
      rcases le_max_iff.1 hmax with h1 | h1
      · calc (exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) : ℝ≥0∞) * 2⁻¹ ^ (t + 1)
            ≤ ((2 * exactCnt q t (as ++ [a]) (es ++ [e]) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) :=
              mul_le_mul_left (Nat.cast_le.2 h1) _
          _ = (exactCnt q t (as ++ [a]) (es ++ [e]) : ℝ≥0∞) * 2⁻¹ ^ t :=
              Levin.two_mul_cast_mul _ _
          _ ≤ ν (as ++ [a]) (es ++ [e]) := ih
      · exact (mul_le_mul_left (Nat.cast_le.2 h1) _).trans
          (htar.trans (cApprox_le hsup (as ++ [a], es ++ [e]) t))
    · rw [exactCnt_succ_of_ne_cReq as a hlen e t hreq, Levin.two_mul_cast_mul]
      exact ih

omit [Fintype E] in
include hsup hfin in
theorem chronM_chronLevinMachine_le (hq : Computable₂ q) (as : List A) (a : A) {es : List E}
    (hlen : as.length = es.length) (e : E) :
    chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) ≤ ν (as ++ [a]) (es ++ [e]) := by
  rw [chronM_chronLevinMachine hq (by simp [hlen])]
  exact iSup_le (exactCnt_mul_le hsup hfin as a hlen e)

include hsup hmono hfin in
theorem le_chronM_chronLevinMachine (hq : Computable₂ q) (as : List A) (a : A) {es : List E}
    (hlen : as.length = es.length) (e : E)
    (hpar : ∑ e' : E, ν (as ++ [a]) (es ++ [e']) ≤ chronM (chronLevinMachine hq) as es) :
    ν (as ++ [a]) (es ++ [e]) ≤ chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) := by
  let : DecidableEq E := Encodable.decidableEqOfEncodable E
  set R : ℝ≥0∞ := ∑ e' ∈ Finset.univ.erase e, ν (as ++ [a]) (es ++ [e'])
  have hsplit : ∑ e' : E, ν (as ++ [a]) (es ++ [e']) = ν (as ++ [a]) (es ++ [e]) + R := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hRfin : R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_self.trans hsplit.ge).trans
        (hpar.trans ((isChronSemimeasure_chronM _).le_one as es)))
  by_contra hlt
  rw [not_le] at hlt
  have hlt' := hlt
  rw [hsup (as ++ [a], es ++ [e])] at hlt'
  obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.1 hlt'
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_two_pow_lt (tsub_pos_of_lt hn₀).ne'
  have hj' : chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) + 2⁻¹ ^ j <
      ((q (as ++ [a], es ++ [e]) n₀).1 : ℝ≥0∞) / (q (as ++ [a], es ++ [e]) n₀).2 :=
    lt_tsub_iff_left.1 hj
  have key : ∀ s, (exactCnt q s as es : ℝ≥0∞) * 2⁻¹ ^ s ≤
      chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) + R := by
    intro s
    obtain ⟨t, ht, hreq⟩ := Levin.exists_req_eq (es ++ [e]) (max s (max n₀ j))
    have hst : s ≤ t + 1 := by omega
    have hnt : n₀ ≤ t := by omega
    have hjt : j ≤ t + 1 := by omega
    have ⟨hgain, hloss⟩ := exactCnt_succ_cReq (q := q) as a hlen e t hreq
    have hor : cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) ≤
        exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) ∨
        ((clev q (as ++ [a]) (t + 1)).countP fun x => decide (x.2 = es)) = 0 := by omega
    rcases hor with hA | hB
    · exfalso
      have h1 : ((q (as ++ [a], es ++ [e]) t).1 : ℝ≥0∞) / (q (as ++ [a], es ++ [e]) t).2 <
          ((cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) : ℝ≥0∞) + 1) * 2⁻¹ ^ (t + 1) :=
        (Levin.floor_bounds _ _ (t + 1) (cApprox_ne_top hsup hfin (as ++ [a], es ++ [e]) t)).2
      have h2 : ((cTarget q t (as ++ [a]) (es ++ [e]) (2 ^ (t + 1)) : ℝ≥0∞) + 1) * 2⁻¹ ^ (t + 1) ≤
          chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) + 2⁻¹ ^ j := by
        rw [add_mul, one_mul]
        exact add_le_add
          ((mul_le_mul_left (Nat.cast_le.2 hA) _).trans
            (exactCnt_mul_le_chronM hq (by simp [hlen]) _))
          (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) hjt)
      exact lt_irrefl _
        (((h1.trans_le h2).trans hj').trans_le (hmono (as ++ [a], es ++ [e]) hnt))
    · have hpart := countP_parent_eq_free_add_sum hlen.symm
        ((clev_invariants q as).2.2 a (t + 1))
      rw [hB, Nat.cast_zero, zero_add] at hpart
      have hmass : (exactCnt q (t + 1) as es : ℝ≥0∞) * 2⁻¹ ^ (t + 1) =
          (exactCnt q (t + 1) (as ++ [a]) (es ++ [e]) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) +
            ∑ e' ∈ Finset.univ.erase e,
              (exactCnt q (t + 1) (as ++ [a]) (es ++ [e']) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) := by
        change ((clev q as (t + 1)).countP (fun x => decide (x.2 = es)) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) = _
        rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), add_mul, Finset.sum_mul]
        rfl
      calc (exactCnt q s as es : ℝ≥0∞) * 2⁻¹ ^ s
          ≤ (exactCnt q (t + 1) as es : ℝ≥0∞) * 2⁻¹ ^ (t + 1) :=
            monotone_exactCnt_mul hq hlen hst
        _ = _ := hmass
        _ ≤ chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) + R :=
          add_le_add (exactCnt_mul_le_chronM hq (by simp [hlen]) _)
            (Finset.sum_le_sum fun e' _ => exactCnt_mul_le hsup hfin as a hlen e' (t + 1))
  have hpar_le : chronM (chronLevinMachine hq) as es ≤
      chronM (chronLevinMachine hq) (as ++ [a]) (es ++ [e]) + R := by
    rw [chronM_chronLevinMachine hq hlen]
    exact iSup_le key
  exact lt_irrefl _ (((hsplit.symm.le.trans hpar).trans hpar_le).trans_lt
    (ENNReal.add_lt_add_right hRfin hlt))

end WithNu

end Limit

end ChronLevin

/-- **Chronological Levin's theorem**: every lower semicomputable chronological semimeasure `ν`
over `Primcodable` action alphabet `A` and finite `Primcodable` percept alphabet `E` equals
`chronM M` for a causal monotone machine `M : ChronMachine A E` on all nonempty histories `(as, es)`
(at `([], [])`, `chronM M [] [] = 1` whereas `ν [] []` may be `< 1`). -/
theorem exists_chronMachine_chronM_eq_of_ne_nil {A E : Type} [Primcodable A] [Primcodable E]
    [Fintype E] {ν : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν)
    (hlsc : LowerSemicomputable fun p : List A × List E => ν p.1 p.2) :
    ∃ M : ChronMachine A E, ∀ (as : List A) (es : List E), (as ≠ [] ∨ es ≠ []) →
      chronM M as es = ν as es := by
  obtain ⟨q, hq, hmono, hsup⟩ := hlsc
  have hfin : ∀ x : List A × List E, ν x.1 x.2 ≠ ⊤ := fun x => hν.ne_top x.1 x.2
  have main : ∀ (as : List A) (es : List E), as.length = es.length →
      (∀ a : A, ∑ e : E, ν (as ++ [a]) (es ++ [e]) ≤ chronM (chronLevinMachine hq) as es) ∧
      (as ≠ [] → chronM (chronLevinMachine hq) as es = ν as es) := by
    intro as es hlen
    induction as using List.reverseRecOn generalizing es with
    | nil =>
      have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
      subst hes
      exact ⟨fun a => by
        rw [chronM_nil]
        exact (hν.chron_superadditive [] [] rfl a).trans hν.nil_le,
        fun h => absurd rfl h⟩
    | append_singleton as₀ a ih =>
      rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
      · simp at hlen
      simp only [List.length_append, List.length_singleton] at hlen
      have hlen₀ : as₀.length = es₀.length := by omega
      have heq : chronM (chronLevinMachine hq) (as₀ ++ [a]) (es₀ ++ [e]) =
          ν (as₀ ++ [a]) (es₀ ++ [e]) :=
        le_antisymm
          (ChronLevin.chronM_chronLevinMachine_le hsup hfin hq as₀ a hlen₀ e)
          (ChronLevin.le_chronM_chronLevinMachine hsup hmono hfin hq as₀ a hlen₀ e
            ((ih es₀ hlen₀).1 a))
      exact ⟨fun a' => heq ▸ hν.chron_superadditive _ _ (by simp [hlen₀]) a', fun _ => heq⟩
  refine ⟨chronLevinMachine hq, fun as es hne => ?_⟩
  by_cases hlen : as.length = es.length
  · have has_ne : as ≠ [] := by
      rcases hne with h | h
      · exact h
      · intro rfl; simp at hlen; exact h (List.length_eq_zero_iff.1 hlen.symm)
    exact (main as es hlen).2 has_ne
  · rw [chronM_length_ne _ hlen, hν.length_ne hlen]

/-- **Chronological Levin's theorem, normalised form (`ν [] [] = 1`)**: `chronM M = ν` everywhere. -/
theorem exists_chronMachine_chronM_eq {A E : Type} [Primcodable A] [Primcodable E] [Fintype E]
    {ν : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν) (hnil : ν [] [] = 1)
    (hlsc : LowerSemicomputable fun p : List A × List E => ν p.1 p.2) :
    ∃ M : ChronMachine A E, chronM M = ν := by
  obtain ⟨M, hM⟩ := exists_chronMachine_chronM_eq_of_ne_nil hν hlsc
  refine ⟨M, funext fun as => funext fun es => ?_⟩
  by_cases h : as = [] ∧ es = []
  · rcases h with ⟨rfl, rfl⟩
    rw [chronM_nil, hnil]
  · exact hM as es (not_and_or.1 h)

/-! ### Universal chronological machine `universalChronMachine` and `ξ^AI` -/

namespace UChron

section Defs

variable {A E : Type} [Primcodable A] [Primcodable E]

/-- Evaluate code `k` for `m` steps on `(q, as)`, decoding `Option (List E)`. -/
def cand (k m : ℕ) (q : List Bool) (as : List A) : Option (List E) :=
  (Code.evaln m (ofNat Code k) (encode (q, as))).bind (decode (α := List E))

/-- Find the first `m ∈ List.range (r.length + 1)` where `cand k m (r.take m.unpair.1) (as ++ [a])`
produces a valid one-step causal extension of `prev` (of length `as.length + 1`). -/
def stepPercept (k : ℕ) (r : List Bool) (as : List A) (a : A) (prev : List E) : List E :=
  if prev.length = as.length then
    match ((List.range (r.length + 1)).findSome? fun m =>
      match cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with
      | some y =>
        if y.length = as.length + 1 ∧ encode (y.take as.length) = encode prev then some y else none
      | none => none) with
    | some y => y
    | none => prev
  else prev

/-- Causal simulation of code `k` on post-header tape `r` along reversed actions. -/
def simRev (k : ℕ) (r : List Bool) : List A → List E
  | [] => []
  | a :: revAs => stepPercept k r revAs.reverse a (simRev k r revAs)

def sim (k : ℕ) (r : List Bool) (as : List A) : List E :=
  simRev k r as.reverse

/-- Universal chronological machine run: parse self-delimiting header `1^k 0` via `findIdx (!·)`,
then run `sim k` on the post-header tape `p.drop (k + 1)`. -/
def urun (p : List Bool) (as : List A) : List E :=
  let k := p.findIdx (!·)
  if k < p.length then sim k (p.drop (k + 1)) as else []

@[simp] theorem sim_nil (k : ℕ) (r : List Bool) : sim (A := A) (E := E) k r [] = [] := rfl

theorem sim_append_singleton (k : ℕ) (r : List Bool) (as : List A) (a : A) :
    sim (E := E) k r (as ++ [a]) = stepPercept k r as a (sim k r as) := by
  simp [sim, simRev]

omit [Primcodable E] in
private theorem findSome?_Valid {l : List ℕ} {f : ℕ → Option (List E)} {y : List E}
    (h : l.findSome? f = some y) : ∃ m ∈ l, f m = some y := by
  induction l with
  | nil => simp at h
  | cons m ms ih =>
    rw [List.findSome?_cons] at h
    rcases hm : f m with _ | z
    · rw [hm] at h
      obtain ⟨m', hm', hf⟩ := ih h
      exact ⟨m', List.mem_cons_of_mem _ hm', hf⟩
    · rw [hm, Option.some.injEq] at h
      exact ⟨m, List.mem_cons_self, hm.trans (congrArg some h)⟩

theorem stepPercept_len_le (k : ℕ) (r : List Bool) (as : List A) (a : A) {prev : List E}
    (hprev : prev.length ≤ as.length) :
    (stepPercept k r as a prev).length ≤ (as ++ [a]).length := by
  unfold stepPercept
  simp only [List.length_append, List.length_singleton]
  split_ifs with hp
  · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
    · dsimp only; omega
    · dsimp only
      obtain ⟨m, _, hm⟩ := findSome?_Valid hf
      rcases hcand : cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with _ | y'
      · simp [hcand] at hm
      · simp only [hcand] at hm
        split_ifs at hm with hy
        · simp only [Option.some.injEq] at hm
          subst hm
          exact hy.1.le
  · omega

theorem sim_len_le (k : ℕ) (r : List Bool) (as : List A) :
    (sim (E := E) k r as).length ≤ as.length := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [sim_append_singleton]
    exact stepPercept_len_le k r as a ih

theorem urun_len_le (p : List Bool) (as : List A) :
    (urun (E := E) p as).length ≤ as.length := by
  unfold urun
  dsimp only
  split_ifs
  · exact sim_len_le _ _ as
  · simp

theorem stepPercept_take (k : ℕ) (r : List Bool) (as : List A) (a : A) {prev : List E}
    (hprev : prev.length ≤ as.length) :
    (stepPercept k r as a prev).take as.length = prev := by
  unfold stepPercept
  split_ifs with hp
  · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
    · exact List.take_of_length_le hprev
    · obtain ⟨m, _, hm⟩ := findSome?_Valid hf
      rcases hcand : cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with _ | y'
      · simp [hcand] at hm
      · simp only [hcand] at hm
        split_ifs at hm with hy
        · simp only [Option.some.injEq] at hm
          subst hm
          exact encode_injective hy.2
  · exact List.take_of_length_le hprev

theorem urun_causal (p : List Bool) (as : List A) (a : A) :
    (urun (E := E) p (as ++ [a])).take as.length = urun p as := by
  unfold urun
  dsimp only
  split_ifs
  · rw [sim_append_singleton]
    exact stepPercept_take _ _ as a (sim_len_le _ _ as)
  · simp

private theorem findSome?_prefix_eq {α β : Type*} {l₁ l₂ : List α} (hl : l₁ <+: l₂)
    {f₁ f₂ : α → Option β} (hf : ∀ x ∈ l₁, f₁ x = f₂ x) {v : β}
    (hv : l₁.findSome? f₁ = some v) : l₂.findSome? f₂ = some v := by
  obtain ⟨tail, rfl⟩ := hl
  induction l₁ with
  | nil => simp at hv
  | cons a l₁ ih =>
    rw [List.cons_append, List.findSome?_cons]
    rw [List.findSome?_cons] at hv
    rw [← hf a List.mem_cons_self]
    rcases ha : f₁ a with _ | b
    · rw [ha] at hv
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hv
    · rw [ha] at hv
      exact hv

theorem sim_mono_tape (k : ℕ) {r₁ r₂ : List Bool} (hr : r₁ <+: r₂) (as : List A) :
    sim (E := E) k r₁ as <+: sim k r₂ as := by
  induction as using List.reverseRecOn with
  | nil => exact List.prefix_rfl
  | append_singleton as a ih =>
    rw [sim_append_singleton, sim_append_singleton]
    set prev₁ := sim (E := E) k r₁ as
    set prev₂ := sim (E := E) k r₂ as
    have hl₁ := sim_len_le (E := E) k r₁ as
    have hl₂ := sim_len_le (E := E) k r₂ as
    by_cases hp₁ : prev₁.length = as.length
    · have hpeq : prev₂ = prev₁ := (ih.eq_of_length_le (hl₂.trans_eq hp₁.symm)).symm
      rw [hpeq]
      unfold stepPercept
      rw [ite_eq_left hp₁, ite_eq_left hp₁]
      have hrlen : r₁.length ≤ r₂.length := hr.length_le
      have hrng : List.range (r₁.length + 1) <+: List.range (r₂.length + 1) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right hrlen 1)
        rw [hd]
        clear *-
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc, List.range_succ (n := r₁.length + 1 + d)]
          exact ihd.trans (List.prefix_append _ _)
      have hagree : ∀ m ∈ List.range (r₁.length + 1),
          r₁.take m.unpair.1 = r₂.take m.unpair.1 := by
        intro m hm
        rw [List.mem_range] at hm
        have hmu : m.unpair.1 ≤ r₁.length := (Nat.unpair_left_le m).trans (by omega)
        obtain ⟨t, rfl⟩ := hr
        rw [List.take_append_of_le_length hmu]
      rcases hf₁ : (List.range (r₁.length + 1)).findSome? _ with _ | y
      · dsimp only
        have htake2 := stepPercept_take k r₂ as a hl₁
        change (stepPercept k r₂ as a prev₁).take as.length = prev₁ at htake2
        have hpre := List.take_prefix as.length (stepPercept k r₂ as a prev₁)
        rw [htake2] at hpre
        unfold stepPercept at hpre
        rwa [ite_eq_left hp₁] at hpre
      · have hf₂ := findSome?_prefix_eq hrng (fun m hm => by rw [hagree m hm]) hf₁
        rw [hf₂]
    · have htake2 := stepPercept_take k r₂ as a hl₂
      change (stepPercept k r₂ as a prev₂).take as.length = prev₂ at htake2
      have hpre2 := List.take_prefix as.length (stepPercept k r₂ as a prev₂)
      rw [htake2] at hpre2
      have h1 : stepPercept k r₁ as a prev₁ = prev₁ := by
        unfold stepPercept; rw [ite_eq_right hp₁]
      rw [h1]
      exact ih.trans hpre2

theorem findIdx_not_header (k : ℕ) (r : List Bool) :
    (UMachine.header k ++ r).findIdx (!·) = k := by
  induction k with
  | zero => simp [UMachine.header, List.findIdx_cons]
  | succ k ih =>
    have hcons : UMachine.header (k + 1) ++ r = true :: (UMachine.header k ++ r) := by
      simp [UMachine.header, List.replicate_succ]
    rw [hcons, List.findIdx_cons]
    simp [ih]

theorem drop_header (k : ℕ) (r : List Bool) :
    (UMachine.header k ++ r).drop (k + 1) = r := by
  have hlen : (UMachine.header k).length = k + 1 := by simp [UMachine.header]
  rw [← hlen, List.drop_left]

theorem urun_header_append (k : ℕ) (r : List Bool) (as : List A) :
    urun (E := E) (UMachine.header k ++ r) as = sim k r as := by
  unfold urun
  have hf := findIdx_not_header k r
  have hlt : k < (UMachine.header k ++ r).length := by simp [UMachine.header]
  rw [hf, ite_eq_left hlt, drop_header]

theorem urun_mono_tape (p q : List Bool) (as : List A) (hpq : p <+: q) :
    urun (E := E) p as <+: urun q as := by
  unfold urun
  dsimp only
  split_ifs with hp hq
  · obtain ⟨t, rfl⟩ := hpq
    have hfk : (p ++ t).findIdx (!·) = p.findIdx (!·) := by
      rw [List.findIdx_append, ite_eq_left hp]
    rw [hfk]
    have hdrop : p.drop (p.findIdx (!·) + 1) <+: (p ++ t).drop (p.findIdx (!·) + 1) := by
      rw [List.drop_append_of_le_length hp]
      exact List.prefix_append _ _
    exact sim_mono_tape _ hdrop as
  · exfalso
    obtain ⟨t, rfl⟩ := hpq
    rw [List.findIdx_append, ite_eq_left hp] at hq
    exact hq (hp.trans_le (by simp))
  · exact List.nil_prefix
  · exact List.nil_prefix

theorem primrec_cand :
    Primrec fun x : ℕ × ℕ × List Bool × List A => cand (E := E) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold cand
  refine Primrec.option_bind
    (Code.primrec_evaln.comp
      ((Primrec.pair (Primrec.fst.comp Primrec.snd) ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.decode.comp Primrec.snd).to₂

theorem primrec_stepPercept :
    Primrec fun x : ℕ × List Bool × List A × A × List E =>
      stepPercept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  -- Express `findSome?` on `List.range N` via `List.foldl`:
  have hfs_eq : ∀ (N : ℕ) (f : ℕ → Option (List E)),
      (List.range N).findSome? f =
        (List.range N).foldl (fun acc m => match acc with | some y => some y | none => f m) none := by
    intro N f
    have : ∀ (l : List ℕ) (acc : Option (List E)),
        l.foldl (fun a m => match a with | some y => some y | none => f m) acc =
          match acc with | some y => some y | none => l.findSome? f := by
      intro l
      induction l with
      | nil => intro acc; cases acc <;> rfl
      | cons m l ih =>
        intro acc
        rw [List.foldl_cons, ih]
        cases acc
        · dsimp only
          rw [List.findSome?_cons]
          cases f m <;> rfl
        · rfl
    rw [this]
  let X := ℕ × List Bool × List A × A × List E
  let stepFn (x : X) (m : ℕ) : Option (List E) :=
    match cand (E := E) x.1 m (x.2.1.take m.unpair.1) (x.2.2.1 ++ [x.2.2.2.1]) with
    | some y =>
      if y.length = x.2.2.1.length + 1 ∧ encode (y.take x.2.2.1.length) = encode x.2.2.2.2
      then some y else none
    | none => none
  have hstepFn : Primrec fun xm : X × ℕ => stepFn xm.1 xm.2 := by
    have hcand : Primrec fun xm : X × ℕ =>
        cand (E := E) xm.1.1 xm.2 (xm.1.2.1.take xm.2.unpair.1)
          (xm.1.2.2.1 ++ [xm.1.2.2.2.1]) :=
      primrec_cand.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair Primrec.snd
          (Primrec.pair
            (Primrec.list_take.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.list_concat.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
                (Primrec.snd.comp Primrec.fst))))))))
    have hchk : Primrec₂ fun (xm : X × ℕ) (y : List E) =>
        if y.length = xm.1.2.2.1.length + 1 ∧
            encode (y.take xm.1.2.2.1.length) = encode xm.1.2.2.2.2
        then some y else none := by
      have hasL : Primrec fun p : (X × ℕ) × List E => p.1.1.2.2.1.length :=
        Primrec.list_length.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
            (Primrec.fst.comp Primrec.fst))))
      have hprev : Primrec fun p : (X × ℕ) × List E => p.1.1.2.2.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      exact (Primrec.ite
        ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.succ.comp hasL)).and
          (Primrec.eq.comp (Primrec.encode.comp (Primrec.list_take.comp hasL Primrec.snd))
            (Primrec.encode.comp hprev)))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
    exact (Primrec.option_casesOn hcand (Primrec.const none) hchk).of_eq fun ⟨x, m⟩ => by
      dsimp only [stepFn]
      rcases cand (E := E) x.1 m (x.2.1.take m.unpair.1) (x.2.2.1 ++ [x.2.2.2.1]) <;> rfl
  have hfold : Primrec fun x : X =>
      (List.range (x.2.1.length + 1)).foldl
        (fun acc m => match acc with | some y => some y | none => stepFn x m) none :=
    Primrec.list_foldl
      (f := fun x : X => List.range (x.2.1.length + 1))
      (g := fun _ => (none : Option (List E)))
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.const none)
      ((Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
        (hstepFn.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
        (Primrec.option_some.comp Primrec.snd).to₂).of_eq
        (g := fun p : X × Option (List E) × ℕ =>
          match p.2.1 with | some y => some y | none => stepFn p.1 p.2.2)
        fun ⟨x, acc, m⟩ => by dsimp only; cases acc <;> rfl).to₂
  have hprevX : Primrec fun x : X => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.ite
    (Primrec.eq.comp (Primrec.list_length.comp hprevX)
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.option_getD.comp hfold hprevX)
    hprevX).of_eq
    (g := fun x : X => stepPercept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun x => ?_
  unfold stepPercept
  rw [hfs_eq]
  split_ifs
  · rcases List.foldl _ none (List.range (x.2.1.length + 1)) <;> rfl
  · rfl

theorem primrec_urun : Primrec₂ (urun (A := A) (E := E)) := by
  -- Express `sim k r as` as a `List.foldl` over `List.range as.length`:
  have hsim_eq : ∀ (k : ℕ) (r : List Bool) (as : List A),
      sim (E := E) k r as =
        (List.range as.length).foldl
          (fun prev j =>
            match as[j]? with
            | some a => stepPercept k r (as.take j) a prev
            | none => prev) [] := by
    intro k r as
    have : ∀ m ≤ as.length,
        sim (E := E) k r (as.take m) =
          (List.range m).foldl
            (fun prev j =>
              match as[j]? with
              | some a => stepPercept k r (as.take j) a prev
              | none => prev) [] := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hlt : m < as.length := hm
        have htake : as.take (m + 1) = as.take m ++ [as[m]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
        rw [htake, sim_append_singleton, List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ← ihm hlt.le, List.getElem?_eq_getElem hlt]
    simpa [List.take_length] using this as.length le_rfl
  let S := ℕ × List Bool × List A
  have hsim_prim : Primrec fun s : S => sim (E := E) s.1 s.2.1 s.2.2 := by
    refine (Primrec.list_foldl
      (f := fun s : S => List.range s.2.2.length)
      (g := fun _ => ([] : List E))
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const [])
      ((Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)
        (primrec_stepPercept.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.pair
                (Primrec.list_take.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
                  (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
                (Primrec.pair Primrec.snd
                  (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))))).to₂).of_eq
        (g := fun p : S × List E × ℕ =>
          match p.1.2.2[p.2.2]? with
          | some a => stepPercept p.1.1 p.1.2.1 (p.1.2.2.take p.2.2) a p.2.1
          | none => p.2.1)
        fun ⟨s, prev, j⟩ => by dsimp only; rcases s.2.2[j]? <;> rfl).to₂).of_eq
      (g := fun s : S => sim (E := E) s.1 s.2.1 s.2.2)
      fun ⟨k, r, as⟩ => (hsim_eq k r as).symm
  have hk : Primrec fun pa : List Bool × List A => pa.1.findIdx (!·) :=
    Primrec.list_findIdx Primrec.fst (Primrec.not.comp Primrec.snd).to₂
  refine (Primrec.ite
    (Primrec.nat_lt.comp hk (Primrec.list_length.comp Primrec.fst))
    (hsim_prim.comp (Primrec.pair hk
      (Primrec.pair (Primrec.list_drop.comp (Primrec.succ.comp hk) Primrec.fst) Primrec.snd)))
    (Primrec.const [])).to₂

/-! #### Simulating an arbitrary `ChronMachine A E` -/

section Simulates

variable (M : ChronMachine A E)

def chronRunCode (n : ℕ) : ℕ :=
  let qa := (decode (α := List Bool × List A) n).getD ([], [])
  encode (M.run qa.1 qa.2)

theorem exists_chronCode : ∃ c : Code, ∀ n, Code.eval c n = Part.some (chronRunCode M n) := by
  have hcomp : Computable (chronRunCode M) :=
    Computable.encode.comp (M.comp.comp
      (Computable.fst.comp (Computable.option_getD Computable.decode (Computable.const ([], []))))
      (Computable.snd.comp (Computable.option_getD Computable.decode (Computable.const ([], [])))))
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hcomp.partrec)
  exact ⟨c, fun n => by rw [hc]; rfl⟩

variable {M} {c : Code} (hc : ∀ n, Code.eval c n = Part.some (chronRunCode M n))

include hc in
theorem cand_chron_sound {m : ℕ} {q : List Bool} {as : List A} {y : List E}
    (h : cand (E := E) (encode c) m q as = some y) : y = M.run q as := by
  unfold cand at h
  rw [ofNat_encode, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hy⟩ := h
  have := Code.evaln_sound hv
  rw [hc, Part.mem_some_iff, chronRunCode, encodek, Option.getD_some] at this
  subst this
  rw [encodek] at hy
  exact (Option.some_injective _ hy).symm

include hc in
theorem cand_chron_complete (q : List Bool) (as : List A) :
    ∃ s, ∀ m, s ≤ m → cand (E := E) (encode c) m q as = some (M.run q as) := by
  have hmem : encode (M.run q as) ∈ Code.eval c (encode (q, as)) := by
    rw [hc, Part.mem_some_iff, chronRunCode, encodek, Option.getD_some]
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  refine ⟨s, fun m hm => ?_⟩
  unfold cand
  rw [ofNat_encode, Option.mem_def.1 (Code.evaln_mono hm hs), Option.bind_some, encodek]

include hc in
theorem sim_prefix_chron (r : List Bool) (as : List A) :
    sim (E := E) (encode c) r as <+: M.run r as := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [sim_append_singleton]
    unfold stepPercept
    split_ifs with hp
    · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
      · exact ih.trans (M.causal r as a ▸ List.take_prefix _ _)
      · obtain ⟨m, hm_rng, hm⟩ := findSome?_Valid hf
        rw [List.mem_range] at hm_rng
        rcases hcand : cand (E := E) (encode c) m (r.take m.unpair.1) (as ++ [a]) with _ | y'
        · simp [hcand] at hm
        · simp only [hcand] at hm
          split_ifs at hm with hy
          simp only [Option.some.injEq] at hm
          subst hm
          rw [cand_chron_sound hc hcand]
          exact M.mono_tape _ _ _ (List.take_prefix _ _)
    · exact ih.trans (M.causal r as a ▸ List.take_prefix _ _)

include hc in
theorem sim_complete_chron (ω : Tape) {as : List A} {es : List E} (hlen : as.length = es.length)
    {n : ℕ} (hn : M.run (ω.take n) as = es) :
    ∃ m, sim (E := E) (encode c) (ω.take m) as = es := by
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes
    exact ⟨0, rfl⟩
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen₀ : as₀.length = es₀.length := by omega
    have hn₀ : M.run (ω.take n) as₀ = es₀ := by
      have := congrArg (List.take as₀.length) hn
      rwa [M.causal, hlen₀, List.take_left' rfl] at this
    obtain ⟨m₁, hm₁⟩ := ih hlen₀ hn₀
    set N := max n m₁
    have hMN : M.run (ω.take N) (as₀ ++ [a]) = es₀ ++ [e] :=
      M.run_eq_of_len_eq (ω.take_prefix_take (le_max_left n m₁)) hn (by simp [hlen₀])
    obtain ⟨s, hs⟩ := cand_chron_complete hc (ω.take N) (as₀ ++ [a])
    set m₀ := Nat.pair N s
    set m := max m₁ m₀
    refine ⟨m, ?_⟩
    have hsim₀ : sim (E := E) (encode c) (ω.take m) as₀ = es₀ := by
      have hpre := sim_mono_tape (E := E) (encode c) (ω.take_prefix_take (le_max_left m₁ m₀)) as₀
      rw [hm₁] at hpre
      exact (hpre.eq_of_length_le ((sim_len_le _ _ as₀).trans_eq hlen₀)).symm
    rw [sim_append_singleton, hsim₀]
    unfold stepPercept
    rw [ite_eq_left hlen₀.symm]
    -- Show `findSome?` succeeds at or before `m₀ ≤ m`:
    have hm₀_le : m₀ ≤ m := le_max_right m₁ m₀
    have hN_le : N ≤ m := (Nat.left_le_pair N s).trans hm₀_le
    have hs_le : s ≤ m₀ := Nat.right_le_pair N s
    have hcand₀ : cand (E := E) (encode c) m₀ ((ω.take m).take m₀.unpair.1) (as₀ ++ [a]) =
        some (es₀ ++ [e]) := by
      have hun : m₀.unpair.1 = N := congrArg Prod.fst (Nat.unpair_pair N s)
      rw [hun, Tape.take_take ω hN_le, hs m₀ hs_le, hMN]
    rcases hy : ((List.range ((ω.take m).length + 1)).findSome? fun k =>
        match cand (E := E) (encode c) k ((ω.take m).take k.unpair.1) (as₀ ++ [a]) with
        | some y =>
          if y.length = as₀.length + 1 ∧ encode (y.take as₀.length) = encode es₀ then some y
          else none
        | none => none) with _ | y
    · exfalso
      have hm_mem : m₀ ∈ List.range ((ω.take m).length + 1) := by
        rw [List.mem_range, Tape.length_take]; omega
      have hnone := List.findSome?_eq_none_iff.1 hy m₀ hm_mem
      rw [hcand₀] at hnone
      simp [hlen₀, List.take_left' rfl] at hnone
    · dsimp only
      obtain ⟨k, _, hk⟩ := findSome?_Valid hy
      rcases hck : cand (E := E) (encode c) k ((ω.take m).take k.unpair.1) (as₀ ++ [a]) with _ | y'
      · simp [hck] at hk
      · simp only [hck] at hk
        split_ifs at hk with hvalid
        simp only [Option.some.injEq] at hk
        subst hk
        have hMm : M.run (ω.take m) (as₀ ++ [a]) = es₀ ++ [e] :=
          M.run_eq_of_len_eq (ω.take_prefix_take hN_le) hMN (by simp [hlen₀])
        have hy_pre : y' <+: es₀ ++ [e] := by
          rw [← hMm, cand_chron_sound hc hck]
          exact M.mono_tape _ _ _ (List.take_prefix _ _)
        exact hy_pre.eq_of_length (by simp [hvalid.1, hlen₀])

end Simulates

end Defs

end UChron

/-- **The universal chronological monotone machine** `U^C` over alphabets `A` and `E`. -/
def universalChronMachine (A E : Type) [Primcodable A] [Primcodable E] : ChronMachine A E where
  run := UChron.urun
  len_le := UChron.urun_len_le
  mono_tape := UChron.urun_mono_tape
  causal := UChron.urun_causal
  comp := UChron.primrec_urun.to_comp

theorem universalChronMachine_simulates {A E : Type} [Primcodable A] [Primcodable E]
    (M : ChronMachine A E) :
    ∃ w : List Bool, ChronSimulates (universalChronMachine A E) M w := by
  obtain ⟨c, hc⟩ := UChron.exists_chronCode M
  refine ⟨UMachine.header (encode c), fun ω as es hlen => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpre : (Tape.prepend (UMachine.header (encode c)) ω).take n <+:
        (Tape.prepend (UMachine.header (encode c)) ω).take
          ((UMachine.header (encode c)).length + n) :=
      Tape.take_prefix_take _ (Nat.le_add_left _ _)
    have h1 := (universalChronMachine A E).run_eq_of_len_eq hpre hn hlen.symm
    change UChron.urun _ as = es at h1
    rw [Tape.take_prepend_add, UChron.urun_header_append] at h1
    have h2 : es <+: M.run (ω.take n) as := h1 ▸ UChron.sim_prefix_chron hc (ω.take n) as
    exact (h2.eq_of_length_le ((M.len_le _ _).trans_eq hlen)).symm
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := UChron.sim_complete_chron hc ω hlen hn
    refine ⟨(UMachine.header (encode c)).length + m, ?_⟩
    change UChron.urun _ as = es
    rw [Tape.take_prepend_add, UChron.urun_header_append]
    exact hm

/-- **Hutter's universal chronological semimeasure `ξ^AI`** (Wyeth–Hutter `2505.17882`, Def. 4):
`ξAI A E := chronM (universalChronMachine A E)`. -/
noncomputable def ξAI (A E : Type) [Primcodable A] [Primcodable E] :
    List A → List E → ℝ≥0∞ :=
  chronM (universalChronMachine A E)

@[simp] theorem ξAI_nil (A E : Type) [Primcodable A] [Primcodable E] : ξAI A E [] [] = 1 :=
  chronM_nil _

theorem isChronSemimeasure_ξAI (A E : Type) [Primcodable A] [Primcodable E] [Fintype E] :
    IsChronSemimeasure (ξAI A E) :=
  isChronSemimeasure_chronM _

theorem lowerSemicomputable_ξAI (A E : Type) [Primcodable A] [Primcodable E] :
    LowerSemicomputable (fun p : List A × List E => ξAI A E p.1 p.2) :=
  lowerSemicomputable_chronM _

theorem ξAI_dominates_chronMachine {A E : Type} [Primcodable A] [Primcodable E]
    (M : ChronMachine A E) : ChronDominates (ξAI A E) (chronM M) := by
  obtain ⟨w, hw⟩ := universalChronMachine_simulates M
  exact ⟨2⁻¹ ^ w.length, by simp, by simp, hw.dominates⟩

/-- **Universal dominance of `ξ^AI`**: `ξAI A E` multiplicatively dominates every lower
semicomputable chronological semimeasure `ν` over `(A, E)`. -/
theorem ξAI_dominates {A E : Type} [Primcodable A] [Primcodable E] [Fintype E]
    {ν : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν)
    (hlsc : LowerSemicomputable fun p : List A × List E => ν p.1 p.2) :
    ChronDominates (ξAI A E) ν := by
  obtain ⟨M, hM⟩ := exists_chronMachine_chronM_eq_of_ne_nil hν hlsc
  obtain ⟨w, hw⟩ := universalChronMachine_simulates M
  refine ⟨2⁻¹ ^ w.length, by simp, by simp, fun as es => ?_⟩
  by_cases h : as = [] ∧ es = []
  · rcases h with ⟨rfl, rfl⟩
    rw [ξAI_nil]
    exact mul_le_one' (pow_le_one₀ (by simp) (by simp)) hν.nil_le
  · rw [← hM as es (not_and_or.1 h)]
    exact hw.dominates as es

end ChronMachines

/-! ## 4. Bellman expectimax recursion and optimal finite-horizon policy `π*_ν` -/

section Bellman

variable {A E : Type} [Fintype A] [Fintype E]

/-- Recursive finite-horizon cumulative return from history `(as, es)` over `k` remaining steps
under environment `ν`, discount `γ : ℕ → ℝ`, step reward `r : List A → List E → ℝ`, and policy `π`. -/
noncomputable def policyValueFrom (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (π : List A → List E → ℝ≥0∞)
    (as : List A) (es : List E) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    ∑ a : A, ∑ e : E,
      ((π (as ++ [a]) es).toReal * γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
          (ν (as ++ [a]) (es ++ [e])).toReal +
        policyValueFrom ν γ r π (as ++ [a]) (es ++ [e]) k)

/-- Finite-horizon value `V^π_ν(m)` starting from the empty history. -/
noncomputable def policyValue (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (π : List A → List E → ℝ≥0∞) : ℝ :=
  policyValueFrom ν γ r π [] [] m

/-- Explicit flat trajectory sum (`2505.17882` eq. (5)):
`∑_{t=1}^m γ_t ∑_{æ_{1:t} ∈ (A × E)^t} r(æ_{1:t}) π(a_{1:t} ‖ e_{<t}) ν(e_{1:t} ‖ a_{1:t})`. -/
noncomputable def policyValueFlat (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (π : List A → List E → ℝ≥0∞) : ℝ :=
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq E := Classical.decEq E
  ∑ t ∈ Finset.Icc 1 m, γ t *
    ∑ h ∈ words (A × E) t,
      r (h.map Prod.fst) (h.map Prod.snd) *
        (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
        (ν (h.map Prod.fst) (h.map Prod.snd)).toReal

/-- Equivalence between the recursive value `policyValue` and Wyeth–Hutter's flat trajectory sum
`policyValueFlat` (eq. (5)) for every causal policy `π`. -/
theorem policyValue_eq_flat (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) {π : List A → List E → ℝ≥0∞} (hπ : IsPolicy π) :
    policyValue ν γ r m π = policyValueFlat ν γ r m π := by
  let : DecidableEq A := Classical.decEq A
  let : DecidableEq E := Classical.decEq E
  -- Prove the general suffix identity from `(as, es)` with `as.length = es.length`:
  suffices hgen : ∀ (k : ℕ) (as : List A) (es : List E), as.length = es.length →
      policyValueFrom ν γ r π as es k =
        ∑ d ∈ Finset.Icc 1 k, γ (as.length + d) *
          ∑ h ∈ words (A × E) d,
            r (as ++ h.map Prod.fst) (es ++ h.map Prod.snd) *
              (π (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal *
              (ν (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal by
    simpa [policyValue, policyValueFlat] using hgen m [] [] rfl
  intro k
  induction k with
  | zero => simp [policyValueFrom]
  | succ k ih =>
    intro as es hlen
    rw [policyValueFrom]
    simp only [Finset.sum_add_distrib]
    have hhead :
        ∑ x : A, ∑ x_1 : E,
          (π (as ++ [x]) es).toReal * γ (as.length + 1) * r (as ++ [x]) (es ++ [x_1]) *
            (ν (as ++ [x]) (es ++ [x_1])).toReal =
        γ (as.length + 1) *
          ∑ h ∈ words (A × E) 1,
            r (as ++ h.map Prod.fst) (es ++ h.map Prod.snd) *
              (π (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal *
              (ν (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal := by
      have hw1 : words (A × E) 1 = Finset.univ.map
          ⟨fun p : A × E => [p], fun ⦃p q⦄ h => by simpa using h⟩ := by
        ext l
        simp only [mem_words, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · intro hl
          rcases l with _ | ⟨p, _ | _⟩
          · simp at hl
          · exact ⟨p, rfl⟩
          · simp at hl
        · rintro ⟨p, rfl⟩; rfl
      rw [hw1, Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      change _ = γ (as.length + 1) *
        (r (as ++ [a]) (es ++ [e]) * (π (as ++ [a]) (es ++ [e])).toReal *
          (ν (as ++ [a]) (es ++ [e])).toReal)
      rw [hπ.percept_invariant as es hlen a e]
      ring
    have htail :
        ∑ a : A, ∑ e : E, policyValueFrom ν γ r π (as ++ [a]) (es ++ [e]) k =
        ∑ d ∈ Finset.Icc 1 k, γ (as.length + (d + 1)) *
          ∑ h ∈ words (A × E) (d + 1),
            r (as ++ h.map Prod.fst) (es ++ h.map Prod.snd) *
              (π (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal *
              (ν (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal := by
      simp only [fun a e => ih (as ++ [a]) (es ++ [e]) (by simp [hlen])]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hlen_a : ∀ a : A, (as ++ [a]).length + d = as.length + (d + 1) := fun _ => by simp; omega
      simp only [hlen_a, ← Finset.mul_sum]
      congr 1
      -- Bijection `(a, e, h') ∈ A × E × words d ↔ (a, e) :: h' ∈ words (d + 1)`:
      rw [← Fintype.sum_prod_type (f := fun p : A × E => ∑ h ∈ words (A × E) d,
          r ((as ++ [p.1]) ++ h.map Prod.fst) ((es ++ [p.2]) ++ h.map Prod.snd) *
            (π ((as ++ [p.1]) ++ h.map Prod.fst) ((es ++ [p.2]) ++ h.map Prod.snd)).toReal *
            (ν ((as ++ [p.1]) ++ h.map Prod.fst) ((es ++ [p.2]) ++ h.map Prod.snd)).toReal)]
      have hbij : ∑ p ∈ (Finset.univ : Finset (A × E)), ∑ h' ∈ words (A × E) d,
            r ((as ++ [p.1]) ++ h'.map Prod.fst) ((es ++ [p.2]) ++ h'.map Prod.snd) *
              (π ((as ++ [p.1]) ++ h'.map Prod.fst) ((es ++ [p.2]) ++ h'.map Prod.snd)).toReal *
              (ν ((as ++ [p.1]) ++ h'.map Prod.fst) ((es ++ [p.2]) ++ h'.map Prod.snd)).toReal =
          ∑ h ∈ words (A × E) (d + 1),
            r (as ++ h.map Prod.fst) (es ++ h.map Prod.snd) *
              (π (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal *
              (ν (as ++ h.map Prod.fst) (es ++ h.map Prod.snd)).toReal := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun s _ => s.1 :: s.2)
          (fun s hs => by
            rw [Finset.mem_sigma] at hs
            rw [mem_words, List.length_cons, mem_words.1 hs.2])
          (fun s₁ _ s₂ _ heq => by
            injection heq with h1 h2
            exact Sigma.ext h1 (heq_of_eq h2))
          (fun l hl => by
            rcases l with _ | ⟨p, tail⟩
            · simp [mem_words] at hl
            · refine ⟨⟨p, tail⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              rw [mem_words] at hl ⊢; simpa using hl)
          (fun s _ => by simp [List.append_assoc])
      exact hbij
    rw [hhead, htail]
    -- Combine `d = 1` with `d + 1` for `d ∈ Icc 1 k` to get `Icc 1 (k + 1)`:
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 ((Finset.Icc 1 k).map
        ⟨(· + 1), add_left_injective 1⟩) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · exact .inl rfl
        · exact .inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨d, hd, rfl⟩) <;> omega
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 k).map ⟨(· + 1), add_left_injective 1⟩ := by
      simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_map]
    rfl

/-- **Bellman expectimax value recursion** (`value ν γ r as es k`, Wyeth–Hutter eq. (6)):
unnormalised expectimax return over `k` remaining steps from history `(as, es)`. -/
noncomputable def value [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    Finset.univ.sup' Finset.univ_nonempty fun a =>
      ∑ e : E,
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
          value ν γ r (as ++ [a]) (es ++ [e]) k)

/-- Conditional Bellman value `V^*_ν(as, es, k) = value ν γ r as es k / ν(es ‖ as)` at histories of
positive `ν`-mass. -/
noncomputable def condValue [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) : ℝ :=
  value ν γ r as es k / (ν as es).toReal

/-- Conditional Bellman recursion: when `ν as es ≠ 0` (and `≠ ⊤`), `condValue` satisfies the
standard Bayesian Bellman equation weighted by `ν(as ++ [a], es ++ [e]) / ν(as, es)`. -/
theorem condValue_succ [Nonempty A] {ν : List A → List E → ℝ≥0∞}
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) {as : List A} {es : List E}
    (h0 : ν as es ≠ 0) (htop : ν as es ≠ ⊤) (k : ℕ) :
    condValue ν γ r as es (k + 1) =
      Finset.univ.sup' Finset.univ_nonempty fun a =>
        ∑ e : E,
          ((ν (as ++ [a]) (es ++ [e])).toReal / (ν as es).toReal *
              (γ (as.length + 1) * r (as ++ [a]) (es ++ [e])) +
            value ν γ r (as ++ [a]) (es ++ [e]) k / (ν as es).toReal) := by
  have hpos : 0 < (ν as es).toReal := ENNReal.toReal_pos h0 htop
  have hterm : ∀ a : A,
      (∑ e : E,
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
          value ν γ r (as ++ [a]) (es ++ [e]) k)) / (ν as es).toReal =
      ∑ e : E,
        ((ν (as ++ [a]) (es ++ [e])).toReal / (ν as es).toReal *
            (γ (as.length + 1) * r (as ++ [a]) (es ++ [e])) +
          value ν γ r (as ++ [a]) (es ++ [e]) k / (ν as es).toReal) := by
    intro a
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv]
    ring
  rw [condValue, value]
  apply le_antisymm
  · rw [div_le_iff₀ hpos]
    refine Finset.sup'_le _ _ fun a ha => ?_
    rw [← div_le_iff₀ hpos, hterm a]
    exact Finset.le_sup'
      (fun a' => ∑ e : E,
        ((ν (as ++ [a']) (es ++ [e])).toReal / (ν as es).toReal *
            (γ (as.length + 1) * r (as ++ [a']) (es ++ [e])) +
          value ν γ r (as ++ [a']) (es ++ [e]) k / (ν as es).toReal)) ha
  · refine Finset.sup'_le _ _ fun a ha => ?_
    rw [← hterm a]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup'
        (fun a' => ∑ e : E,
          (γ (as.length + 1) * r (as ++ [a']) (es ++ [e]) * (ν (as ++ [a']) (es ++ [e])).toReal +
            value ν γ r (as ++ [a']) (es ++ [e]) k)) ha)
      hpos.le

/-- Greedy action maximizing the `k`-step expectimax Q-value at `(as, es)`. -/
noncomputable def optActStep [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) : A :=
  Classical.choose <|
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a : A =>
      ∑ e : E,
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
          value ν γ r (as ++ [a]) (es ++ [e]) k)

theorem optActStep_spec [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) :
    (∑ e : E,
      (γ (as.length + 1) * r (as ++ [optActStep ν γ r as es k]) (es ++ [e]) *
          (ν (as ++ [optActStep ν γ r as es k]) (es ++ [e])).toReal +
        value ν γ r (as ++ [optActStep ν γ r as es k]) (es ++ [e]) k)) =
      value ν γ r as es (k + 1) := by
  have h := (Classical.choose_spec <|
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a : A =>
      ∑ e : E,
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
          value ν γ r (as ++ [a]) (es ++ [e]) k)).2
  simpa only [optActStep, value] using h.symm

/-- Horizon-`m` optimal action-selection rule `optAct ν γ r m`: at history `(as, es)` with
`as.length < m`, picks `optActStep ν γ r as es (m - (as.length + 1))`. -/
noncomputable def optAct [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (as : List A) (es : List E) : A :=
  if as.length < m then optActStep ν γ r as es (m - (as.length + 1)) else Classical.arbitrary A

/-- **Optimal finite-horizon deterministic policy `π*_ν`** (`optPolicy ν γ r m`, Wyeth–Hutter eq. (6)). -/
noncomputable def optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : List A → List E → ℝ≥0∞ :=
  letI : DecidableEq A := Classical.decEq A
  letI : Inhabited A := ⟨Classical.arbitrary A⟩
  detPolicy (optAct ν γ r m)

theorem isPolicyMeasure_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : IsPolicyMeasure (optPolicy ν γ r m) := by
  let : DecidableEq A := Classical.decEq A
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  exact isPolicyMeasure_detPolicy (optAct ν γ r m)

theorem isPolicy_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : IsPolicy (optPolicy ν γ r m) :=
  (isPolicyMeasure_optPolicy ν γ r m).isPolicy

theorem optPolicy_zero_or_one [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (as : List A) (es : List E) :
    optPolicy ν γ r m as es = 0 ∨ optPolicy ν γ r m as es = 1 := by
  let : DecidableEq A := Classical.decEq A
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  exact detPolicy_zero_or_one (optAct ν γ r m) as es

/-- On histories where a causal policy `π` has zero mass, `policyValueFrom` vanishes. -/
theorem policyValueFrom_eq_zero_of_policy_eq_zero {ν : List A → List E → ℝ≥0∞}
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) {π : List A → List E → ℝ≥0∞} (hπ : IsPolicy π) :
    ∀ (k : ℕ) {as : List A} {es : List E}, as.length = es.length → π as es = 0 →
      policyValueFrom ν γ r π as es k = 0
  | 0, _, _, _, _ => rfl
  | k + 1, as, es, hlen, h0 => by
    rw [policyValueFrom]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
    have ha0 : π (as ++ [a]) es = 0 :=
      le_antisymm ((hπ.append_action_le hlen a).trans h0.le) zero_le
    have hae0 : π (as ++ [a]) (es ++ [e]) = 0 := by
      rw [hπ.percept_invariant as es hlen a e, ha0]
    rw [ha0, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul, zero_add]
    exact policyValueFrom_eq_zero_of_policy_eq_zero γ r hπ k (by simp [hlen]) hae0

/-- **`optPolicy` achieves the Bellman expectimax value `value ν γ r [] [] m`.** -/
theorem policyValue_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) :
    policyValue ν γ r m (optPolicy ν γ r m) = value ν γ r [] [] m := by
  let : DecidableEq A := Classical.decEq A
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  suffices hgen : ∀ (k : ℕ) (as : List A) (es : List E),
      as.length = es.length → as.length + k = m →
      detPolicy (optAct ν γ r m) as es = 1 →
      policyValueFrom ν γ r (detPolicy (optAct ν γ r m)) as es k = value ν γ r as es k by
    exact hgen m [] [] rfl (Nat.zero_add m) (detPolicy_nil _)
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro as es hlen hsum h1
    rw [policyValueFrom]
    set astar := optAct ν γ r m as es
    have hastar_eq : astar = optActStep ν γ r as es k := by
      have hlt : as.length < m := by omega
      have hsub : m - (as.length + 1) = k := by omega
      simp [astar, optAct, hlt, hsub]
    have hother : ∀ a ∈ Finset.univ.erase astar,
        ∑ e : E,
          ((detPolicy (optAct ν γ r m) (as ++ [a]) es).toReal * γ (as.length + 1) *
              r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
            policyValueFrom ν γ r (detPolicy (optAct ν γ r m)) (as ++ [a]) (es ++ [e]) k) = 0 := by
      intro a ha
      have hne : a ≠ astar := Finset.ne_of_mem_erase ha
      have ha0 : detPolicy (optAct ν γ r m) (as ++ [a]) es = 0 := by
        rw [detPolicy_append_action _ hlen, ite_eq_right hne]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hae0 : detPolicy (optAct ν γ r m) (as ++ [a]) (es ++ [e]) = 0 := by
        rw [detPolicy_percept_invariant _ hlen, ha0]
      rw [ha0, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul, zero_add]
      exact policyValueFrom_eq_zero_of_policy_eq_zero γ r
        (isPolicyMeasure_detPolicy (optAct ν γ r m)).isPolicy k (by simp [hlen]) hae0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ astar),
      Finset.sum_eq_zero hother, add_zero]
    have ha1 : detPolicy (optAct ν γ r m) (as ++ [astar]) es = 1 := by
      rw [detPolicy_append_action _ hlen, ite_eq_left rfl, h1]
    have hstep :
        ∑ e : E,
          ((detPolicy (optAct ν γ r m) (as ++ [astar]) es).toReal * γ (as.length + 1) *
              r (as ++ [astar]) (es ++ [e]) * (ν (as ++ [astar]) (es ++ [e])).toReal +
            policyValueFrom ν γ r (detPolicy (optAct ν γ r m)) (as ++ [astar]) (es ++ [e]) k) =
        ∑ e : E,
          (γ (as.length + 1) * r (as ++ [optActStep ν γ r as es k]) (es ++ [e]) *
              (ν (as ++ [optActStep ν γ r as es k]) (es ++ [e])).toReal +
            value ν γ r (as ++ [optActStep ν γ r as es k]) (es ++ [e]) k) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hae1 : detPolicy (optAct ν γ r m) (as ++ [astar]) (es ++ [e]) = 1 := by
        rw [detPolicy_percept_invariant _ hlen, ha1]
      rw [ha1, ENNReal.toReal_one, one_mul,
        ih (as ++ [astar]) (es ++ [e]) (by simp [hlen]) (by simp; omega) hae1, hastar_eq]
    rw [hstep, optActStep_spec]

/-- **Bellman optimality over proper policy measures (`IsPolicyMeasure`)**: for arbitrary real
rewards `r` and discounts `γ` (positive, negative, or mixed), every proper policy measure `π` has
return at most `value ν γ r [] [] m = policyValue ν γ r m (optPolicy ν γ r m)`. -/
theorem policyValue_le_optPolicy_of_measure [Nonempty A] (ν : List A → List E → ℝ≥0∞)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (m : ℕ)
    {π : List A → List E → ℝ≥0∞} (hπ : IsPolicyMeasure π) :
    policyValue ν γ r m π ≤ policyValue ν γ r m (optPolicy ν γ r m) := by
  rw [policyValue_optPolicy, policyValue]
  suffices hgen : ∀ (k : ℕ) (as : List A) (es : List E), as.length = es.length →
      policyValueFrom ν γ r π as es k ≤ (π as es).toReal * value ν γ r as es k by
    simpa [hπ.nil] using hgen m [] [] rfl
  intro k
  induction k with
  | zero => intro _ _ _; simp [policyValueFrom, value]
  | succ k ih =>
    intro as es hlen
    rw [policyValueFrom]
    have hsum_toReal : ∑ a : A, (π (as ++ [a]) es).toReal = (π as es).toReal := by
      rw [← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
        hπ.action_additive as es hlen]
    calc
      ∑ a : A, ∑ e : E,
          ((π (as ++ [a]) es).toReal * γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
              (ν (as ++ [a]) (es ++ [e])).toReal +
            policyValueFrom ν γ r π (as ++ [a]) (es ++ [e]) k)
        ≤ ∑ a : A, ∑ e : E,
            ((π (as ++ [a]) es).toReal * γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
                (ν (as ++ [a]) (es ++ [e])).toReal +
              (π (as ++ [a]) es).toReal * value ν γ r (as ++ [a]) (es ++ [e]) k) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun e _ => ?_
          have hih := ih (as ++ [a]) (es ++ [e]) (by simp [hlen])
          rw [hπ.percept_invariant as es hlen a e] at hih
          linarith
      _ = ∑ a : A, (π (as ++ [a]) es).toReal *
            ∑ e : E,
              (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
                  (ν (as ++ [a]) (es ++ [e])).toReal +
                value ν γ r (as ++ [a]) (es ++ [e]) k) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ a : A, (π (as ++ [a]) es).toReal * value ν γ r as es (k + 1) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [value]
          exact Finset.le_sup'
            (fun a' => ∑ e : E,
              (γ (as.length + 1) * r (as ++ [a']) (es ++ [e]) *
                  (ν (as ++ [a']) (es ++ [e])).toReal +
                value ν γ r (as ++ [a']) (es ++ [e]) k))
            (Finset.mem_univ a)
      _ = (π as es).toReal * value ν γ r as es (k + 1) := by
          rw [← Finset.sum_mul, hsum_toReal]

theorem value_nonneg [Nonempty A] (ν : List A → List E → ℝ≥0∞)
    {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t) {r : List A → List E → ℝ} (hr : ∀ as es, 0 ≤ r as es) :
    ∀ (k : ℕ) (as : List A) (es : List E), 0 ≤ value ν γ r as es k
  | 0, _, _ => le_rfl
  | k + 1, as, es => by
    rw [value]
    obtain ⟨a₀⟩ := ‹Nonempty A›
    refine le_trans ?_ (Finset.le_sup'
      (fun a => ∑ e : E,
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) * (ν (as ++ [a]) (es ++ [e])).toReal +
          value ν γ r (as ++ [a]) (es ++ [e]) k))
      (Finset.mem_univ a₀))
    refine Finset.sum_nonneg fun e _ => add_nonneg ?_ (value_nonneg ν hγ hr k _ _)
    exact mul_nonneg (mul_nonneg (hγ _) (hr _ _)) ENNReal.toReal_nonneg

/-- **Bellman optimality over defective semimeasure policies (`IsPolicy`)** when rewards and
discounts are nonnegative (`0 ≤ γ t`, `0 ≤ r as es`): halting early never helps when returns are
nonnegative, so `optPolicy` maximizes `policyValue` over all `IsPolicy` (Wyeth–Hutter `2512.17086`). -/
theorem policyValue_le_optPolicy_of_nonneg [Nonempty A] (ν : List A → List E → ℝ≥0∞)
    {γ : ℕ → ℝ} (hγ : ∀ t, 0 ≤ γ t) {r : List A → List E → ℝ} (hr : ∀ as es, 0 ≤ r as es)
    (m : ℕ) {π : List A → List E → ℝ≥0∞} (hπ : IsPolicy π) :
    policyValue ν γ r m π ≤ policyValue ν γ r m (optPolicy ν γ r m) := by
  rw [policyValue_optPolicy, policyValue]
  suffices hgen : ∀ (k : ℕ) (as : List A) (es : List E), as.length = es.length →
      policyValueFrom ν γ r π as es k ≤ (π as es).toReal * value ν γ r as es k by
    have h0 := hgen m [] [] rfl
    have hle1 : (π [] []).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hπ.nil_le
    exact h0.trans (mul_le_of_le_one_left (value_nonneg ν hγ hr m [] []) hle1)
  intro k
  induction k with
  | zero => intro _ _ _; simp [policyValueFrom, value]
  | succ k ih =>
    intro as es hlen
    rw [policyValueFrom]
    have hsum_le : ∑ a : A, (π (as ++ [a]) es).toReal ≤ (π as es).toReal := by
      rw [← ENNReal.toReal_sum (fun a _ => hπ.append_action_ne_top hlen a)]
      exact ENNReal.toReal_mono (hπ.ne_top_of_length_eq hlen) (hπ.action_superadditive as es hlen)
    calc
      ∑ a : A, ∑ e : E,
          ((π (as ++ [a]) es).toReal * γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
              (ν (as ++ [a]) (es ++ [e])).toReal +
            policyValueFrom ν γ r π (as ++ [a]) (es ++ [e]) k)
        ≤ ∑ a : A, (π (as ++ [a]) es).toReal *
            ∑ e : E,
              (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) *
                  (ν (as ++ [a]) (es ++ [e])).toReal +
                value ν γ r (as ++ [a]) (es ++ [e]) k) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ => ?_
          have hih := ih (as ++ [a]) (es ++ [e]) (by simp [hlen])
          rw [hπ.percept_invariant as es hlen a e] at hih
          linarith
      _ ≤ ∑ a : A, (π (as ++ [a]) es).toReal * value ν γ r as es (k + 1) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [value]
          exact Finset.le_sup'
            (fun a' => ∑ e : E,
              (γ (as.length + 1) * r (as ++ [a']) (es ++ [e]) *
                  (ν (as ++ [a']) (es ++ [e])).toReal +
                value ν γ r (as ++ [a']) (es ++ [e]) k))
            (Finset.mem_univ a)
      _ = (∑ a : A, (π (as ++ [a]) es).toReal) * value ν γ r as es (k + 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (π as es).toReal * value ν γ r as es (k + 1) :=
          mul_le_mul_of_nonneg_right hsum_le (value_nonneg ν hγ hr (k + 1) as es)

/-- **Sharpness / Negative Test (`2512.17086` §§6–7)**: Without nonnegativity of rewards, a
defective semimeasure policy (`IsPolicy`) can strictly outperform every proper policy measure
(`IsPolicyMeasure`, including `optPolicy`): under constant reward `-1` in `echoEnv Bool` at horizon
`1`, the halting policy `π ≡ 0` gets `0` whereas every `IsPolicyMeasure` gets `-1`. -/
theorem defective_policy_beats_measure_of_neg_reward :
    ∃ (π_halt : List Bool → List Bool → ℝ≥0∞),
      IsPolicy π_halt ∧
      policyValue (echoEnv Bool) (fun _ => 1) (fun _ _ => -1) 1 π_halt = 0 ∧
      ∀ π : List Bool → List Bool → ℝ≥0∞, IsPolicyMeasure π →
        policyValue (echoEnv Bool) (fun _ => 1) (fun _ _ => -1) 1 π = -1 := by
  refine ⟨fun _ _ => 0, ⟨by simp, fun _ _ _ _ _ => rfl, fun _ _ _ => by simp⟩, ?_, ?_⟩
  · simp [policyValue, policyValueFrom]
  · intro π hπ
    have hsum : (π [false] []).toReal + (π [true] []).toReal = 1 := by
      have hadd := hπ.action_additive [] [] rfl
      rw [Fintype.sum_bool, List.nil_append, List.nil_append, hπ.nil] at hadd
      have hf : π [false] [] ≠ ⊤ := hπ.isPolicy.append_action_ne_top (as := []) (es := []) rfl false
      have ht : π [true] [] ≠ ⊤ := hπ.isPolicy.append_action_ne_top (as := []) (es := []) rfl true
      have := congrArg ENNReal.toReal hadd
      rwa [ENNReal.toReal_add ht hf, ENNReal.toReal_one, add_comm] at this
    simp only [policyValue, policyValueFrom, Fintype.sum_bool, List.nil_append,
      echoEnv, List.cons.injEq, and_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_one, ENNReal.toReal_zero]
    linarith

end Bellman

/-! ## 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness: `ξAI Bool Bool` dominates `echoEnv Bool` with a strictly positive finite
weight, while `echoEnv Bool` violates ordinary action-subadditivity (`∑_a μ_id [a] [a] = 2 > 1`),
and `optPolicy` on `echoEnv Bool` with reward `[[e = true]]` achieves exact value `1` at horizon `1`
whereas `uniformPolicy` achieves `1 / 2`. -/
theorem chron_agency_witness :
    IsChronSemimeasure (ξAI Bool Bool) ∧
    ChronDominates (ξAI Bool Bool) (echoEnv Bool) ∧
    echoEnv Bool [] [] < ∑ a : Bool, echoEnv Bool [a] [a] ∧
    env (dualSeq (echoEnv Bool) (uniformPolicy Bool Bool)) [true] [true] = 1 ∧
    policyValue (echoEnv Bool) (fun _ => 1) (fun _ es => if es = [true] then 1 else 0) 1
      (optPolicy (echoEnv Bool) (fun _ => 1) (fun _ es => if es = [true] then 1 else 0) 1) = 1 ∧
    policyValue (echoEnv Bool) (fun _ => 1) (fun _ es => if es = [true] then 1 else 0) 1
      (uniformPolicy Bool Bool) = 1 / 2 := by
  refine ⟨isChronSemimeasure_ξAI Bool Bool,
    ξAI_dominates isChronSemimeasure_echoEnv lowerSemicomputable_echoEnv,
    echoEnv_sum_actions_gt_one (by decide), ?_, ?_, ?_⟩
  · rw [env_dualSeq isChronSemimeasure_echoEnv (by simp [echoEnv])
      (isPolicyMeasure_uniformPolicy.isPolicy) rfl (uniformPolicy_ne_zero [true] [true])]
    simp [echoEnv]
  · rw [policyValue_optPolicy]
    simp only [value, Fintype.sum_bool, List.nil_append, echoEnv, List.cons.injEq, and_true,
      Bool.false_eq_true, ↓reduceIte]
    have hsup : (Finset.univ : Finset Bool).sup' Finset.univ_nonempty
        (fun a : Bool => if a = true then (1 : ℝ) else 0) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun a _ => ?_
        cases a <;> norm_num
      · exact Finset.le_sup' (f := fun a : Bool => if a = true then (1 : ℝ) else 0)
          (Finset.mem_univ true)
    rw [← hsup]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => ?_
    cases a <;> norm_num
  · simp only [policyValue, policyValueFrom, Fintype.sum_bool, List.nil_append,
      uniformPolicy, List.length_singleton, pow_one, Fintype.card_bool,
      echoEnv, List.cons.injEq, and_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toReal_one, ENNReal.toReal_zero]
    have hhalf : (((2 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv]; norm_num
    rw [hhalf]
    norm_num

end Witnesses

end SOA.Agency

#print axioms SOA.Agency.echoEnv_sum_actions_gt_one
#print axioms SOA.Agency.isSemimeasure_dual
#print axioms SOA.Agency.isMeasure_dual
#print axioms SOA.Agency.lowerSemicomputable_dual
#print axioms SOA.Agency.isSemimeasure_dualSeq
#print axioms SOA.Agency.isMeasure_dualSeq
#print axioms SOA.Agency.lowerSemicomputable_dualSeq
#print axioms SOA.Agency.isChronSemimeasure_env
#print axioms SOA.Agency.env_dualSeq
#print axioms SOA.Agency.exists_chronMachine_chronM_eq_of_ne_nil
#print axioms SOA.Agency.exists_chronMachine_chronM_eq
#print axioms SOA.Agency.ξAI_dominates
#print axioms SOA.Agency.policyValue_eq_flat
#print axioms SOA.Agency.policyValue_optPolicy
#print axioms SOA.Agency.policyValue_le_optPolicy_of_measure
#print axioms SOA.Agency.policyValue_le_optPolicy_of_nonneg
#print axioms SOA.Agency.defective_policy_beats_measure_of_neg_reward
#print axioms SOA.Agency.chron_agency_witness


