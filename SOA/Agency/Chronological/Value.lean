import SOA.Agency.Chronological.Universal

set_option autoImplicit false

/-!
# Bellman Expectimax Recursion and Optimal Finite-Horizon Policy `π*_ν`

Defines the finite-horizon cumulative return (`policyValueFrom`, `policyValue`, `policyValueFlat`),
Bellman expectimax recursion (`value`, `condValue`), optimal deterministic policy `optPolicy`,
Bellman optimality over proper policy measures (`policyValue_le_optPolicy_of_measure`) and under
nonnegative rewards (`policyValue_le_optPolicy_of_nonneg`), the negative-reward defective-policy
sharpness test (`defective_policy_beats_measure_of_neg_reward`), and concrete witnesses.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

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

@[simp] theorem policyValueFrom_zero (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (π : List A → List E → ℝ≥0∞)
    (as : List A) (es : List E) :
    policyValueFrom ν γ r π as es 0 = 0 := rfl

/-- Finite-horizon value `V^π_ν(m)` starting from the empty history. -/
noncomputable def policyValue (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (π : List A → List E → ℝ≥0∞) : ℝ :=
  policyValueFrom ν γ r π [] [] m

open Classical in
/-- Explicit flat trajectory sum (`2505.17882` eq. (5)):
`∑_{t=1}^m γ_t ∑_{æ_{1:t} ∈ (A × E)^t} r(æ_{1:t}) π(a_{1:t} ‖ e_{<t}) ν(e_{1:t} ‖ a_{1:t})`. -/
noncomputable def policyValueFlat (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (π : List A → List E → ℝ≥0∞) : ℝ :=
  ∑ t ∈ Finset.Icc 1 m, γ t *
    ∑ h ∈ words (A × E) t,
      r (h.map Prod.fst) (h.map Prod.snd) *
        (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
        (ν (h.map Prod.fst) (h.map Prod.snd)).toReal

open Classical in
/-- Equivalence between the recursive value `policyValue` and Wyeth–Hutter's flat trajectory sum
`policyValueFlat` (eq. (5)) for every causal policy `π`. -/
theorem policyValue_eq_flat (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) {π : List A → List E → ℝ≥0∞} (hπ : IsPolicy π) :
    policyValue ν γ r m π = policyValueFlat ν γ r m π := by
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
      rw [words_one, Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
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

@[simp] theorem value_zero [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) :
    value ν γ r as es 0 = 0 := rfl

/-- Conditional Bellman value `V^*_ν(as, es, k) = value ν γ r as es k / ν(es ‖ as)` at histories of
positive `ν`-mass. -/
noncomputable def condValue [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) : ℝ :=
  value ν γ r as es k / (ν as es).toReal

/-- A zero-mass history and all its extensions have zero unnormalised expectimax value. -/
theorem value_eq_zero_of_eq_zero [Nonempty A] {ν : List A → List E → ℝ≥0∞} (hν : IsChronSemimeasure ν)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (k : ℕ) {as : List A} {es : List E} (hz : ν as es = 0) :
    value ν γ r as es k = 0 := by
  induction k generalizing as es with
  | zero => rfl
  | succ k ih =>
    have hc a e : ν (as ++ [a]) (es ++ [e]) = 0 :=
      le_zero_iff.mp ((hν.append_singleton_le as es a e).trans_eq hz)
    simp [value, hc, fun a e => ih (hc a e)]

/-- Multiplying a conditional value by the history mass recovers its unnormalised value,
including at zero-mass histories. -/
theorem mass_mul_condValue [Nonempty A] {ν : List A → List E → ℝ≥0∞} (hν : IsChronSemimeasure ν)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) :
    (ν as es).toReal * condValue ν γ r as es k = value ν γ r as es k := by
  by_cases h : ν as es = 0
  · simp [h, value_eq_zero_of_eq_zero hν γ r k h]
  · exact mul_div_cancel₀ _ (ENNReal.toReal_pos h (hν.ne_top _ _)).ne'

/-- Conditional Bellman recursion under a chronological semimeasure. Each percept's conditional
probability weights both its immediate reward and its conditional continuation value. -/
theorem condValue_succ [Nonempty A] {ν : List A → List E → ℝ≥0∞} (hν : IsChronSemimeasure ν)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (as : List A) (es : List E) (k : ℕ) :
    condValue ν γ r as es (k + 1) = Finset.univ.sup' Finset.univ_nonempty fun a =>
      ∑ e : E, ((ν (as ++ [a]) (es ++ [e])).toReal / (ν as es).toReal) *
        (γ (as.length + 1) * r (as ++ [a]) (es ++ [e]) +
          condValue ν γ r (as ++ [a]) (es ++ [e]) k) := by
  rw [condValue, value, Finset.sup'_div₀ ENNReal.toReal_nonneg]
  congr 1
  funext a
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mass_mul_condValue hν γ r (as ++ [a]) (es ++ [e]) k]
  ring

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

open Classical in
/-- **Optimal finite-horizon deterministic policy `π*_ν`** (`optPolicy ν γ r m`, Wyeth–Hutter eq. (6)). -/
noncomputable def optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : List A → List E → ℝ≥0∞ :=
  letI : Inhabited A := ⟨Classical.arbitrary A⟩
  detPolicy (optAct ν γ r m)

open Classical in
@[simp] theorem optPolicy_nil [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) :
    optPolicy ν γ r m [] [] = 1 := by
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  exact detPolicy_nil (optAct ν γ r m)

open Classical in
private theorem optPolicy_append_action_aux [Nonempty A]
    (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ) (r : List A → List E → ℝ) (m : ℕ)
    {as : List A} {es : List E} (hlen : as.length = es.length) (a : A) :
    optPolicy ν γ r m (as ++ [a]) es =
      if a = optAct ν γ r m as es then optPolicy ν γ r m as es else 0 := by
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  exact detPolicy_append_action (optAct ν γ r m) hlen a

theorem optPolicy_append_action [Nonempty A] [DecidableEq A]
    (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ) (r : List A → List E → ℝ) (m : ℕ)
    {as : List A} {es : List E} (hlen : as.length = es.length) (a : A) :
    optPolicy ν γ r m (as ++ [a]) es =
      if a = optAct ν γ r m as es then optPolicy ν γ r m as es else 0 := by
  rw [optPolicy_append_action_aux ν γ r m hlen a]
  by_cases h : a = optAct ν γ r m as es <;> simp [h]

open Classical in
theorem isPolicyMeasure_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : IsPolicyMeasure (optPolicy ν γ r m) := by
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  exact isPolicyMeasure_detPolicy (optAct ν γ r m)

theorem isPolicy_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) : IsPolicy (optPolicy ν γ r m) :=
  (isPolicyMeasure_optPolicy ν γ r m).isPolicy

open Classical in
theorem optPolicy_zero_or_one [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) (as : List A) (es : List E) :
    optPolicy ν γ r m as es = 0 ∨ optPolicy ν γ r m as es = 1 := by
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

open Classical in
/-- **`optPolicy` achieves the Bellman expectimax value `value ν γ r [] [] m`.** -/
theorem policyValue_optPolicy [Nonempty A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ)
    (r : List A → List E → ℝ) (m : ℕ) :
    policyValue ν γ r m (optPolicy ν γ r m) = value ν γ r [] [] m := by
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

theorem policyValueFrom_eq_zero_of_env_eq_zero
    {ν : List A → List E → ℝ≥0∞} (hν : IsChronSemimeasure ν)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (π : List A → List E → ℝ≥0∞) :
    ∀ (k : ℕ) {as : List A} {es : List E}, ν as es = 0 →
      policyValueFrom ν γ r π as es k = 0
  | 0, _, _, _ => rfl
  | k + 1, as, es, h0 => by
    rw [policyValueFrom]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
    have hae0 : ν (as ++ [a]) (es ++ [e]) = 0 :=
      le_antisymm ((hν.append_singleton_le as es a e).trans h0.le) zero_le
    rw [hae0, ENNReal.toReal_zero, mul_zero, zero_add]
    exact policyValueFrom_eq_zero_of_env_eq_zero hν γ r π k hae0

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
