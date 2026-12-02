import SOA.Agency.Nash
import SOA.Agency.ReflectiveOracle
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Reflective Causal Decision Theory, Embedded Reflective Nash, and Grain of Truth

Formalizes classical Matching Pennies computable Grain-of-Truth obstructions, Fallenstein–Taylor
reflective causal decision theory and embedded mutually quined Nash equilibria, and
Leike–Taylor–Fallenstein's `n`-player reflective grain-of-truth priors with quantitative
Kalai–Lehrer regret bounds and almost-sure Blackwell–Dubins merging along play.

## References

* B. Fallenstein, J. Taylor, P. F. Christiano, *Reflective Oracles: A Foundation for Classical
  Game Theory*, arXiv:1508.04145 (2015).
* J. Leike, J. Taylor, B. Fallenstein, *A Formal Solution to the Grain of Truth Problem*, UAI 2016,
  arXiv:1609.05058 (2016).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-! ## 4. Reflective Causal Decision Theory, Nash Equilibria, and Grain of Truth -/

section ReflectiveGamesAndGrainOfTruth

/-! ### 4.1 Classical Matching Pennies & Computable Grain-of-Truth Obstructions -/

/-- Viewing an opponent's causal policy `π₂ : List A₂ → List A₁ → ℝ≥0∞` in a simultaneous-move
repeated game as a chronological environment for Player 1 (`List A₁ → List A₂ → ℝ≥0∞`). -/
def opponentAsEnv {A₁ A₂ : Type*} (π₂ : List A₂ → List A₁ → ℝ≥0∞)
    (as : List A₁) (es : List A₂) : ℝ≥0∞ :=
  if as.length = es.length then π₂ es as else 0

theorem isChronMeasure_opponentAsEnv {A₁ A₂ : Type*} [Fintype A₂]
    {π₂ : List A₂ → List A₁ → ℝ≥0∞} (hπ₂ : IsPolicyMeasure π₂) :
    IsChronMeasure (opponentAsEnv π₂) where
  nil := by simp [opponentAsEnv, hπ₂.nil]
  length_ne hlen := by simp [opponentAsEnv, hlen]
  chron_additive as es hlen a₁ := by
    have hstep : ∀ a₂ : A₂,
        opponentAsEnv π₂ (as ++ [a₁]) (es ++ [a₂]) = π₂ (es ++ [a₂]) as := by
      intro a₂
      have hlen' : (as ++ [a₁]).length = (es ++ [a₂]).length := by simp [hlen]
      simp only [opponentAsEnv, hlen', ↓reduceIte]
      exact hπ₂.percept_invariant es as hlen.symm a₂ a₁
    rw [Finset.sum_congr rfl fun e _ => hstep e, hπ₂.action_additive es as hlen.symm,
      opponentAsEnv, ite_eq_left hlen]

/-- Player 1's `[0, 1]`-normalized Matching Pennies payoff (`1` when matching, `0` when mismatching). -/
def mpPayoff₁ (a₁ a₂ : Bool) : ℝ :=
  if a₁ = a₂ then 1 else 0

/-- Player 2's `[0, 1]`-normalized Matching Pennies payoff (`1` when mismatching, `0` when matching). -/
def mpPayoff₂ (a₁ a₂ : Bool) : ℝ :=
  if a₁ = a₂ then 0 else 1

theorem mpPayoff_add_eq_one (a₁ a₂ : Bool) : mpPayoff₁ a₁ a₂ + mpPayoff₂ a₁ a₂ = 1 := by
  cases a₁ <;> cases a₂ <;> simp [mpPayoff₁, mpPayoff₂]

/-- **Pure-Strategy Matching Pennies Obstruction**: no deterministic pure action profile `(a₁, a₂)`
is a mutual best response in Matching Pennies. -/
theorem no_pure_matching_pennies_nash :
    ¬ ∃ a₁ a₂ : Bool,
      (∀ a₁' : Bool, mpPayoff₁ a₁' a₂ ≤ mpPayoff₁ a₁ a₂) ∧
      (∀ a₂' : Bool, mpPayoff₂ a₁ a₂' ≤ mpPayoff₂ a₁ a₂) := by
  rintro ⟨a₁, a₂, h₁, h₂⟩
  cases a₁ <;> cases a₂
  · have := h₂ true; simp [mpPayoff₂] at this; linarith
  · have := h₁ true; simp [mpPayoff₁] at this; linarith
  · have := h₁ false; simp [mpPayoff₁] at this; linarith
  · have := h₂ false; simp [mpPayoff₂] at this; linarith

/-- **Unique Mixed Nash Equilibrium of Matching Pennies**: for `(p, q) ∈ [0, 1]^2` (probabilities
of playing `true`), `(p, q)` is a mixed Nash equilibrium if and only if `p = 1 / 2 ∧ q = 1 / 2`. -/
theorem matching_pennies_mixed_nash_iff {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ p' ∈ Set.Icc (0 : ℝ) 1,
        p' * q + (1 - p') * (1 - q) ≤ p * q + (1 - p) * (1 - q)) ∧
      (∀ q' ∈ Set.Icc (0 : ℝ) 1,
        p * (1 - q') + (1 - p) * q' ≤ p * (1 - q) + (1 - p) * q)) ↔
      p = 1 / 2 ∧ q = 1 / 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h1_one := h₁ 1 ⟨zero_le_one, le_rfl⟩
    have h1_zero := h₁ 0 ⟨le_rfl, zero_le_one⟩
    have h2_one := h₂ 1 ⟨zero_le_one, le_rfl⟩
    have h2_zero := h₂ 0 ⟨le_rfl, zero_le_one⟩
    -- If `q > 1/2`, `p = 1` uniquely maximizes Player 1's payoff, which contradicts Player 2's
    -- optimality; symmetrically for `q < 1/2`:
    have hq_half : q = 1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp0 : p = 0 := by nlinarith [hp.1]
        nlinarith [hq.2]
      · have hp1 : p = 1 := by nlinarith [hp.2]
        nlinarith [hq.1]
    have hp_half : p = 1 / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hq1 : q = 1 := by nlinarith [hq.2]
        linarith
      · have hq0 : q = 0 := by nlinarith [hq.1]
        linarith
    exact ⟨hp_half, hq_half⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun p' _ => by ring_nf; linarith, fun q' _ => by ring_nf; linarith⟩

/-- **Computable Best-Response Diagonalization (`1508.04145` §1)**: for any total computable
Player-2 responder `br₂ : Code → Bool` that inspects Player 1's source code `c₁ : Code`, Kleene's
Second Recursion Theorem produces a halting deterministic Player-1 machine `c₁` that simulates
`br₂ c₁` and plays the matching action, forcing `br₂ c₁` to suffer strict regret (`0 < 1`). -/
theorem no_computable_matching_pennies_best_responder {br₂ : Code → Bool}
    (hbr₂ : Computable br₂) :
    ∃ (c₁ : Code) (a₁ : Bool),
      Code.eval c₁ 0 = Part.some (encode a₁) ∧
      mpPayoff₂ a₁ (br₂ c₁) < mpPayoff₂ a₁ (!(br₂ c₁)) := by
  have hstep : Computable₂ fun (c₁ : Code) (_ : ℕ) => encode (br₂ c₁) := by
    computable_tac
  obtain ⟨c₁, hc₁⟩ := Code.fixed_point₂ hstep.partrec₂
  refine ⟨c₁, br₂ c₁, by simpa using congrFun hc₁ 0, ?_⟩
  cases br₂ c₁ <;> simp [mpPayoff₂]

/-- **Symmetric Computable Grain-of-Truth Impossibility (`1609.05058` §1)**: there is no pair of
computable predictors `(pred₁, pred₂ : Code → Bool)` and halting deterministic machines `(c₁, c₂)`
that accurately predict each other and play best responses in Matching Pennies. -/
theorem no_computable_symmetric_grain_of_truth :
    ¬ ∃ (pred₁ pred₂ : Code → Bool) (c₁ c₂ : Code) (a₁ a₂ : Bool),
      Code.eval c₁ 0 = Part.some (encode a₁) ∧
      Code.eval c₂ 0 = Part.some (encode a₂) ∧
      pred₁ c₁ = a₁ ∧ pred₂ c₂ = a₂ ∧
      (∀ a₁' : Bool, mpPayoff₁ a₁' (pred₂ c₂) ≤ mpPayoff₁ a₁ (pred₂ c₂)) ∧
      (∀ a₂' : Bool, mpPayoff₂ (pred₁ c₁) a₂' ≤ mpPayoff₂ (pred₁ c₁) a₂) := by
  rintro ⟨_, _, _, _, _, _, _, _, rfl, rfl, h₁, h₂⟩
  exact no_pure_matching_pennies_nash ⟨_, _, h₁, h₂⟩

private theorem policyValueFrom_eq_zero_of_env_eq_zero {A E : Type} [Fintype A] [Fintype E]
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

/-- Deterministic trajectory cumulative return from `(as₁, as₂)` over `k` rounds when Player 1 uses
`act₁` and Player 2 uses `act₂`. -/
def detGameReturn {A₁ A₂ : Type} (γ : ℕ → ℝ) (r : List A₁ → List A₂ → ℝ)
    (act₁ : List A₁ → List A₂ → A₁) (act₂ : List A₂ → List A₁ → A₂) :
    List A₁ → List A₂ → ℕ → ℝ
  | _, _, 0 => 0
  | as₁, as₂, k + 1 =>
    let a₁ := act₁ as₁ as₂
    let a₂ := act₂ as₂ as₁
    γ (as₁.length + 1) * r (as₁ ++ [a₁]) (as₂ ++ [a₂]) +
      detGameReturn γ r act₁ act₂ (as₁ ++ [a₁]) (as₂ ++ [a₂]) k

private theorem policyValueFrom_detPolicy_opponentAsEnv {A₁ A₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Inhabited A₁]
    [Fintype A₂] [DecidableEq A₂] [Inhabited A₂]
    (γ : ℕ → ℝ) (r : List A₁ → List A₂ → ℝ)
    (act₁ : List A₁ → List A₂ → A₁) (act₂ : List A₂ → List A₁ → A₂) :
    ∀ (k : ℕ) (as₁ : List A₁) (as₂ : List A₂),
      as₁.length = as₂.length →
      detPolicy act₁ as₁ as₂ = 1 →
      detPolicy act₂ as₂ as₁ = 1 →
      policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁) as₁ as₂ k =
        detGameReturn γ r act₁ act₂ as₁ as₂ k
  | 0, _, _, _, _, _ => rfl
  | k + 1, as₁, as₂, hlen, h1, h2 => by
    rw [policyValueFrom]
    set a₁₀ := act₁ as₁ as₂
    set a₂₀ := act₂ as₂ as₁
    have hπ₁ : IsPolicy (detPolicy act₁) := (isPolicyMeasure_detPolicy act₁).isPolicy
    have hν₂ : IsChronSemimeasure (opponentAsEnv (detPolicy act₂)) :=
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_detPolicy act₂)).isChronSemimeasure
    have hother₁ : ∀ a₁ ∈ Finset.univ.erase a₁₀,
        ∑ a₂ : A₂,
          ((detPolicy act₁ (as₁ ++ [a₁]) as₂).toReal * γ (as₁.length + 1) *
              r (as₁ ++ [a₁]) (as₂ ++ [a₂]) *
              (opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁]) (as₂ ++ [a₂])).toReal +
            policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁)
              (as₁ ++ [a₁]) (as₂ ++ [a₂]) k) = 0 := by
      intro a₁ ha₁
      have hne : a₁ ≠ a₁₀ := Finset.ne_of_mem_erase ha₁
      have ha0 : detPolicy act₁ (as₁ ++ [a₁]) as₂ = 0 := by
        rw [detPolicy_append_action _ hlen, ite_eq_right hne]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      have hae0 : detPolicy act₁ (as₁ ++ [a₁]) (as₂ ++ [a₂]) = 0 := by
        rw [detPolicy_percept_invariant _ hlen, ha0]
      rw [ha0, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul, zero_add]
      exact policyValueFrom_eq_zero_of_policy_eq_zero γ r hπ₁ k (by simp [hlen]) hae0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁₀),
      Finset.sum_eq_zero hother₁, add_zero]
    have hother₂ : ∀ a₂ ∈ Finset.univ.erase a₂₀,
        ((detPolicy act₁ (as₁ ++ [a₁₀]) as₂).toReal * γ (as₁.length + 1) *
            r (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) *
            (opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂])).toReal +
          policyValueFrom (opponentAsEnv (detPolicy act₂)) γ r (detPolicy act₁)
            (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) k) = 0 := by
      intro a₂ ha₂
      have hne : a₂ ≠ a₂₀ := Finset.ne_of_mem_erase ha₂
      have he0 : opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂]) = 0 := by
        have hlen' : (as₁ ++ [a₁₀]).length = (as₂ ++ [a₂]).length := by simp [hlen]
        simp only [opponentAsEnv, hlen', ↓reduceIte]
        rw [detPolicy_percept_invariant act₂ hlen.symm,
          detPolicy_append_action act₂ hlen.symm, ite_eq_right hne]
      rw [he0, ENNReal.toReal_zero, mul_zero, zero_add]
      exact policyValueFrom_eq_zero_of_env_eq_zero hν₂ γ r _ k he0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₂₀),
      Finset.sum_eq_zero hother₂, add_zero]
    have ha1_next : detPolicy act₁ (as₁ ++ [a₁₀]) as₂ = 1 := by
      rw [detPolicy_append_action _ hlen, ite_eq_left rfl, h1]
    have ha1_inv : detPolicy act₁ (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) = 1 := by
      rw [detPolicy_percept_invariant _ hlen, ha1_next]
    have ha2_next : detPolicy act₂ (as₂ ++ [a₂₀]) as₁ = 1 := by
      rw [detPolicy_append_action _ hlen.symm, ite_eq_left rfl, h2]
    have ha2_inv : detPolicy act₂ (as₂ ++ [a₂₀]) (as₁ ++ [a₁₀]) = 1 := by
      rw [detPolicy_percept_invariant _ hlen.symm, ha2_next]
    have henv1 : opponentAsEnv (detPolicy act₂) (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) = 1 := by
      have hlen' : (as₁ ++ [a₁₀]).length = (as₂ ++ [a₂₀]).length := by simp [hlen]
      simp [opponentAsEnv, hlen', ha2_inv]
    rw [ha1_next, henv1, ENNReal.toReal_one, one_mul, mul_one,
      policyValueFrom_detPolicy_opponentAsEnv γ r act₁ act₂ k
        (as₁ ++ [a₁₀]) (as₂ ++ [a₂₀]) (by simp [hlen]) ha1_inv ha2_inv]
    rfl

/-- Step reward for Player 1 in repeated Matching Pennies. -/
def mpStepReward₁ (as₁ es₁ : List Bool) : ℝ :=
  match as₁.getLast?, es₁.getLast? with
  | some a₁, some a₂ => mpPayoff₁ a₁ a₂
  | _, _ => 0

/-- Step reward for Player 2 in repeated Matching Pennies (where `as₂` are Player 2's actions and
`es₂` are Player 1's observed actions). -/
def mpStepReward₂ (as₂ es₂ : List Bool) : ℝ :=
  match as₂.getLast?, es₂.getLast? with
  | some a₂, some a₁ => mpPayoff₂ a₁ a₂
  | _, _ => 0

/-- **Repeated Deterministic Matching Pennies Impossibility**: for any horizon `T ≥ 1` and discount
`γ` with `0 < γ 1` and `∀ t, 0 ≤ γ t`, no pair `(act₁, act₂)` of deterministic causal policies can
simultaneously achieve Bellman-optimal `policyValue` against each other's induced chronological
environment. -/
theorem no_deterministic_repeated_matching_pennies_equilibrium
    {T : ℕ} (hT : 1 ≤ T) {γ : ℕ → ℝ} (hγ1 : 0 < γ 1) (hγ_nn : ∀ t, 0 ≤ γ t)
    (act₁ act₂ : List Bool → List Bool → Bool) :
    ¬ (policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) =
        policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
          (optPolicy (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T) ∧
      policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) =
        policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
          (optPolicy (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T)) := by
  rintro ⟨hopt₁, hopt₂⟩
  have hsum_play : ∀ (k : ℕ) (as₁ as₂ : List Bool), as₁.length = as₂.length →
      detGameReturn γ mpStepReward₁ act₁ act₂ as₁ as₂ k +
        detGameReturn γ mpStepReward₂ act₂ act₁ as₂ as₁ k =
      ∑ d ∈ Finset.range k, γ (as₁.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₁ as₂ hlen
      simp only [detGameReturn, mpStepReward₁, mpStepReward₂, List.getLast?_concat]
      have hih := ih (as₁ ++ [act₁ as₁ as₂]) (as₂ ++ [act₂ as₂ as₁]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₁ ++ [act₁ as₁ as₂]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₁.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hmp := mpPayoff_add_eq_one (act₁ as₁ as₂) (act₂ as₂ as₁)
      have hmul : γ (as₁.length + 1) * mpPayoff₁ (act₁ as₁ as₂) (act₂ as₂ as₁) +
          γ (as₁.length + 1) * mpPayoff₂ (act₁ as₁ as₂) (act₂ as₂ as₁) = γ (as₁.length + 1) := by
        rw [← mul_add, hmp, mul_one]
      have hlen2 : as₂.length = as₁.length := hlen.symm
      rw [hlen2]
      linarith
  have hexploit₁ : ∀ (k : ℕ) (as₁ as₂ : List Bool), as₁.length = as₂.length →
      detGameReturn γ mpStepReward₁ (fun x y => act₂ y x) act₂ as₁ as₂ k =
      ∑ d ∈ Finset.range k, γ (as₁.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₁ as₂ hlen
      simp only [detGameReturn, mpStepReward₁, List.getLast?_concat, mpPayoff₁, ↓reduceIte,
        mul_one]
      have hih := ih (as₁ ++ [act₂ as₂ as₁]) (as₂ ++ [act₂ as₂ as₁]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₁ ++ [act₂ as₂ as₁]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₁.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      linarith
  have hexploit₂ : ∀ (k : ℕ) (as₂ as₁ : List Bool), as₂.length = as₁.length →
      detGameReturn γ mpStepReward₂ (fun x y => !(act₁ y x)) act₁ as₂ as₁ k =
      ∑ d ∈ Finset.range k, γ (as₂.length + d + 1) := by
    intro k
    induction k with
    | zero => simp [detGameReturn]
    | succ k ih =>
      intro as₂ as₁ hlen
      have hmp : mpPayoff₂ (act₁ as₁ as₂) (!(act₁ as₁ as₂)) = 1 := by
        cases act₁ as₁ as₂ <;> simp [mpPayoff₂]
      simp only [detGameReturn, mpStepReward₂, List.getLast?_concat, hmp, mul_one]
      have hih := ih (as₂ ++ [!(act₁ as₁ as₂)]) (as₁ ++ [act₁ as₁ as₂]) (by simp [hlen])
      have hshift : ∑ d ∈ Finset.range k, γ ((as₂ ++ [!(act₁ as₁ as₂)]).length + d + 1) =
          ∑ d ∈ Finset.range k, γ (as₂.length + (d + 1) + 1) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 1; simp only [List.length_append, List.length_singleton]; omega
      rw [hshift] at hih
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      linarith
  set S := ∑ d ∈ Finset.range T, γ (d + 1)
  have hS_pos : 0 < S := by
    have h0_mem : (0 : ℕ) ∈ Finset.range T := Finset.mem_range.2 hT
    have hle := Finset.single_le_sum (f := fun d => γ (d + 1)) (fun d _ => hγ_nn (d + 1)) h0_mem
    linarith
  have hv₁ : policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) =
      detGameReturn γ mpStepReward₁ act₁ act₂ [] [] T :=
    policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₁ act₁ act₂ T [] [] rfl
      (detPolicy_nil _) (detPolicy_nil _)
  have hv₂ : policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) =
      detGameReturn γ mpStepReward₂ act₂ act₁ [] [] T :=
    policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₂ act₂ act₁ T [] [] rfl
      (detPolicy_nil _) (detPolicy_nil _)
  have hsum_eq : policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T (detPolicy act₁) +
      policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T (detPolicy act₂) = S := by
    rw [hv₁, hv₂]
    simpa [S] using hsum_play T [] [] rfl
  have hge₁ : S ≤ policyValue (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
      (optPolicy (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T) := by
    have hle := policyValue_le_optPolicy_of_measure (opponentAsEnv (detPolicy act₂)) γ mpStepReward₁ T
      (isPolicyMeasure_detPolicy (fun x y => act₂ y x))
    have heq := policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₁
      (fun x y => act₂ y x) act₂ T [] [] rfl (detPolicy_nil _) (detPolicy_nil _)
    change policyValue _ _ _ _ _ = _ at heq
    rw [heq] at hle
    simpa [S] using (hexploit₁ T [] [] rfl).symm.le.trans hle
  have hge₂ : S ≤ policyValue (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
      (optPolicy (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T) := by
    have hle := policyValue_le_optPolicy_of_measure (opponentAsEnv (detPolicy act₁)) γ mpStepReward₂ T
      (isPolicyMeasure_detPolicy (fun x y => !(act₁ y x)))
    have heq := policyValueFrom_detPolicy_opponentAsEnv γ mpStepReward₂
      (fun x y => !(act₁ y x)) act₁ T [] [] rfl (detPolicy_nil _) (detPolicy_nil _)
    change policyValue _ _ _ _ _ = _ at heq
    rw [heq] at hle
    simpa [S] using (hexploit₂ T [] [] rfl).symm.le.trans hle
  linarith


/-! ### 4.2 Fallenstein–Taylor Reflective CDT & Embedded Reflective Nash (`1508.04145` §§3–4) -/

/-- Exact rational coin threshold `(threshVal r₁ - threshVal r₀ + 1) / 2` for `r₁, r₀ : RatThresh`
in `[0, 1]` (`1508.04145` §§3–4). -/
def payoffDiffThresh (r₁ r₀ : RatThresh) : RatThresh :=
  let d₁ := r₁.2 + 1
  let d₀ := r₀.2 + 1
  (r₁.1 * d₀ + d₁ * (d₀ - r₀.1), 2 * d₁ * d₀ - 1)

theorem threshVal_payoffDiffThresh {r₁ r₀ : RatThresh}
    (hr₁ : r₁.1 ≤ r₁.2 + 1) (hr₀ : r₀.1 ≤ r₀.2 + 1) :
    threshVal (payoffDiffThresh r₁ r₀) = (threshVal r₁ - threshVal r₀ + 1) / 2 ∧
    threshVal (payoffDiffThresh r₁ r₀) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd₁ : 0 < r₁.2 + 1 := Nat.succ_pos _
  have hd₀ : 0 < r₀.2 + 1 := Nat.succ_pos _
  have hden_nat : 2 * (r₁.2 + 1) * (r₀.2 + 1) - 1 + 1 = 2 * (r₁.2 + 1) * (r₀.2 + 1) := by
    have : 1 ≤ 2 * (r₁.2 + 1) * (r₀.2 + 1) := by nlinarith
    omega
  have hden_real : ((2 * (r₁.2 + 1) * (r₀.2 + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((r₁.2 : ℝ) + 1) * ((r₀.2 : ℝ) + 1) := by
    exact_mod_cast hden_nat
  have heq : threshVal (payoffDiffThresh r₁ r₀) = (threshVal r₁ - threshVal r₀ + 1) / 2 := by
    unfold payoffDiffThresh threshVal
    dsimp only
    rw [hden_real]
    push_cast [Nat.cast_sub hr₀]
    have h1 : ((r₁.2 : ℝ) + 1) ≠ 0 := by positivity
    have h0 : ((r₀.2 : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have ht₁_nn : 0 ≤ threshVal r₁ := by unfold threshVal; positivity
  have ht₁_le : threshVal r₁ ≤ 1 := by
    unfold threshVal
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hr₁)
  have ht₀_nn : 0 ≤ threshVal r₀ := by unfold threshVal; positivity
  have ht₀_le : threshVal r₀ ≤ 1 := by
    unfold threshVal
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hr₀)
  exact ⟨heq, by rw [heq]; exact ⟨by linarith, by linarith⟩⟩

/-- **Reflective Causal Decision Theory Optimality (`1508.04145` Theorem 3.1)**:
Suppose a binary-action agent evaluates causal outcomes via two halting oracle machines `W₁, W₀`
(representing expected utilities `P(W₁^O(0) = 1), P(W₀^O(0) = 1) ∈ [0, 1]` of actions `true` and
`false`), constructs an evaluator `E` with `acceptProb E 0 O = (P(W₁^O = 1) - P(W₀^O = 1) + 1) / 2`
and `acceptProb E 0 O + rejectProb E 0 O = 1`, and chooses `true` with probability
`p = O (E, 0, halfThresh)`. Under any oracle reflective on `{(E, 0, halfThresh)}`, `p` maximizes
causal expected utility `q * u₁ + (1 - q) * u₀` over all `q ∈ [0, 1]`. -/
theorem reflective_cdt_optimal {E : Code} {O : Query → ℝ} {u₁ u₀ : ℝ}
    (hO : IsReflectiveOracleOn {(E, 0, halfThresh)} O)
    (hacc : acceptProb E 0 O = (u₁ - u₀ + 1) / 2)
    (hhalts : acceptProb E 0 O + rejectProb E 0 O = 1) :
    let p := O (E, 0, halfThresh)
    p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, q * u₁ + (1 - q) * u₀ ≤ p * u₁ + (1 - p) * u₀ := by
  intro p
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc (E, 0, halfThresh)
  refine ⟨hp, fun q hq => ?_⟩
  rcases lt_trichotomy u₁ u₀ with hlt | heq | hgt
  · have hrej : 1 - threshVal halfThresh < rejectProb E 0 O := by
      rw [threshVal_halfThresh]
      linarith
    have hp0 : p = 0 := hO.lt_imp_zero (Set.mem_singleton _) hrej
    rw [hp0]
    nlinarith [hq.1]
  · rw [heq]
    ring_nf
    exact le_rfl
  · have hgt_acc : threshVal halfThresh < acceptProb E 0 O := by
      rw [threshVal_halfThresh, hacc]
      linarith
    have hp1 : p = 1 := hO.gt_imp_one (Set.mem_singleton _) hgt_acc
    rw [hp1]
    nlinarith [hq.2]

/-- Step specification of player `i_val`'s evaluator machine `E_i` in an `n`-player `[0, 1]`
rational normal-form game `u : (Fin n → Bool) → Fin n → RatThresh` (`1508.04145` §4):
* For `trace.length = t < n`: queries `(Code.curry c t, 0, halfThresh)` when `t ≠ i_val` and flips a
  dummy fair coin `halfThresh` when `t = i_val`;
* At `trace.length = n`: flips `payoffDiffThresh (u (update a i true) i) (u (update a i false) i)`;
* At `trace.length > n`: halts and outputs `trace[n]`. -/
def gamePlayerCmd (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh)
    (c : Code) (i_val : ℕ) (trace : List Bool) : OracleCmd :=
  if hi : i_val < n then
    if trace.length < n then
      if trace.length = i_val then
        Sum.inr (Sum.inl halfThresh)
      else
        Sum.inr (Sum.inr (Code.curry c trace.length, 0, halfThresh))
    else if trace.length = n then
      let i : Fin n := ⟨i_val, hi⟩
      let a : Fin n → Bool := fun j => trace.getD j.val false
      Sum.inr (Sum.inl (payoffDiffThresh (u (Function.update a i true) i)
        (u (Function.update a i false) i)))
    else
      Sum.inl (trace.getD n false)
  else
    Sum.inl false

theorem computable_gamePlayerStep (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    Computable₂ fun (c : Code) (m : ℕ) =>
      let iv := m.unpair.1
      let xt := (decode (α := ℕ × List Bool) m.unpair.2).getD (0, [])
      encode (gamePlayerCmd n u c iv xt.2) := by
  -- Precompute the finite lookup table over all `(tr, iv)` with `tr.length = n` and `iv < n`:
  let validInputs : Finset (List Bool × ℕ) := words Bool n ×ˢ Finset.range n
  let K : ℕ := validInputs.sup encode + 1
  let coinAtCode : ℕ → RatThresh := fun k =>
    match decode (α := List Bool × ℕ) k with
    | some (tr, iv) =>
      if hi : iv < n then
        let i : Fin n := ⟨iv, hi⟩
        let a : Fin n → Bool := fun j => tr.getD j.val false
        payoffDiffThresh (u (Function.update a i true) i) (u (Function.update a i false) i)
      else halfThresh
    | none => halfThresh
  let coinTable : List RatThresh := (List.range K).map coinAtCode
  have hcoinTable_eq : ∀ (tr : List Bool) (iv : ℕ), tr.length = n → iv < n →
      ∀ (hi : iv < n),
      (coinTable[encode (tr, iv)]?).getD halfThresh =
        let i : Fin n := ⟨iv, hi⟩
        let a : Fin n → Bool := fun j => tr.getD j.val false
        payoffDiffThresh (u (Function.update a i true) i) (u (Function.update a i false) i) := by
    intro tr iv htr hiv hi
    have hmem : (tr, iv) ∈ validInputs :=
      Finset.mem_product.2 ⟨mem_words.2 htr, Finset.mem_range.2 hiv⟩
    have hlt : encode (tr, iv) < K :=
      Nat.lt_succ_of_le (Finset.le_sup (f := encode) hmem)
    have hlen : coinTable.length = K := by simp [coinTable]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hlt)]
    simp [coinTable, coinAtCode, encodek, hi]
  have haux : Computable₂ fun (c : Code) (m : ℕ) =>
      let iv := m.unpair.1
      let tr := ((decode (α := ℕ × List Bool) m.unpair.2).getD (0, [])).2
      encode (if iv < n then
        if tr.length < n then
          if tr.length = iv then (Sum.inr (Sum.inl halfThresh) : OracleCmd)
          else Sum.inr (Sum.inr (Code.curry c tr.length, (0 : ℕ), halfThresh))
        else if tr.length = n then
          Sum.inr (Sum.inl ((coinTable[encode (tr, iv)]?).getD halfThresh))
        else Sum.inl ((tr[n]?).getD false)
      else Sum.inl false) := by
    computable_tac
  refine haux.of_eq fun ⟨c, m⟩ => ?_
  dsimp only
  set iv := m.unpair.1
  set tr := ((decode (α := ℕ × List Bool) m.unpair.2).getD (0, [])).2
  congr 1
  by_cases hiv' : iv < n
  · by_cases hlen1 : tr.length < n
    · by_cases heq1 : tr.length = iv
      · simp [gamePlayerCmd, hiv', heq1]
      · simp [gamePlayerCmd, hiv', hlen1, heq1]
    · by_cases hlen2 : tr.length = n
      · rw [hcoinTable_eq tr iv hlen2 hiv' hiv']
        simp [gamePlayerCmd, hiv', hlen2]
      · simp [gamePlayerCmd, hiv', hlen1, hlen2, List.getD_eq_getElem?_getD]
  · simp [gamePlayerCmd, hiv']

/-- Mutually Kleene-quined master game code via `Nat.Partrec.Code.fixed_point₂`. -/
theorem exists_reflectiveGameMaster (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    ∃ c : Code, ∀ (i : Fin n) (trace : List Bool),
      Code.eval (Code.curry c i.val) (encode ((0 : ℕ), trace)) =
        Part.some (encode (gamePlayerCmd n u c i.val trace)) := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (computable_gamePlayerStep n u).partrec₂
  refine ⟨c, fun i trace => ?_⟩
  rw [Code.eval_curry, congrFun hc (Nat.pair i.val (encode ((0 : ℕ), trace)))]
  simp [Nat.unpair_pair, encodek]

/-- **Fallenstein–Taylor Reflective Player Programs (`reflectiveGamePlayer n u i : Code`)**:
player `i`'s embedded evaluator program `E_i` in the `n`-player `[0, 1]` rational game `u`. -/
noncomputable def reflectiveGameMaster (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) : Code :=
  Classical.choose (exists_reflectiveGameMaster n u)

noncomputable def reflectiveGamePlayer (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh)
    (i : Fin n) : Code :=
  Code.curry (reflectiveGameMaster n u) i.val

/-- Real-valued `FiniteGame` induced by a rational-threshold payoff table `u`. -/
noncomputable def ratThreshGame (n : ℕ) (u : (Fin n → Bool) → Fin n → RatThresh) :
    FiniteGame n (fun _ => Bool) where
  payoff a i := threshVal (u a i)

private noncomputable def bernTreeExpect (q : ℕ → ℝ) (leaf : List Bool → ℝ) :
    ℕ → List Bool → ℝ
  | 0, tr => leaf tr
  | k + 1, tr =>
    q tr.length * bernTreeExpect q leaf k (tr ++ [true]) +
      (1 - q tr.length) * bernTreeExpect q leaf k (tr ++ [false])

private theorem bernTreeExpect_eq_filter_sum (n : ℕ) (q : ℕ → ℝ)
    (leafProf : (Fin n → Bool) → ℝ) :
    ∀ (k : ℕ) (tr : List Bool), tr.length + k = n →
      bernTreeExpect q (fun l => leafProf (fun j => l.getD j.val false)) k tr =
        ∑ a ∈ (Finset.univ : Finset (Fin n → Bool)).filter
            (fun a => ∀ j : Fin n, j.val < tr.length → a j = tr.getD j.val false),
          (∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => tr.length ≤ j.val),
            (if a j then q j.val else 1 - q j.val)) * leafProf a
  | 0, tr, hlen => by
    have htr_len : tr.length = n := by omega
    set a₀ : Fin n → Bool := fun j => tr.getD j.val false
    have hflt : (Finset.univ : Finset (Fin n → Bool)).filter
        (fun a => ∀ j : Fin n, j.val < tr.length → a j = tr.getD j.val false) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha; funext j; exact ha j (htr_len ▸ j.isLt)
      · rintro rfl j _; rfl
    have hpflt : (Finset.univ : Finset (Fin n)).filter (fun j => tr.length ≤ j.val) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact htr_len ▸ j.isLt
    rw [bernTreeExpect, hflt, hpflt]
    simp [a₀]
  | k + 1, tr, hlen => by
    set t := tr.length
    have ht : t < n := by omega
    set j₀ : Fin n := ⟨t, ht⟩
    rw [bernTreeExpect,
      bernTreeExpect_eq_filter_sum n q leafProf k (tr ++ [true]) (by simp; omega),
      bernTreeExpect_eq_filter_sum n q leafProf k (tr ++ [false]) (by simp; omega)]
    -- Identify the two child filters with `a j₀ = true` and `a j₀ ≠ true`:
    have hchild : ∀ b : Bool,
        (Finset.univ : Finset (Fin n → Bool)).filter
          (fun a => ∀ j : Fin n, j.val < (tr ++ [b]).length →
            a j = (tr ++ [b]).getD j.val false) =
        ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun a => ∀ j : Fin n, j.val < t → a j = tr.getD j.val false)).filter
          (fun a => a j₀ = b) := by
      intro b
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
        List.length_singleton]
      constructor
      · intro ha
        refine ⟨fun j hj => ?_, ?_⟩
        · have h := ha j (by omega)
          rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
            ← List.getD_eq_getElem?_getD] at h
        · have h := ha j₀ (by change t < t + 1; omega)
          have hget : (tr ++ [b]).getD t false = b := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_rfl : tr.length ≤ t)]
            simp
          rwa [hget] at h
      · rintro ⟨hpre, hj₀⟩ j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            ← List.getD_eq_getElem?_getD]
          exact hpre j hlt
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          rw [hj₀, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_rfl : tr.length ≤ t)]
          simp
    have hpflt : ∀ b : Bool,
        (Finset.univ : Finset (Fin n)).filter (fun j => (tr ++ [b]).length ≤ j.val) =
        ((Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)).erase j₀ := by
      intro b
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append,
        List.length_singleton, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun hjeq => by subst hjeq; change t + 1 ≤ t at h; omega, by omega⟩
      · rintro ⟨hne, hle⟩
        have hval_ne : j.val ≠ t := fun hv => hne (Fin.ext hv)
        omega
    have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val) := by
      simp [j₀]
    rw [hchild true, hchild false, hpflt true, hpflt false, Finset.mul_sum, Finset.mul_sum]
    set S := (Finset.univ : Finset (Fin n → Bool)).filter
      (fun a => ∀ j : Fin n, j.val < t → a j = tr.getD j.val false)
    set P := (Finset.univ : Finset (Fin n)).filter (fun j => t ≤ j.val)
    have hfalse_eq : S.filter (fun a => a j₀ = false) = S.filter (fun a => ¬(a j₀ = true)) := by
      ext a; cases a j₀ <;> simp
    rw [hfalse_eq]
    have htrue_sum :
        ∑ a ∈ S.filter (fun a => a j₀ = true),
          q t * ((∏ j ∈ P.erase j₀, (if a j then q j.val else 1 - q j.val)) * leafProf a) =
        ∑ a ∈ S.filter (fun a => a j₀ = true),
          (∏ j ∈ P, (if a j then q j.val else 1 - q j.val)) * leafProf a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj₀ : a j₀ = true := (Finset.mem_filter.1 ha).2
      rw [← Finset.mul_prod_erase P _ hj₀_mem]
      change q t * _ = (if a j₀ then q t else 1 - q t) * _ * leafProf a
      rw [haj₀]
      simp [mul_assoc]
    have hfalse_sum :
        ∑ a ∈ S.filter (fun a => ¬(a j₀ = true)),
          (1 - q t) * ((∏ j ∈ P.erase j₀, (if a j then q j.val else 1 - q j.val)) * leafProf a) =
        ∑ a ∈ S.filter (fun a => ¬(a j₀ = true)),
          (∏ j ∈ P, (if a j then q j.val else 1 - q j.val)) * leafProf a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj₀ : a j₀ = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 ha).2
      rw [← Finset.mul_prod_erase P _ hj₀_mem]
      change (1 - q t) * _ = (if a j₀ then q t else 1 - q t) * _ * leafProf a
      rw [haj₀]
      simp [mul_assoc]
    rw [htrue_sum, hfalse_sum, Finset.sum_filter_add_sum_filter_not]

private theorem reflectiveGamePlayer_specTree {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1)
    {O : Query → ℝ}
    (hO : ∀ j : Fin n, O (reflectiveGamePlayer n u j, 0, halfThresh) ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    let cmd := gamePlayerCmd n u (reflectiveGameMaster n u) i.val
    let q_step : ℕ → ℝ := fun t =>
      if ht : t < n then
        if t = i.val then 1 / 2
        else O (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)
      else 0
    let leafProf : (Fin n → Bool) → ℝ := fun a =>
      (threshVal (u (Function.update a i true) i) -
        threshVal (u (Function.update a i false) i) + 1) / 2
    ∀ (k : ℕ) (tr : List Bool), tr.length + k = n →
      IsBoundedCmd (k + 2) cmd tr ∧
      (specTree cmd O (k + 2) tr).1 =
        bernTreeExpect q_step (fun l => leafProf (fun j => l.getD j.val false)) k tr := by
  intro cmd q_step leafProf k
  induction k with
  | zero =>
    intro tr hlen
    have htr_len : tr.length = n := by omega
    have hcmd_n : cmd tr = Sum.inr (Sum.inl
        (payoffDiffThresh
          (u (Function.update (fun j : Fin n => tr.getD j.val false) i true) i)
          (u (Function.update (fun j : Fin n => tr.getD j.val false) i false) i))) := by
      have hi := i.isLt
      have hnotlt : ¬(tr.length < n) := by omega
      dsimp only [cmd, gamePlayerCmd]
      rw [dite_eq_left hi, ite_eq_right hnotlt, ite_eq_left htr_len]
    have hcmd_succ : ∀ b : Bool, cmd (tr ++ [b]) = Sum.inl b := by
      intro b
      have hi := i.isLt
      have hnotlt : ¬((tr ++ [b]).length < n) := by simp [htr_len]
      have hnoteq : (tr ++ [b]).length ≠ n := by simp [htr_len]
      have hget : (tr ++ [b]).getD n false = b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right htr_len.le]
        simp [htr_len]
      dsimp only [cmd, gamePlayerCmd]
      rw [dite_eq_left hi, ite_eq_right hnotlt, ite_eq_right hnoteq, hget]
    refine ⟨IsBoundedCmd.step_coin _ hcmd_n
      (IsBoundedCmd.halt true (hcmd_succ true))
      (IsBoundedCmd.halt false (hcmd_succ false)), ?_⟩
    obtain ⟨htval, htmem⟩ := threshVal_payoffDiffThresh
      (hu (Function.update (fun j : Fin n => tr.getD j.val false) i true) i)
      (hu (Function.update (fun j : Fin n => tr.getD j.val false) i false) i)
    have hst1 : specTree cmd O 1 (tr ++ [true]) = (1, 0) := by rw [specTree, hcmd_succ true]
    have hsf1 : specTree cmd O 1 (tr ++ [false]) = (0, 1) := by rw [specTree, hcmd_succ false]
    rw [specTree, hcmd_n]
    dsimp only
    rw [hst1, hsf1, clamp01_of_mem_Icc htmem, htval, bernTreeExpect]
    dsimp only [leafProf]
    ring
  | succ k ih =>
    intro tr hlen
    set t := tr.length
    have ht : t < n := by omega
    obtain ⟨hBt, hst⟩ := ih (tr ++ [true]) (by simp; omega)
    obtain ⟨hBf, hsf⟩ := ih (tr ++ [false]) (by simp; omega)
    by_cases heq : t = i.val
    · have hcmd_t : cmd tr = Sum.inr (Sum.inl halfThresh) := by
        have hi := i.isLt
        simp [cmd, gamePlayerCmd, hi, t, heq]
      refine ⟨IsBoundedCmd.step_coin halfThresh hcmd_t hBt hBf, ?_⟩
      have hcl : clamp01 (threshVal halfThresh) = q_step t := by
        rw [threshVal_halfThresh, clamp01_of_mem_Icc ⟨by norm_num, by norm_num⟩]
        simp [q_step, heq]
      rw [specTree, hcmd_t]
      dsimp only
      rw [hcl, hst, hsf, bernTreeExpect]
    · have hcmd_t : cmd tr = Sum.inr (Sum.inr
          (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)) := by
        have hi := i.isLt
        simp [cmd, gamePlayerCmd, hi, ht, t, heq, reflectiveGamePlayer]
      refine ⟨IsBoundedCmd.step_query _ hcmd_t hBt hBf, ?_⟩
      have hcl : clamp01 (O (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)) = q_step t := by
        rw [clamp01_of_mem_Icc (hO ⟨t, ht⟩)]
        simp [q_step, ht, heq]
      rw [specTree, hcmd_t]
      dsimp only
      rw [hcl, hst, hsf, bernTreeExpect]

private theorem sum_bern_update_eq_unilateralPayoff {n : ℕ}
    (u : (Fin n → Bool) → Fin n → RatThresh) {σ' σ : Fin n → Bool → ℝ} (i : Fin n)
    (hσ'_sum : ∀ b₀ : Bool, σ' i b₀ + σ' i (!b₀) = 1)
    (hσ'_other : ∀ j ∈ Finset.univ.erase i, ∀ b : Bool, σ' j b = σ j b)
    (b₀ : Bool) :
    ∑ a : Fin n → Bool,
      (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
    unilateralPayoff (ratThreshGame n u) σ i b₀ := by
  have hbool_ne : ∀ {x y : Bool}, ¬(x = y) → x = !y := fun {x y} h => by
    cases x <;> cases y <;> simp at h ⊢
  rw [unilateralPayoff_eq_sum_erase]
  dsimp only [ratThreshGame]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n → Bool => a i = b₀)]
  have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬(a i = b₀)),
        (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
        σ' i (!b₀) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
    refine Finset.sum_bij (fun a _ => Function.update a i b₀)
      (fun a _ => by simp)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [hbool_ne (Finset.mem_filter.1 ha₁).2, hbool_ne (Finset.mem_filter.1 ha₂).2]
        · simpa [Function.update_of_ne hji] using congrFun heq j)
      (fun a ha => by
        refine ⟨Function.update a i (!b₀), by simp [Finset.mem_filter], ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [(Finset.mem_filter.1 ha).2]
        · simp [Function.update_of_ne hji])
      (fun a ha => by
        have hai : a i = !b₀ := hbool_ne (Finset.mem_filter.1 ha).2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hai]
        have hrest : ∏ j ∈ Finset.univ.erase i, σ' j (a j) =
            ∏ j ∈ Finset.univ.erase i, σ j (Function.update a i b₀ j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [hσ'_other j hj, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, mul_assoc])
  have hpos_part : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
        (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i b₀) i) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
        σ' i b₀ * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a i = b₀ := (Finset.mem_filter.1 ha).2
    have hupd : Function.update a i b₀ = a := by
      funext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    rw [hupd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hai]
    have hrest : ∏ j ∈ Finset.univ.erase i, σ' j (a j) =
        ∏ j ∈ Finset.univ.erase i, σ j (a j) :=
      Finset.prod_congr rfl fun j hj => hσ'_other j hj (a j)
    rw [hrest, mul_assoc]
  rw [hpos_part, hbij, ← Finset.sum_add_distrib]
  have hcomb : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
        (σ' i b₀ * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) +
          σ' i (!b₀) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => a i = b₀),
        (1 : ℝ) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc _ = (σ' i b₀ + σ' i (!b₀)) * (∏ j ∈ Finset.univ.erase i, σ j (a j)) *
          threshVal (u a i) := by ring
      _ = _ := by rw [hσ'_sum b₀]
  rw [hcomb]
  symm
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a : Fin n → Bool => a i = b₀)
    (fun a => ((if a i = b₀ then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i))
  have hrhs_eq : (∑ a : Fin n → Bool,
      ((@ite ℝ (a i = b₀) (Classical.decEq Bool (a i) b₀) 1 0) *
        ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i)) =
      ∑ a : Fin n → Bool,
        ((if a i = b₀ then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a i = b₀ <;> simp [h]
  rw [hrhs_eq, ← hsplit]
  have hoff : ∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool => ¬(a i = b₀)),
      ((if a i = b₀ then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, σ j (a j)) * threshVal (u a i) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : a i ≠ b₀ := (Finset.mem_filter.1 ha).2
    simp [hne]
  rw [hoff, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hai : a i = b₀ := (Finset.mem_filter.1 ha).2
  simp [hai]

/-- Exact expected-utility acceptance formula for `reflectiveGamePlayer n u i` (`1508.04145` §4):
for any oracle `O` valued in `[0, 1]`, letting `σ j b := if b then O (E j, 0, halfThresh) else ...`,
`acceptProb (reflectiveGamePlayer n u i) 0 O = (u_i(true, σ_{-i}) - u_i(false, σ_{-i}) + 1) / 2`
and `acceptProb + rejectProb = 1`. -/
theorem reflectiveGamePlayer_accept_reject {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1)
    {O : Query → ℝ}
    (hO : ∀ j : Fin n, O (reflectiveGamePlayer n u j, 0, halfThresh) ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    let σ : Fin n → Bool → ℝ := fun j b =>
      if b then O (reflectiveGamePlayer n u j, 0, halfThresh)
      else 1 - O (reflectiveGamePlayer n u j, 0, halfThresh)
    acceptProb (reflectiveGamePlayer n u i) 0 O =
      (unilateralPayoff (ratThreshGame n u) σ i true -
        unilateralPayoff (ratThreshGame n u) σ i false + 1) / 2 ∧
    acceptProb (reflectiveGamePlayer n u i) 0 O +
      rejectProb (reflectiveGamePlayer n u i) 0 O = 1 := by
  intro σ
  have hc : ∀ trace, Code.eval (reflectiveGamePlayer n u i) (encode ((0 : ℕ), trace)) =
      Part.some (encode (gamePlayerCmd n u (reflectiveGameMaster n u) i.val trace)) :=
    Classical.choose_spec (exists_reflectiveGameMaster n u) i
  let q_step : ℕ → ℝ := fun t =>
    if ht : t < n then
      if t = i.val then 1 / 2
      else O (reflectiveGamePlayer n u ⟨t, ht⟩, 0, halfThresh)
    else 0
  let leafProf : (Fin n → Bool) → ℝ := fun a =>
    (threshVal (u (Function.update a i true) i) -
      threshVal (u (Function.update a i false) i) + 1) / 2
  obtain ⟨hB0, hs0⟩ := reflectiveGamePlayer_specTree hu hO i n [] (Nat.zero_add n)
  obtain ⟨ha, _, hsum⟩ := acceptProb_rejectProb_of_bounded hc hB0 O
  refine ⟨?_, hsum⟩
  rw [ha, hs0, bernTreeExpect_eq_filter_sum n q_step leafProf n [] (Nat.zero_add n)]
  have hflt_univ : (Finset.univ : Finset (Fin n → Bool)).filter
      (fun a => ∀ j : Fin n, j.val < ([] : List Bool).length → a j = ([] : List Bool).getD j.val false) =
      Finset.univ := by ext a; simp
  have hpflt_univ : (Finset.univ : Finset (Fin n)).filter
      (fun j => ([] : List Bool).length ≤ j.val) = Finset.univ := by ext j; simp
  rw [hflt_univ, hpflt_univ]
  let σ' : Fin n → Bool → ℝ := fun j b => if b then q_step j.val else 1 - q_step j.val
  have hσ'_sum : ∀ b₀ : Bool, σ' i b₀ + σ' i (!b₀) = 1 := fun b₀ => by cases b₀ <;> simp [σ']
  have hσ'_other : ∀ j ∈ Finset.univ.erase i, ∀ b : Bool, σ' j b = σ j b := by
    intro j hj b
    have hne : j.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    cases b <;> simp [σ', σ, q_step, hne]
  have htot_prob : ∑ a : Fin n → Bool, (∏ j : Fin n, σ' j (a j)) = 1 := by
    have hprod_sum : ∏ j : Fin n, (∑ b : Bool, σ' j b) = 1 :=
      Finset.prod_eq_one fun j _ => by simp [σ']
    rwa [Fintype.prod_sum] at hprod_sum
  have hexpand : ∑ a : Fin n → Bool,
        (∏ j : Fin n, (if a j then q_step j.val else 1 - q_step j.val)) * leafProf a =
      ((∑ a : Fin n → Bool,
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i true) i)) -
        (∑ a : Fin n → Bool,
          (∏ j : Fin n, σ' j (a j)) * threshVal (u (Function.update a i false) i)) +
        (∑ a : Fin n → Bool, ∏ j : Fin n, σ' j (a j))) / 2 := by
    simp only [leafProf, σ']
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, sum_bern_update_eq_unilateralPayoff u i hσ'_sum hσ'_other true,
    sum_bern_update_eq_unilateralPayoff u i hσ'_sum hσ'_other false, htot_prob]

/-- **Fallenstein–Taylor Embedded Reflective Nash Theorem (`1508.04145` Theorem 4.1)**:
In any `n`-player `[0, 1]` rational normal-form game `u`, an oracle `O` valued in `[0, 1]` is
reflective on the finite set of player queries `{(reflectiveGamePlayer n u i, 0, halfThresh) | i}`
**if and only if** the induced mixed-strategy profile
`σ i b = if b then O (E_i, 0, 1/2) else 1 - O (E_i, 0, 1/2)` is a Nash equilibrium of `ratThreshGame n u`. -/
theorem reflective_agents_play_nash {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1)
    {O : Query → ℝ} (hO_mem : ∀ q, O q ∈ Set.Icc (0 : ℝ) 1) :
    let R : Set Query := { q | ∃ i : Fin n, q = (reflectiveGamePlayer n u i, 0, halfThresh) }
    let σ : Fin n → Bool → ℝ := fun i b =>
      if b then O (reflectiveGamePlayer n u i, 0, halfThresh)
      else 1 - O (reflectiveGamePlayer n u i, 0, halfThresh)
    IsReflectiveOracleOn R O ↔ IsNashEquilibrium (ratThreshGame n u) σ := by
  intro R σ
  have hσ_mix : IsMixedProfile σ := by
    refine ⟨fun i b => ?_, fun i => by simp [σ]⟩
    cases b
    · exact sub_nonneg.2 (hO_mem _).2
    · exact (hO_mem _).1
  constructor
  · intro hR
    refine ⟨hσ_mix, fun i b => ?_⟩
    obtain ⟨hacc, hhalts⟩ :=
      reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
    have hR_i : IsReflectiveOracleOn {(reflectiveGamePlayer n u i, 0, halfThresh)} O :=
      ⟨hR.mem_Icc,
        fun _ hq => hR.gt_imp_one ⟨i, Set.mem_singleton_iff.1 hq⟩,
        fun _ hq => hR.lt_imp_zero ⟨i, Set.mem_singleton_iff.1 hq⟩⟩
    obtain ⟨_, hopt⟩ := reflective_cdt_optimal hR_i hacc hhalts
    rw [expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i]
    simp only [Fintype.sum_bool, σ, ↓reduceIte]
    cases b
    · simpa using hopt 0 ⟨le_rfl, zero_le_one⟩
    · simpa using hopt 1 ⟨zero_le_one, le_rfl⟩
  · rintro ⟨_, hnash⟩
    refine ⟨hO_mem, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ hgt
      obtain ⟨hacc, _⟩ := reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
      change threshVal halfThresh < acceptProb (reflectiveGamePlayer n u i) 0 O at hgt
      rw [threshVal_halfThresh, hacc] at hgt
      have hstrict : unilateralPayoff (ratThreshGame n u) σ i false <
          unilateralPayoff (ratThreshGame n u) σ i true := by linarith
      have hexp := expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i
      simp only [Fintype.sum_bool] at hexp
      have hle_true := hnash i true
      rw [hexp] at hle_true
      set p := O (reflectiveGamePlayer n u i, 0, halfThresh)
      have hp_le : p ≤ 1 := (hO_mem _).2
      change unilateralPayoff (ratThreshGame n u) σ i true ≤
        p * unilateralPayoff (ratThreshGame n u) σ i true +
          (1 - p) * unilateralPayoff (ratThreshGame n u) σ i false at hle_true
      nlinarith
    · rintro _ ⟨i, rfl⟩ hlt
      obtain ⟨hacc, hhalts⟩ := reflectiveGamePlayer_accept_reject hu (fun j => hO_mem _) i
      change 1 - threshVal halfThresh < rejectProb (reflectiveGamePlayer n u i) 0 O at hlt
      rw [threshVal_halfThresh] at hlt
      have hstrict : unilateralPayoff (ratThreshGame n u) σ i true <
          unilateralPayoff (ratThreshGame n u) σ i false := by linarith
      have hexp := expectedPayoff_eq_sum_unilateral (ratThreshGame n u) σ i
      simp only [Fintype.sum_bool] at hexp
      have hle_false := hnash i false
      rw [hexp] at hle_false
      set p := O (reflectiveGamePlayer n u i, 0, halfThresh)
      have hp_nn : 0 ≤ p := (hO_mem _).1
      change unilateralPayoff (ratThreshGame n u) σ i false ≤
        p * unilateralPayoff (ratThreshGame n u) σ i true +
          (1 - p) * unilateralPayoff (ratThreshGame n u) σ i false at hle_false
      nlinarith

/-- **Existence of Reflective Nash Equilibrium (`1508.04145` Theorem 4.1 + Theorem 2.1)**:
there exists a globally reflective oracle `O` under which the mutually quined programs
`reflectiveGamePlayer n u` play an exact Nash equilibrium of `ratThreshGame n u` (and in fact
*every* reflective oracle `O` induces a Nash equilibrium). -/
theorem exists_reflective_nash {n : ℕ} {u : (Fin n → Bool) → Fin n → RatThresh}
    (hu : ∀ a i, (u a i).1 ≤ (u a i).2 + 1) :
    ∃ O : Query → ℝ, IsReflectiveOracle O ∧
      IsNashEquilibrium (ratThreshGame n u)
        (fun i b =>
          if b then O (reflectiveGamePlayer n u i, 0, halfThresh)
          else 1 - O (reflectiveGamePlayer n u i, 0, halfThresh)) := by
  obtain ⟨O, hO⟩ := exists_reflectiveOracle
  refine ⟨O, hO, (reflective_agents_play_nash hu hO.mem_Icc).1 ?_⟩
  exact ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩

/-- Rational `[0, 1]` Matching Pennies payoff table for `n = 2`. -/
def mpRatThresh (a : Fin 2 → Bool) (i : Fin 2) : RatThresh :=
  if i = 0 then
    if a 0 = a 1 then (1, 0) else (0, 0)
  else
    if a 0 = a 1 then (0, 0) else (1, 0)

/-- **Reflective Resolution of Matching Pennies (`1508.04145` §1, §4)**: when two Fallenstein–Taylor
reflective agents play Matching Pennies by mutually querying each other through *any* reflective
oracle `O`, both players are forced to randomize `50 / 50` (`O (E_0, 0, 1/2) = 1/2` and
`O (E_1, 0, 1/2) = 1/2`). -/
theorem reflective_matching_pennies_eq_half {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O (reflectiveGamePlayer 2 mpRatThresh 0, 0, halfThresh) = 1 / 2 ∧
    O (reflectiveGamePlayer 2 mpRatThresh 1, 0, halfThresh) = 1 / 2 := by
  have hu : ∀ a i, (mpRatThresh a i).1 ≤ (mpRatThresh a i).2 + 1 := by
    intro a i
    fin_cases i <;> by_cases h : a 0 = a 1 <;> simp [mpRatThresh, h]
  have hR : IsReflectiveOracleOn
      { q | ∃ i : Fin 2, q = (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh) } O :=
    ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩
  have hnash := (reflective_agents_play_nash hu hO.mem_Icc).1 hR
  set p := O (reflectiveGamePlayer 2 mpRatThresh 0, 0, halfThresh)
  set q := O (reflectiveGamePlayer 2 mpRatThresh 1, 0, halfThresh)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
  -- Translate `IsNashEquilibrium` on `Fin 2` into `matching_pennies_mixed_nash_iff`:
  refine (matching_pennies_mixed_nash_iff hp hq).1 ?_
  let σ : Fin 2 → Bool → ℝ := fun i b =>
    if b then O (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh)
    else 1 - O (reflectiveGamePlayer 2 mpRatThresh i, 0, halfThresh)
  have hmix := (isNashEquilibrium_iff_mixed (ratThreshGame 2 mpRatThresh) hnash.1).1 hnash
  -- Explicit formula for `expectedPayoff` on `Fin 2 → Bool`:
  have hexp0 : ∀ τ₀ : Bool → ℝ,
      expectedPayoff (ratThreshGame 2 mpRatThresh) (Function.update σ 0 τ₀) 0 =
        τ₀ true * q + τ₀ false * (1 - q) := by
    intro τ₀
    unfold expectedPayoff
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_two, finTwoArrowEquiv, ratThreshGame, mpRatThresh, threshVal, σ, q]
  have hexp0_base : expectedPayoff (ratThreshGame 2 mpRatThresh) σ 0 =
      p * q + (1 - p) * (1 - q) := by
    have h := hexp0 (σ 0)
    rw [Function.update_eq_self] at h
    simpa [σ, p] using h
  have hexp1 : ∀ τ₁ : Bool → ℝ,
      expectedPayoff (ratThreshGame 2 mpRatThresh) (Function.update σ 1 τ₁) 1 =
        p * τ₁ false + (1 - p) * τ₁ true := by
    intro τ₁
    unfold expectedPayoff
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_two, finTwoArrowEquiv, ratThreshGame, mpRatThresh, threshVal, σ, p]
  have hexp1_base : expectedPayoff (ratThreshGame 2 mpRatThresh) σ 1 =
      p * (1 - q) + (1 - p) * q := by
    have h := hexp1 (σ 1)
    rw [Function.update_eq_self] at h
    simpa [σ, q] using h
  constructor
  · intro p' hp'
    have h := hmix 0 (fun b => if b then p' else 1 - p')
      (fun b => by cases b <;> simp <;> linarith [hp'.1, hp'.2])
      (by simp)
    rw [hexp0, hexp0_base] at h
    simpa using h
  · intro q' hq'
    have h := hmix 1 (fun b => if b then q' else 1 - q')
      (fun b => by cases b <;> simp <;> linarith [hq'.1, hq'.2])
      (by simp)
    rw [hexp1, hexp1_base] at h
    simpa using h

/-! ### 4.3 Multi-Agent Chronological Environments & Reflective Grain of Truth (`1609.05058`) -/

/-- Auxiliary `O`-completed causal policy evaluator from prefix `preA` against full percept list
`fullE` (`1609.05058` §3.1–3.2). Both actions and percepts are indexed via `Fintype.equivFin` so
no `Primcodable` hypothesis on `A` or `E` is needed. -/
noncomputable def completedPolicyFrom {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) : List A → List E → List A → ℝ≥0∞
  | _, _, [] => 1
  | preA, fullE, a :: as =>
    ENNReal.ofReal
      (stickBreak
        (fun k => completedProb M
          (encode (preA.map (fun x => (Fintype.equivFin A x).val),
            (fullE.take preA.length).map (fun y => (Fintype.equivFin E y).val), k)) O)
        (Fintype.equivFin A a)) *
      completedPolicyFrom M O (preA ++ [a]) fullE as

/-- **Reflectively Completed Causal Policy (`completedPolicy M O`, `1609.05058` §3.2)**:
converts any probabilistic oracle machine `M : Code` into a proper `IsPolicyMeasure` over `(A, E)`. -/
noncomputable def completedPolicy {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  completedPolicyFrom M O [] es as

private theorem completedPolicyFrom_take_congr {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) :
    ∀ (as preA : List A) (es₁ es₂ : List E),
      (∀ t < preA.length + as.length, es₁.take t = es₂.take t) →
      completedPolicyFrom M O preA es₁ as = completedPolicyFrom M O preA es₂ as
  | [], _, _, _, _ => rfl
  | a :: as, preA, es₁, es₂, htake => by
    have hhead : es₁.take preA.length = es₂.take preA.length :=
      htake preA.length (by simp)
    have htail : completedPolicyFrom M O (preA ++ [a]) es₁ as =
        completedPolicyFrom M O (preA ++ [a]) es₂ as :=
      completedPolicyFrom_take_congr M O as (preA ++ [a]) es₁ es₂ fun t ht =>
        htake t (by simp at ht ⊢; omega)
    simp only [completedPolicyFrom, hhead, htail]

private theorem completedPolicyFrom_append_singleton {A E : Type} [Fintype A] [Nonempty A]
    [Fintype E] (M : Code) (O : Query → ℝ) :
    ∀ (as preA : List A) (fullE : List E) (a : A),
      completedPolicyFrom M O preA fullE (as ++ [a]) =
        completedPolicyFrom M O preA fullE as *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode ((preA ++ as).map (fun x => (Fintype.equivFin A x).val),
                  (fullE.take (preA ++ as).length).map (fun y => (Fintype.equivFin E y).val), k)) O)
              (Fintype.equivFin A a))
  | [], preA, fullE, a => by simp [completedPolicyFrom]
  | a₀ :: as, preA, fullE, a => by
    have ih := completedPolicyFrom_append_singleton M O as (preA ++ [a₀]) fullE a
    simp only [List.cons_append, completedPolicyFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isPolicyMeasure_completedPolicy {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (M : Code) (O : Query → ℝ) :
    IsPolicyMeasure (completedPolicy (A := A) (E := E) M O) where
  nil := rfl
  percept_invariant as es hlen a e := by
    apply completedPolicyFrom_take_congr
    intro t ht
    simp only [List.length_nil, Nat.zero_add, List.length_append, List.length_singleton] at ht
    exact List.take_append_of_le_length (by omega)
  action_additive as es hlen := by
    have happ : ∀ a : A, completedPolicy M O (as ++ [a]) es =
        completedPolicy M O as es *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (as.map (fun x => (Fintype.equivFin A x).val),
                  es.map (fun y => (Fintype.equivFin E y).val), k)) O)
              (Fintype.equivFin A a)) := by
      intro a
      have h := completedPolicyFrom_append_singleton M O as [] es a
      have htake : es.take as.length = es := by rw [hlen, List.take_length]
      simpa [completedPolicy, htake] using h
    simp only [happ, ← Finset.mul_sum]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val), k)) O
    have hsum1 : ∑ a : A, ENNReal.ofReal (stickBreak f (Fintype.equivFin A a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => stickBreak_nonneg f _)]
      have hbij : ∑ a : A, stickBreak f (Fintype.equivFin A a) =
          ∑ i : Fin (Fintype.card A), stickBreak f i :=
        Fintype.sum_equiv (Fintype.equivFin A) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum1, mul_one]

/-- Two oracle machines whose step evaluations `Code.eval M (encode (x, trace))` agree on every
transcript `trace` induce identical asymptotic `acceptProb` and `rejectProb`. -/
theorem acceptProb_rejectProb_eq_of_eval_eq {M₁ M₂ : Code} {x₁ x₂ : ℕ}
    (heq : ∀ trace : List Bool, Code.eval M₁ (encode (x₁, trace)) =
      Code.eval M₂ (encode (x₂, trace)))
    (O : Query → ℝ) :
    acceptProb M₁ x₁ O = acceptProb M₂ x₂ O ∧
    rejectProb M₁ x₁ O = rejectProb M₂ x₂ O := by
  have hle : ∀ {A B : Code} {y₁ y₂ : ℕ},
      (∀ trace : List Bool, Code.eval A (encode (y₁, trace)) = Code.eval B (encode (y₂, trace))) →
      acceptProb A y₁ O ≤ acceptProb B y₂ O ∧ rejectProb A y₁ O ≤ rejectProb B y₂ O := by
    intro A B y₁ y₂ hAB
    have htree : ∀ (d fuel₁ : ℕ) (trace : List Bool),
        ∃ fuel₂ : ℕ, ∀ f ≥ fuel₂,
          (evalTree fuel₁ A y₁ O d trace).1 ≤ (evalTree f B y₂ O d trace).1 ∧
          (evalTree fuel₁ A y₁ O d trace).2 ≤ (evalTree f B y₂ O d trace).2 := by
      intro d
      induction d with
      | zero => intro _ _; exact ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
      | succ d ih =>
        intro fuel₁ trace
        rcases hev₁ : Code.evaln fuel₁ A (encode (y₁, trace)) with _ | v
        · refine ⟨0, fun f _ => ?_⟩
          obtain ⟨hb1, hb2, _⟩ := evalTree_bounds f B y₂ O (d + 1) trace
          have h0 : evalTree fuel₁ A y₁ O (d + 1) trace = (0, 0) := by
            rw [evalTree, hev₁]; rfl
          rw [h0]
          exact ⟨hb1, hb2⟩
        · have hv_mem : v ∈ Code.eval B (encode (y₂, trace)) := by
            rw [← hAB trace]
            exact Code.evaln_sound hev₁
          obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv_mem
          obtain ⟨Ft, hFt⟩ := ih fuel₁ (trace ++ [true])
          obtain ⟨Ff, hFf⟩ := ih fuel₁ (trace ++ [false])
          refine ⟨max s (max Ft Ff), fun f hf => ?_⟩
          have hev₂ : Code.evaln f B (encode (y₂, trace)) = some v :=
            Option.mem_def.1 (Code.evaln_mono ((le_max_left _ _).trans hf) hs)
          simp only [evalTree, hev₁, hev₂]
          have hbind : (some v >>= decode (α := OracleCmd)) = decode (α := OracleCmd) v := rfl
          rw [hbind]
          obtain ⟨ht1, ht2⟩ := hFt f ((le_max_left _ _).trans ((le_max_right _ _).trans hf))
          obtain ⟨hf1, hf2⟩ := hFf f ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
          rcases decode (α := OracleCmd) v with _ | (b | r | q)
          · exact ⟨le_rfl, le_rfl⟩
          · cases b <;> exact ⟨le_rfl, le_rfl⟩
          · obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
            exact ⟨by nlinarith, by nlinarith⟩
          · obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
            exact ⟨by nlinarith, by nlinarith⟩
    constructor
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).1
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).1
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbTrue B y₂ O) N)
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).2
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).2
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbFalse B y₂ O) N)
  obtain ⟨h12_a, h12_r⟩ := hle heq
  obtain ⟨h21_a, h21_r⟩ := hle (fun tr => (heq tr).symm)
  exact ⟨le_antisymm h12_a h21_a, le_antisymm h12_r h21_r⟩

/-- **Grain of Truth Directly Inside `reflectiveChronM` (`grain_of_truth_in_reflectiveM`,
`1609.05058` Theorem 4 for 2-player simultaneous games)**:
For any reflective oracle `O` and any halting `O`-oracle opponent machine `M₂ : Code`, the
unmodified universal reflective chronological prior `reflectiveChronM A₁ A₂ O` from Section 3
realizes `opponentAsEnv (completedPolicy M₂ O)` as an exact `completedChronEnv M_env O` component
and multiplicatively dominates it with positive weight `2^{-(encode M_env + 1)} > 0`. -/
theorem grain_of_truth_in_reflectiveM {A₁ A₂ : Type}
    [Primcodable A₁] [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]
    {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M₂ : Code) (hhalts : ∀ y : ℕ, acceptProb M₂ y O + rejectProb M₂ y O = 1) :
    (∃ M_env : Code,
      opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O) =
        completedChronEnv (A := A₁) (E := A₂) M_env O) ∧
    ChronDominates (reflectiveChronM A₁ A₂ O)
      (opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O)) := by
  -- Build a `Primrec` finite lookup table for `a₁ ↦ (Fintype.equivFin A₁ a₁).val`:
  let K₁ : ℕ := (Finset.univ : Finset A₁).sup encode + 1
  let idxAt : ℕ → ℕ := fun k =>
    match decode (α := A₁) k with
    | some a => (Fintype.equivFin A₁ a).val
    | none => 0
  let tblA₁ : List ℕ := (List.range K₁).map idxAt
  have htbl_eq : ∀ a : A₁, (tblA₁[encode a]?).getD 0 = (Fintype.equivFin A₁ a).val := by
    intro a
    have hlt : encode a < K₁ :=
      Nat.lt_succ_of_le (Finset.le_sup (f := encode) (Finset.mem_univ a))
    have hlen : tblA₁.length = K₁ := by simp [tblA₁]
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hlt)]
    simp [tblA₁, idxAt, encodek]
  have hidx_prim : Primrec fun a : A₁ => (Fintype.equivFin A₁ a).val :=
    (show Primrec fun a : A₁ => (tblA₁[encode a]?).getD 0 by primrec_tac).of_eq htbl_eq
  let defTup : List A₁ × List ℕ × A₁ × ℕ := ([], [], Classical.arbitrary A₁, 0)
  let repack : ℕ → ℕ := fun x =>
    let q := (decode (α := List A₁ × List ℕ × A₁ × ℕ) x).getD defTup
    encode (q.2.1, q.1.map (fun a => (Fintype.equivFin A₁ a).val), q.2.2.2)
  have hrepack_comp : Computable repack := by
    dsimp only [repack]
    computable_tac [hidx_prim]
  have hprep_comp : Computable fun m : ℕ =>
      let xt := (decode (α := ℕ × List Bool) m).getD (0, [])
      encode (repack xt.1, xt.2) := by
    computable_tac [hrepack_comp]
  have hpart : Nat.Partrec fun m : ℕ =>
      Code.eval M₂ (let xt := (decode (α := ℕ × List Bool) m).getD (0, []);
        encode (repack xt.1, xt.2)) :=
    Partrec.nat_iff.1 (Code.eval_part.comp (Computable.const M₂) hprep_comp)
  obtain ⟨M_env, hM_env⟩ := Code.exists_code.1 hpart
  have heval_eq : ∀ (x : ℕ) (trace : List Bool),
      Code.eval M_env (encode (x, trace)) = Code.eval M₂ (encode (repack x, trace)) := by
    intro x trace
    rw [congrFun hM_env (encode (x, trace))]
    simp [encodek]
  have hcomp_eq : ∀ x : ℕ, completedProb M_env x O = completedProb M₂ (repack x) O := by
    intro x
    obtain ⟨ha_eq, hr_eq⟩ := acceptProb_rejectProb_eq_of_eval_eq (heval_eq x) O
    have hhalts_env : acceptProb M_env x O + rejectProb M_env x O = 1 := by
      rw [ha_eq, hr_eq]; exact hhalts (repack x)
    rw [completedProb_eq_acceptProb_of_halts hO hhalts_env,
      completedProb_eq_acceptProb_of_halts hO (hhalts (repack x)), ha_eq]
  have henv_eq : opponentAsEnv (completedPolicy (A := A₂) (E := A₁) M₂ O) =
      completedChronEnv (A := A₁) (E := A₂) M_env O := by
    funext as es
    by_cases hlen : as.length = es.length
    · -- Induct on `as` from the right using `List.reverseRecOn`:
      induction as using List.reverseRecOn generalizing es with
      | nil =>
        have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
        subst hes
        simp [opponentAsEnv, completedPolicy, completedPolicyFrom,
          completedChronEnv, completedChronEnvFrom]
      | append_singleton as₀ a₁ ih =>
        rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, a₂, rfl⟩
        · simp at hlen
        · have hlen₀ : as₀.length = es₀.length := by simp at hlen; omega
          have hih := ih es₀ hlen₀
          simp only [opponentAsEnv, hlen₀, ↓reduceIte] at hih
          have hlen_succ : (as₀ ++ [a₁]).length = (es₀ ++ [a₂]).length := by simp [hlen₀]
          simp only [opponentAsEnv, hlen_succ, ↓reduceIte]
          rw [(isPolicyMeasure_completedPolicy M₂ O).percept_invariant es₀ as₀ hlen₀.symm a₂ a₁]
          have hpol_step : completedPolicy M₂ O (es₀ ++ [a₂]) as₀ =
              completedPolicy M₂ O es₀ as₀ *
                ENNReal.ofReal
                  (stickBreak
                    (fun k => completedProb M₂
                      (encode (es₀.map (fun y => (Fintype.equivFin A₂ y).val),
                        as₀.map (fun x => (Fintype.equivFin A₁ x).val), k)) O)
                    (Fintype.equivFin A₂ a₂)) := by
            have h := completedPolicyFrom_append_singleton M₂ O es₀ [] as₀ a₂
            have htake : as₀.take es₀.length = as₀ := by rw [← hlen₀, List.take_length]
            simpa [completedPolicy, htake] using h
          have hchron_step : completedChronEnv M_env O (as₀ ++ [a₁]) (es₀ ++ [a₂]) =
              completedChronEnv M_env O as₀ es₀ *
                ENNReal.ofReal
                  (stickBreak
                    (fun k => completedProb M_env
                      (encode (as₀, es₀.map (fun y => (Fintype.equivFin A₂ y).val), a₁, k)) O)
                    (Fintype.equivFin A₂ a₂)) := by
            simpa [completedChronEnv] using
              completedChronEnvFrom_append_singleton M_env O [] [] as₀ es₀ hlen₀ a₁ a₂
          rw [hpol_step, hchron_step, hih]
          congr 3
          funext k
          rw [hcomp_eq]
          simp [repack, encodek]
    · simp [opponentAsEnv, hlen, (isChronMeasure_completedChronEnv M_env O).length_ne hlen]
  exact ⟨⟨M_env, henv_eq⟩, henv_eq ▸ reflectiveChronM_dominates O M_env⟩

/-! #### General `n`-Player Chronological Environments & `reflectiveGrainPrior` (`1609.05058` §3) -/

/-- Independent `n`-player joint policy `∏_{j : Fin n} π_j(jas_j ‖ jes_j)` (`1609.05058` §3.1). -/
noncomputable def jointPolicy {n : ℕ} {A E : Type}
    (π : Fin n → List A → List E → ℝ≥0∞)
    (jas : List (Fin n → A)) (jes : List (Fin n → E)) : ℝ≥0∞ :=
  ∏ j : Fin n, π j (jas.map (· j)) (jes.map (· j))

theorem isPolicyMeasure_jointPolicy {n : ℕ} {A E : Type} [Fintype A]
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) :
    IsPolicyMeasure (jointPolicy π) where
  nil := by simp [jointPolicy, fun j => (hπ j).nil]
  percept_invariant jas jes hlen ja je := by
    simp only [jointPolicy, List.map_append, List.map_singleton]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hπ j).percept_invariant (jas.map (· j)) (jes.map (· j)) (by simp [hlen]) (ja j) (je j)
  action_additive jas jes hlen := by
    simp only [jointPolicy, List.map_append, List.map_singleton]
    rw [← Fintype.prod_sum (f := fun j x => π j (jas.map (· j) ++ [x]) (jes.map (· j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (hπ j).action_additive (jas.map (· j)) (jes.map (· j)) (by simp [hlen])

/-- **Player `i`'s Subjective Chronological Environment `subjEnv σ π i`** (`1609.05058` eq. (2)):
marginalizes the multi-agent environment `σ` against the other players' policies `π_{-i}` over all
joint action/percept histories consistent with `(as_i, es_i)`. -/
noncomputable def subjEnv {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    (σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞)
    (π : Fin n → List A → List E → ℝ≥0∞) (i : Fin n)
    (as_i : List A) (es_i : List E) : ℝ≥0∞ :=
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq E := Classical.decEq E
  letI : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
  letI : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
  if as_i.length = es_i.length then
    ∑ jas ∈ words (Fin n → A) as_i.length,
      if jas.map (· i) = as_i then
        ∑ jes ∈ words (Fin n → E) es_i.length,
          if jes.map (· i) = es_i then
            σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
          else 0
      else 0
  else 0

private theorem sum_words_succ_ennreal {α : Type} [Fintype α] [DecidableEq α]
    (t : ℕ) (F : List α → ℝ≥0∞) :
    ∑ w ∈ words α (t + 1), F w = ∑ ws ∈ words α t, ∑ x : α, F (ws ++ [x]) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  rintro ⟨u₁, x₁⟩ - ⟨u₂, x₂⟩ - h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  exact Prod.ext h1 h2

private theorem map_append_singleton_eq_iff {n : ℕ} {α : Type*} (i : Fin n)
    (ws : List (Fin n → α)) (w : Fin n → α) (xs : List α) (x : α) :
    ((ws ++ [w]).map (· i) = xs ++ [x]) ↔ (ws.map (· i) = xs ∧ w i = x) := by
  rw [List.map_append, List.map_singleton]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem subjEnv_step_percept_sum {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] [DecidableEq (Fin n → A)] [DecidableEq (Fin n → E)]
    {σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞} (hσ : IsChronMeasure σ)
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) (i : Fin n)
    {t : ℕ} {as_i : List A} {es_i : List E} {a_i : A}
    {jas : List (Fin n → A)} (hjas_len : jas.length = t) (hjas_eq : jas.map (· i) = as_i)
    (ja : Fin n → A) :
    (∑ x : E,
      if (jas ++ [ja]).map (· i) = as_i ++ [a_i] then
        ∑ jes' ∈ words (Fin n → E) (t + 1),
          if jes'.map (· i) = es_i ++ [x] then
            σ (jas ++ [ja]) jes' *
              ∏ j ∈ Finset.univ.erase i, π j ((jas ++ [ja]).map (· j)) (jes'.map (· j))
          else 0
      else 0) =
    if ja i = a_i then
      ∑ jes ∈ words (Fin n → E) t,
        if jes.map (· i) = es_i then
          σ jas jes *
            ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j))
        else 0
    else 0 := by
  by_cases hjai : ja i = a_i
  · have hcondA : (jas ++ [ja]).map (· i) = as_i ++ [a_i] :=
      (map_append_singleton_eq_iff i jas ja as_i a_i).2 ⟨hjas_eq, hjai⟩
    simp only [hcondA, hjai, ↓reduceIte, sum_words_succ_ennreal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jes hjes => ?_
    have hjes_len : jes.length = t := mem_words.1 hjes
    by_cases hjes_eq : jes.map (· i) = es_i
    · rw [ite_eq_left hjes_eq, Finset.sum_comm]
      have hje_sum : ∀ je : Fin n → E,
          (∑ x : E,
            if (jes ++ [je]).map (· i) = es_i ++ [x] then
              σ (jas ++ [ja]) (jes ++ [je]) *
                ∏ j ∈ Finset.univ.erase i,
                  π j ((jas ++ [ja]).map (· j)) ((jes ++ [je]).map (· j))
            else 0) =
          σ (jas ++ [ja]) (jes ++ [je]) *
            ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j)) := by
        intro je
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (je i))]
        have h0 : ∀ x ∈ Finset.univ.erase (je i),
            (if (jes ++ [je]).map (· i) = es_i ++ [x] then
              σ (jas ++ [ja]) (jes ++ [je]) *
                ∏ j ∈ Finset.univ.erase i,
                  π j ((jas ++ [ja]).map (· j)) ((jes ++ [je]).map (· j))
            else 0) = 0 := by
          intro x hx
          have hne : ¬((jes ++ [je]).map (· i) = es_i ++ [x]) := by
            rw [map_append_singleton_eq_iff]
            rintro ⟨_, heq⟩
            exact (Finset.ne_of_mem_erase hx) heq.symm
          rw [ite_eq_right hne]
        rw [Finset.sum_eq_zero h0, add_zero,
          ite_eq_left ((map_append_singleton_eq_iff i jes je es_i (je i)).2 ⟨hjes_eq, rfl⟩)]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [List.map_append, List.map_singleton]
        exact (hπ j).percept_invariant (jas.map (· j)) (jes.map (· j))
          (by simp [hjas_len, hjes_len]) (ja j) (je j)
      simp only [hje_sum, ← Finset.sum_mul,
        hσ.chron_additive jas jes (hjas_len.trans hjes_len.symm) ja]
    · rw [ite_eq_right hjes_eq]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun je _ => ?_
      have hne : ¬((jes ++ [je]).map (· i) = es_i ++ [x]) := by
        rw [map_append_singleton_eq_iff]; rintro ⟨hc, _⟩; exact hjes_eq hc
      rw [ite_eq_right hne]
  · rw [ite_eq_right hjai]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : ¬((jas ++ [ja]).map (· i) = as_i ++ [a_i]) := by
      rw [map_append_singleton_eq_iff]; rintro ⟨_, hc⟩; exact hjai hc
    rw [ite_eq_right hne]

private theorem subjEnv_step_action_sum {n : ℕ} {A E : Type} [Fintype A] [DecidableEq A]
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) (i : Fin n)
    {jas : List (Fin n → A)} {jes : List (Fin n → E)} (hlen : jas.length = jes.length) (a_i : A) :
    (∑ ja : Fin n → A,
      (if ja i = a_i then (1 : ℝ≥0∞) else 0) *
        ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j))) =
    ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j)) := by
  let g : Fin n → A → ℝ≥0∞ := fun j x =>
    if j = i then (if x = a_i then 1 else 0)
    else π j (jas.map (· j) ++ [x]) (jes.map (· j))
  have hg_prod : ∀ ja : Fin n → A,
      (if ja i = a_i then 1 else 0) *
        (∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j))) =
      ∏ j : Fin n, g j (ja j) := by
    intro ja
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [g]
    · exact Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
  simp only [hg_prod, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hgi : ∑ x : A, g i x = 1 := by simp [g]
  rw [hgi, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte]
  exact (hπ j).action_additive (jas.map (· j)) (jes.map (· j)) (by simp [hlen])

/-- **`subjEnv σ π i` is a proper `IsChronMeasure`** (`1609.05058` §3.1): causal percept
invariance of `π_{-i}` and chronological additivity of `σ` make `subjEnv σ π i` causal in `as_i`. -/
theorem isChronMeasure_subjEnv {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    {σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞} (hσ : IsChronMeasure σ)
    {π : Fin n → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicyMeasure (π j)) (i : Fin n) :
    IsChronMeasure (subjEnv σ π i) where
  nil := by
    simp [subjEnv, words_zero, hσ.nil, fun j => (hπ j).nil]
  length_ne hlen := by simp [subjEnv, hlen]
  chron_additive as_i es_i hlen a_i := by
    let : DecidableEq A := Classical.decEq A
    let : DecidableEq E := Classical.decEq E
    let : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
    let : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
    set t := as_i.length
    have hes_len : es_i.length = t := hlen.symm
    have hstep_len : ∀ e_i : E, (as_i ++ [a_i]).length = (es_i ++ [e_i]).length :=
      fun _ => by simp only [List.length_append, List.length_singleton]; exact congrArg (· + 1) hlen
    change (∑ e_i : E,
        if (as_i ++ [a_i]).length = (es_i ++ [e_i]).length then
          ∑ jas' ∈ words (Fin n → A) (as_i ++ [a_i]).length,
            if jas'.map (· i) = as_i ++ [a_i] then
              ∑ jes' ∈ words (Fin n → E) (es_i ++ [e_i]).length,
                if jes'.map (· i) = es_i ++ [e_i] then
                  σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
                else 0
            else 0
        else 0) =
      if as_i.length = es_i.length then
        ∑ jas ∈ words (Fin n → A) as_i.length,
          if jas.map (· i) = as_i then
            ∑ jes ∈ words (Fin n → E) es_i.length,
              if jes.map (· i) = es_i then
                σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
              else 0
          else 0
      else 0
    rw [ite_eq_left hlen]
    have hlhs_ite : ∀ e_i : E,
        (if (as_i ++ [a_i]).length = (es_i ++ [e_i]).length then
          ∑ jas' ∈ words (Fin n → A) (as_i ++ [a_i]).length,
            if jas'.map (· i) = as_i ++ [a_i] then
              ∑ jes' ∈ words (Fin n → E) (es_i ++ [e_i]).length,
                if jes'.map (· i) = es_i ++ [e_i] then
                  σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
                else 0
            else 0
        else 0) =
        ∑ jas' ∈ words (Fin n → A) (t + 1),
          if jas'.map (· i) = as_i ++ [a_i] then
            ∑ jes' ∈ words (Fin n → E) (t + 1),
              if jes'.map (· i) = es_i ++ [e_i] then
                σ jas' jes' * ∏ j ∈ Finset.univ.erase i, π j (jas'.map (· j)) (jes'.map (· j))
              else 0
          else 0 := by
      intro e_i
      rw [ite_eq_left (hstep_len e_i)]
      simp only [List.length_append, List.length_singleton, hes_len, t]
    simp only [hlhs_ite, hes_len]
    rw [Finset.sum_comm, sum_words_succ_ennreal]
    refine Finset.sum_congr rfl fun jas hjas => ?_
    have hjas_len : jas.length = t := mem_words.1 hjas
    by_cases hjas_eq : jas.map (· i) = as_i
    · rw [ite_eq_left hjas_eq]
      simp only [subjEnv_step_percept_sum hσ hπ i hjas_len hjas_eq]
      have hpush : ∀ ja : Fin n → A,
          (if ja i = a_i then
            ∑ jes ∈ words (Fin n → E) t,
              if jes.map (· i) = es_i then
                σ jas jes *
                  ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j))
              else 0
          else 0) =
          ∑ jes ∈ words (Fin n → E) t,
            if jes.map (· i) = es_i then
              σ jas jes *
                ((if ja i = a_i then 1 else 0) *
                  ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j) ++ [ja j]) (jes.map (· j)))
            else 0 := fun ja => by by_cases hjai : ja i = a_i <;> simp [hjai]
      simp only [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jes hjes => ?_
      have hjes_len : jes.length = t := mem_words.1 hjes
      by_cases hjes_eq : jes.map (· i) = es_i
      · simp only [hjes_eq, ↓reduceIte, ← Finset.mul_sum]
        rw [subjEnv_step_action_sum hπ i (hjas_len.trans hjes_len.symm) a_i]
      · simp [hjes_eq]
    · rw [ite_eq_right hjas_eq]
      refine Finset.sum_eq_zero fun ja _ => Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬((jas ++ [ja]).map (· i) = as_i ++ [a_i]) := by
        rw [map_append_singleton_eq_iff]; rintro ⟨hc, _⟩; exact hjas_eq hc
      rw [ite_eq_right hne]

/-- **Coupled Trajectory Marginal Identity (`1609.05058` §3.1)**:
coupling player `i`'s subjective environment `subjEnv σ π i` with player `i`'s own policy `π i`
yields the exact `i`-th player marginal of the full multi-agent trajectory `dual σ (jointPolicy π)`. -/
theorem dual_subjEnv_eq_marginal {n : ℕ} {A E : Type} [Fintype A] [Fintype E]
    (σ : List (Fin n → A) → List (Fin n → E) → ℝ≥0∞)
    (π : Fin n → List A → List E → ℝ≥0∞) (i : Fin n) (h_i : List (A × E)) :
    letI : DecidableEq (A × E) := Classical.decEq (A × E)
    letI : DecidableEq ((Fin n → A) × (Fin n → E)) := Classical.decEq ((Fin n → A) × (Fin n → E))
    dual (subjEnv σ π i) (π i) h_i =
      ∑ jh ∈ words ((Fin n → A) × (Fin n → E)) h_i.length,
        if jh.map (fun p => (p.1 i, p.2 i)) = h_i then
          dual σ (jointPolicy π) jh
        else 0 := by
  let : DecidableEq A := Classical.decEq A
  let : DecidableEq E := Classical.decEq E
  let : DecidableEq (A × E) := Classical.decEq (A × E)
  let : DecidableEq (Fin n → A) := Classical.decEq (Fin n → A)
  let : DecidableEq (Fin n → E) := Classical.decEq (Fin n → E)
  let : DecidableEq ((Fin n → A) × (Fin n → E)) := Classical.decEq ((Fin n → A) × (Fin n → E))
  have hzip_id : ∀ l : List ((Fin n → A) × (Fin n → E)),
      List.zip (l.map Prod.fst) (l.map Prod.snd) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  set as_i := h_i.map Prod.fst
  set es_i := h_i.map Prod.snd
  have hlen : as_i.length = es_i.length := by simp [as_i, es_i]
  have ht : as_i.length = h_i.length := by simp [as_i]
  have het : es_i.length = h_i.length := by simp [es_i]
  unfold dual subjEnv jointPolicy
  change π i as_i es_i *
      (if as_i.length = es_i.length then
        ∑ jas ∈ words (Fin n → A) as_i.length,
          if jas.map (· i) = as_i then
            ∑ jes ∈ words (Fin n → E) es_i.length,
              if jes.map (· i) = es_i then
                σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
              else 0
          else 0
      else 0) = _
  rw [ite_eq_left hlen, ht, het, Finset.mul_sum]
  have hpush_jas : ∀ jas ∈ words (Fin n → A) h_i.length,
      π i as_i es_i *
        (if jas.map (· i) = as_i then
          ∑ jes ∈ words (Fin n → E) h_i.length,
            if jes.map (· i) = es_i then
              σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j))
            else 0
        else 0) =
      ∑ jes ∈ words (Fin n → E) h_i.length,
        if jas.map (· i) = as_i ∧ jes.map (· i) = es_i then
          π i as_i es_i *
            (σ jas jes * ∏ j ∈ Finset.univ.erase i, π j (jas.map (· j)) (jes.map (· j)))
        else 0 := by
    intro jas _
    by_cases hjas_eq : jas.map (· i) = as_i
    · rw [ite_eq_left hjas_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jes _ => ?_
      by_cases hjes_eq : jes.map (· i) = es_i
      · simp [hjas_eq, hjes_eq]
      · simp [hjes_eq]
    · simp [hjas_eq]
  rw [Finset.sum_congr rfl hpush_jas, ← Finset.sum_product']
  -- Biject `(jas, jes) ∈ words t ×ˢ words t` with `jh = List.zip jas jes ∈ words t`:
  refine Finset.sum_bij (fun p _ => List.zip p.1 p.2)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rw [mem_words, List.length_zip, mem_words.1 h1, mem_words.1 h2, min_self])
    (fun p₁ hp₁ p₂ hp₂ heq => by
      obtain ⟨h1a, h1e⟩ := Finset.mem_product.1 hp₁
      obtain ⟨h2a, h2e⟩ := Finset.mem_product.1 hp₂
      have hl1 : p₁.1.length = p₁.2.length := (mem_words.1 h1a).trans (mem_words.1 h1e).symm
      have hl2 : p₂.1.length = p₂.2.length := (mem_words.1 h2a).trans (mem_words.1 h2e).symm
      have hfst : (List.zip p₁.1 p₁.2).map Prod.fst = (List.zip p₂.1 p₂.2).map Prod.fst :=
        congrArg (List.map Prod.fst) heq
      have hsnd : (List.zip p₁.1 p₁.2).map Prod.snd = (List.zip p₂.1 p₂.2).map Prod.snd :=
        congrArg (List.map Prod.snd) heq
      rw [List.map_fst_zip hl1.le, List.map_fst_zip hl2.le] at hfst
      rw [List.map_snd_zip hl1.ge, List.map_snd_zip hl2.ge] at hsnd
      exact Prod.ext hfst hsnd)
    (fun jh hjh => by
      refine ⟨(jh.map Prod.fst, jh.map Prod.snd), ?_, hzip_id jh⟩
      exact Finset.mem_product.2 ⟨mem_words.2 (by simp [mem_words.1 hjh]),
        mem_words.2 (by simp [mem_words.1 hjh])⟩)
    (fun ⟨jas, jes⟩ hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have hl : jas.length = jes.length := (mem_words.1 h1).trans (mem_words.1 h2).symm
      have hzfst : (List.zip jas jes).map Prod.fst = jas := List.map_fst_zip hl.le
      have hzsnd : (List.zip jas jes).map Prod.snd = jes := List.map_snd_zip hl.ge
      have hcond_iff : (List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i ↔
          (jas.map (· i) = as_i ∧ jes.map (· i) = es_i) := by
        constructor
        · intro heq
          have hf := congrArg (List.map Prod.fst) heq
          have hs := congrArg (List.map Prod.snd) heq
          simp only [List.map_map] at hf hs
          have hf' : (List.zip jas jes).map (Prod.fst ∘ fun p : (Fin n → A) × (Fin n → E) => (p.1 i, p.2 i)) =
              ((List.zip jas jes).map Prod.fst).map (· i) := by
            rw [List.map_map]; rfl
          have hs' : (List.zip jas jes).map (Prod.snd ∘ fun p : (Fin n → A) × (Fin n → E) => (p.1 i, p.2 i)) =
              ((List.zip jas jes).map Prod.snd).map (· i) := by
            rw [List.map_map]; rfl
          rw [hf', hzfst] at hf
          rw [hs', hzsnd] at hs
          exact ⟨hf, hs⟩
        · rintro ⟨ha_eq, he_eq⟩
          apply List.ext_getElem
          · simp [mem_words.1 h1, mem_words.1 h2]
          · intro k hk1 hk2
            have hk_jas : k < jas.length := by rw [mem_words.1 h1]; exact hk2
            have hk_jes : k < jes.length := by rw [mem_words.1 h2]; exact hk2
            have hka : jas[k] i = h_i[k].1 := by
              have := congrArg (fun l => l[k]?) ha_eq
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk_jas,
                List.getElem?_eq_getElem hk2, as_i, Option.map_some, Option.some.injEq] at this
              exact this
            have hke : jes[k] i = h_i[k].2 := by
              have := congrArg (fun l => l[k]?) he_eq
              simp only [List.getElem?_map, List.getElem?_eq_getElem hk_jes,
                List.getElem?_eq_getElem hk2, es_i, Option.map_some, Option.some.injEq] at this
              exact this
            simp only [List.getElem_map, List.getElem_zip]
            exact Prod.ext hka hke
      by_cases hboth : jas.map (· i) = as_i ∧ jes.map (· i) = es_i
      · have hzip_eq : (List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i :=
          hcond_iff.2 hboth
        rw [ite_eq_left hboth, ite_eq_left hzip_eq, hzfst, hzsnd,
          ← hboth.1, ← hboth.2,
          ← Finset.mul_prod_erase Finset.univ (fun j => π j (jas.map (· j)) (jes.map (· j)))
            (Finset.mem_univ i)]
        ring
      · have hzip_ne : ¬((List.zip jas jes).map (fun p => (p.1 i, p.2 i)) = h_i) :=
          fun hc => hboth (hcond_iff.1 hc)
        rw [ite_eq_right hboth, ite_eq_right hzip_ne])

/-- Multi-agent `O`-completed chronological environment over `(Fin n → A, Fin n → E)` indexed via
`Fintype.equivFin` (`1609.05058` §3.2). -/
noncomputable def completedJointEnvFrom {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    List (Fin n → A) → List (Fin n → E) → List (Fin n → A) → List (Fin n → E) → ℝ≥0∞
  | _, _, [], [] => 1
  | preA, preE, ja :: jas, je :: jes =>
    ENNReal.ofReal
      (stickBreak
        (fun k => completedProb M
          (encode (preA.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
            preE.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
            (Fintype.equivFin (Fin n → A) ja).val, k)) O)
        (Fintype.equivFin (Fin n → E) je)) *
      completedJointEnvFrom M O (preA ++ [ja]) (preE ++ [je]) jas jes
  | _, _, _, _ => 0

noncomputable def completedJointEnv {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ)
    (jas : List (Fin n → A)) (jes : List (Fin n → E)) : ℝ≥0∞ :=
  completedJointEnvFrom M O [] [] jas jes

private theorem completedJointEnvFrom_length_ne {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    ∀ (preA : List (Fin n → A)) (preE : List (Fin n → E))
      (jas : List (Fin n → A)) (jes : List (Fin n → E)),
      jas.length ≠ jes.length → completedJointEnvFrom M O preA preE jas jes = 0
  | _, _, [], [] => fun h => absurd rfl h
  | _, _, [], _ :: _ => fun _ => rfl
  | _, _, _ :: _, [] => fun _ => rfl
  | preA, preE, ja :: jas, je :: jes => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [completedJointEnvFrom,
      completedJointEnvFrom_length_ne M O (preA ++ [ja]) (preE ++ [je]) jas jes (by omega)]

private theorem completedJointEnvFrom_append_singleton {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    ∀ (preA : List (Fin n → A)) (preE : List (Fin n → E))
      (jas : List (Fin n → A)) (jes : List (Fin n → E)),
      jas.length = jes.length → ∀ (ja : Fin n → A) (je : Fin n → E),
      completedJointEnvFrom M O preA preE (jas ++ [ja]) (jes ++ [je]) =
        completedJointEnvFrom M O preA preE jas jes *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode ((preA ++ jas).map (fun x => (Fintype.equivFin (Fin n → A) x).val),
                  (preE ++ jes).map (fun y => (Fintype.equivFin (Fin n → E) y).val),
                  (Fintype.equivFin (Fin n → A) ja).val, k)) O)
              (Fintype.equivFin (Fin n → E) je))
  | _, _, [], [], _, _, _ => by simp [completedJointEnvFrom]
  | preA, preE, ja₀ :: jas, je₀ :: jes, hlen, ja, je => by
    simp only [List.length_cons] at hlen
    have ih := completedJointEnvFrom_append_singleton M O (preA ++ [ja₀]) (preE ++ [je₀])
      jas jes (by omega) ja je
    simp only [List.cons_append, completedJointEnvFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isChronMeasure_completedJointEnv {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    IsChronMeasure (completedJointEnv (n := n) (A := A) (E := E) M O) where
  nil := rfl
  length_ne hlen := completedJointEnvFrom_length_ne M O [] [] _ _ hlen
  chron_additive jas jes hlen ja := by
    have happ : ∀ je : Fin n → E, completedJointEnv M O (jas ++ [ja]) (jes ++ [je]) =
        completedJointEnv M O jas jes *
          ENNReal.ofReal
            (stickBreak
              (fun k => completedProb M
                (encode (jas.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
                  jes.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
                  (Fintype.equivFin (Fin n → A) ja).val, k)) O)
              (Fintype.equivFin (Fin n → E) je)) := by
      intro je
      simpa [completedJointEnv] using
        completedJointEnvFrom_append_singleton M O [] [] jas jes hlen ja je
    simp only [happ, ← Finset.mul_sum]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (jas.map (fun x => (Fintype.equivFin (Fin n → A) x).val),
          jes.map (fun y => (Fintype.equivFin (Fin n → E) y).val),
          (Fintype.equivFin (Fin n → A) ja).val, k)) O
    have hsum1 : ∑ je : Fin n → E,
        ENNReal.ofReal (stickBreak f (Fintype.equivFin (Fin n → E) je)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => stickBreak_nonneg f _)]
      have hbij : ∑ je : Fin n → E, stickBreak f (Fintype.equivFin (Fin n → E) je) =
          ∑ k : Fin (Fintype.card (Fin n → E)), stickBreak f k :=
        Fintype.sum_equiv (Fintype.equivFin (Fin n → E)) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum1, mul_one]

/-- **Multi-Agent `O`-Reflective Grain-of-Truth Prior (`reflectiveGrainPrior`, `1609.05058` §3.2)**:
countable Bayesian mixture over all `(c_σ : Code)` and `(c_π : Fin n → Code)` (including partial /
non-halting machines completed by `completedProb`) of player `i`'s subjective environment
`subjEnv (completedJointEnv c_σ O) (fun j => completedPolicy (c_π j) O) i`. -/
noncomputable def reflectiveGrainPrior (n : ℕ) (A E : Type)
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) (as_i : List A) (es_i : List E) : ℝ≥0∞ :=
  ∑' m : ℕ,
    let codes := (decode (α := List ℕ) m).getD []
    let c_σ := ofNat Code (codes.getD 0 0)
    let c_π : Fin n → Code := fun j => ofNat Code (codes.getD (j.val + 1) 0)
    reflectiveWeight m *
      subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ O)
        (fun j => completedPolicy (c_π j) O) i as_i es_i

theorem isChronMeasure_reflectiveGrainPrior (n : ℕ) (A E : Type)
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) :
    IsChronMeasure (reflectiveGrainPrior n A E O i) where
  nil := by
    have hterm : ∀ m : ℕ,
        subjEnv
          (completedJointEnv (n := n) (A := A) (E := E)
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD 0 0)) O)
          (fun j => completedPolicy
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD (j.val + 1) 0)) O)
          i [] [] = 1 := fun m =>
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).nil
    simp only [reflectiveGrainPrior, hterm, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    have hterm : ∀ m : ℕ,
        subjEnv
          (completedJointEnv (n := n) (A := A) (E := E)
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD 0 0)) O)
          (fun j => completedPolicy
            (ofNat Code (((decode (α := List ℕ) m).getD []).getD (j.val + 1) 0)) O)
          i _ _ = 0 := fun m =>
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).length_ne hlen
    simp only [reflectiveGrainPrior, hterm, mul_zero, tsum_zero]
  chron_additive as_i es_i hlen a_i := by
    simp only [reflectiveGrainPrior]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun m => ?_
    rw [← Finset.mul_sum,
      (isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ O)
        (fun j => isPolicyMeasure_completedPolicy _ O) i).chron_additive as_i es_i hlen a_i]

/-- **`n`-Player Reflective Grain-of-Truth Theorem (`1609.05058` Theorem 4)**:
for *every* `O`-completed multi-agent environment `completedJointEnv c_σ O` and *every* profile of
`O`-completed policies `fun j => completedPolicy (c_π j) O` (including `O`-reflective Bayesian /
Thompson agents that simulate one another), `reflectiveGrainPrior n A E O i` multiplicatively
dominates player `i`'s exact subjective environment with positive prior weight. -/
theorem grain_of_truth_in_reflectiveGrainPrior {n : ℕ} {A E : Type}
    [Fintype A] [Nonempty A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (i : Fin n) (c_σ : Code) (c_π : Fin n → Code) :
    ChronDominates (reflectiveGrainPrior n A E O i)
      (subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ O)
        (fun j => completedPolicy (c_π j) O) i) := by
  let L : List ℕ := encode c_σ :: (List.finRange n).map (fun j => encode (c_π j))
  let m₀ : ℕ := encode L
  refine ⟨reflectiveWeight m₀, pow_ne_zero _ (by simp), by simp [reflectiveWeight],
    fun as_i es_i => ?_⟩
  have hle := le_tsum
    (fun m : ℕ =>
      let codes := (decode (α := List ℕ) m).getD []
      let c_σ' := ofNat Code (codes.getD 0 0)
      let c_π' : Fin n → Code := fun j => ofNat Code (codes.getD (j.val + 1) 0)
      reflectiveWeight m *
        subjEnv (completedJointEnv (n := n) (A := A) (E := E) c_σ' O)
          (fun j => completedPolicy (c_π' j) O) i as_i es_i)
    m₀
  have hdec : (decode (α := List ℕ) m₀).getD [] = L := by simp [m₀]
  have hc0 : ofNat Code (L.getD 0 0) = c_σ := by simp [L, ofNat_encode]
  have hcj : ∀ j : Fin n, ofNat Code (L.getD (j.val + 1) 0) = c_π j := by
    intro j
    have hj_len : j.val < ((List.finRange n).map (fun k => encode (c_π k))).length := by
      simp [j.isLt]
    have hget : L.getD (j.val + 1) 0 = encode (c_π j) := by
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hj_len, List.getElem_map, List.getElem_finRange,
        Option.getD_some]
      exact congrArg (fun k => encode (c_π k)) (Fin.ext rfl)
    rw [hget, ofNat_encode]
  dsimp only at hle
  rw [hdec, hc0] at hle
  simpa only [reflectiveGrainPrior, hcj] using hle

/-! #### Simultaneous-Move Regret, Asymptotic `ε`-Nash, and Merging Along Play (`1609.05058` §4) -/

/-- A chronological environment `ν` is **simultaneous-move** when the step-`(t + 1)` percept
(the opponents' round-`(t + 1)` action profile) does not causally depend on player `i`'s
simultaneous round-`(t + 1)` action `a`. -/
def IsSimultaneousEnv {A E : Type*} (ν : List A → List E → ℝ≥0∞) : Prop :=
  ∀ (as : List A) (es : List E), as.length = es.length →
    ∀ (a a' : A) (e : E), ν (as ++ [a]) (es ++ [e]) = ν (as ++ [a']) (es ++ [e])

theorem isSimultaneousEnv_opponentAsEnv {A₁ A₂ : Type*} [Fintype A₂]
    {π₂ : List A₂ → List A₁ → ℝ≥0∞}
    (hπ₂ : IsPolicy π₂) : IsSimultaneousEnv (opponentAsEnv π₂) := by
  intro as es hlen a a' e
  have h1 : (as ++ [a]).length = (es ++ [e]).length := by simp [hlen]
  have h2 : (as ++ [a']).length = (es ++ [e]).length := by simp [hlen]
  simp only [opponentAsEnv, h1, h2, ↓reduceIte]
  rw [hπ₂.percept_invariant es as hlen.symm e a, hπ₂.percept_invariant es as hlen.symm e a']

/-- Mixture of simultaneous-move opponent policies `completedPolicy (ofNat Code k) O` viewed as a
simultaneous-move Bayesian prior for Player 1. -/
noncomputable def reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁]
    (O : Query → ℝ) (as : List A₁) (es : List A₂) : ℝ≥0∞ :=
  ∑' k : ℕ, reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es

theorem isChronMeasure_reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) :
    IsChronMeasure (reflectiveOpponentPrior A₁ A₂ O) where
  nil := by
    simp only [reflectiveOpponentPrior,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy _ O)).nil, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    simp only [reflectiveOpponentPrior,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy _ O)).length_ne hlen,
      mul_zero, tsum_zero]
  chron_additive as es hlen a := by
    simp only [reflectiveOpponentPrior]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun k => ?_
    rw [← Finset.mul_sum,
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy (ofNat Code k) O)).chron_additive
        as es hlen a]

theorem isSimultaneousEnv_reflectiveOpponentPrior (A₁ A₂ : Type)
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) :
    IsSimultaneousEnv (reflectiveOpponentPrior A₁ A₂ O) := by
  intro as es hlen a a' e
  simp only [reflectiveOpponentPrior]
  refine tsum_congr fun k => ?_
  congr 1
  exact isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy (ofNat Code k) O).isPolicy
    as es hlen a a' e

theorem reflectiveOpponentPrior_dominates {A₁ A₂ : Type}
    [Fintype A₂] [Nonempty A₂] [Fintype A₁] (O : Query → ℝ) (M₂ : Code) :
    ChronDominates (reflectiveOpponentPrior A₁ A₂ O)
      (opponentAsEnv (completedPolicy M₂ O)) := by
  refine ⟨(2⁻¹ : ℝ≥0∞) ^ (encode M₂ + 1), pow_ne_zero _ (by simp), by simp, fun as es => ?_⟩
  have h := le_tsum
    (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
    (encode M₂)
  simpa [reflectiveOpponentPrior, reflectiveWeight, ofNat_encode] using h

/-- Predicted conditional probability of percept `e : E` after history `h : List (A × E)` under a
simultaneous-move chronological distribution `ν` (evaluated at a canonical action `a₀ : A`). -/
noncomputable def simStepCond {A E : Type} [Nonempty A]
    (ν : List A → List E → ℝ≥0∞) (h : List (A × E)) (e : E) : ℝ :=
  (ν (h.map Prod.fst ++ [Classical.arbitrary A]) (h.map Prod.snd ++ [e])).toReal /
    (ν (h.map Prod.fst) (h.map Prod.snd)).toReal

/-- Expected stage-game payoff of action `a' : A` against `ν`'s predicted opponent distribution at `h`. -/
noncomputable def stageExpectedPayoff {A E : Type} [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (ν : List A → List E → ℝ≥0∞) (h : List (A × E)) (a' : A) : ℝ :=
  ∑ e : E, simStepCond ν h e * u a' e

/-- A causal policy `π` is **stage-game Bayesian optimal** for `(u, ξ)` when at every history `h`
of positive `(dual ξ π)`-mass, `π`'s conditional action distribution achieves at least the stage
expected payoff of every pure action `a' : A` under `ξ`. -/
def IsStageBayesOptimal {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (ξ π : List A → List E → ℝ≥0∞) : Prop :=
  ∀ (h : List (A × E)), 0 < (dual ξ π h).toReal →
    ∀ a' : A,
      stageExpectedPayoff u ξ h a' ≤
        ∑ a : A,
          ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
            (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
          stageExpectedPayoff u ξ h a

/-- True stage-game regret of policy `π` against simultaneous-move environment `μ` at history `h`:
`max_{a' : A} U_μ(a', h) - E_{a ~ π(·|h)}[U_μ(a, h)]` on positive-`(dual μ π)` histories, `0` otherwise. -/
noncomputable def stageRegret {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (μ π : List A → List E → ℝ≥0∞) (h : List (A × E)) : ℝ :=
  if 0 < (dual μ π h).toReal then
    (Finset.univ.sup' Finset.univ_nonempty fun a' : A => stageExpectedPayoff u μ h a') -
      ∑ a : A,
        ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
        stageExpectedPayoff u μ h a
  else 0

theorem stageRegret_nonneg {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (u : A → E → ℝ) (μ : List A → List E → ℝ≥0∞) {π : List A → List E → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) (h : List (A × E)) :
    0 ≤ stageRegret u μ π h := by
  unfold stageRegret
  split_ifs with hpos
  · have hlen : (h.map Prod.fst).length = (h.map Prod.snd).length := by simp
    have hπ_pos : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal := by
      unfold dual at hpos
      rw [ENNReal.toReal_mul] at hpos
      by_contra hc
      have h0 : (π (h.map Prod.fst) (h.map Prod.snd)).toReal = 0 :=
        le_antisymm (not_lt.1 hc) ENNReal.toReal_nonneg
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hsum_w : ∑ a : A,
        (π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal = 1 := by
      rw [← Finset.sum_div,
        ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
        hπ.action_additive _ _ hlen, div_self hπ_pos.ne']
    set M := Finset.univ.sup' Finset.univ_nonempty fun a' : A => stageExpectedPayoff u μ h a'
    have hle : ∑ a : A,
        ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
          (π (h.map Prod.fst) (h.map Prod.snd)).toReal) *
        stageExpectedPayoff u μ h a ≤ M := by
      calc _ ≤ ∑ a : A,
            ((π (h.map Prod.fst ++ [a]) (h.map Prod.snd)).toReal /
              (π (h.map Prod.fst) (h.map Prod.snd)).toReal) * M :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun a' : A => stageExpectedPayoff u μ h a') (Finset.mem_univ a))
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = M := by rw [← Finset.sum_mul, hsum_w, one_mul]
    linarith
  · exact le_rfl

/-- **Exact Simultaneous-Move `ℓ¹` Factorization**: on any history `h` with `(dual μ π h).toReal > 0`
and `(dual ξ π h).toReal > 0`, the one-step coupled `blockL1Dist` equals `∑ e, |P_μ(e|h) - P_ξ(e|h)|`
because `∑ a, π(a|h) = 1` factors out cleanly. -/
theorem blockL1Dist_dual_simultaneous_eq {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ_sim : IsSimultaneousEnv μ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π)
    {h : List (A × E)}
    (hμ_pos : 0 < (dual μ π h).toReal) (hξ_pos : 0 < (dual ξ π h).toReal) :
    blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 =
      ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| := by
  set as := h.map Prod.fst
  set es := h.map Prod.snd
  have hlen : as.length = es.length := by simp [as, es]
  -- Extract positivity of `π as es`, `μ as es`, and `ξ as es`:
  have hπ_ne : (π as es).toReal ≠ 0 := by
    intro hc; unfold dual at hμ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hμ_pos
  have hμ_ne : (μ as es).toReal ≠ 0 := by
    intro hc; unfold dual at hμ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hμ_pos
  have hξ_ne : (ξ as es).toReal ≠ 0 := by
    intro hc; unfold dual at hξ_pos; simp [as, es, ENNReal.toReal_mul, hc] at hξ_pos
  have hw_sum : ∑ a : A, (π (as ++ [a]) es).toReal / (π as es).toReal = 1 := by
    rw [← Finset.sum_div,
      ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
      hπ.action_additive as es hlen, div_self hπ_ne]
  -- Rewrite `words (A × E) 1` as `(a, e) ∈ A × E` via `Finset.sum_bij`:
  have hw1_sum :
      blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 =
      ∑ a : A, ∑ e : E,
        |condProb (fun x => (dual μ π x).toReal) h [(a, e)] -
          condProb (fun x => (dual ξ π x).toReal) h [(a, e)]| := by
    rw [blockL1Dist, ← Fintype.sum_prod_type
      (f := fun p : A × E =>
        |condProb (fun x => (dual μ π x).toReal) h [p] -
          condProb (fun x => (dual ξ π x).toReal) h [p]|)]
    symm
    refine Finset.sum_bij (fun (p : A × E) _ => [p])
      (fun p _ => by simp)
      (fun p₁ _ p₂ _ heq => by simpa using heq)
      (fun l hl => by
        rw [mem_words] at hl
        rcases l with _ | ⟨p, _ | _⟩
        · simp at hl
        · exact ⟨p, Finset.mem_univ p, rfl⟩
        · simp at hl)
      (fun _ _ => rfl)
  rw [hw1_sum]
  -- Show each `(a, e)` term factors as `(π(a|h)) * |simStepCond μ h e - simStepCond ξ h e|`:
  have hterm : ∀ (a : A) (e : E),
      |condProb (fun x => (dual μ π x).toReal) h [(a, e)] -
        condProb (fun x => (dual ξ π x).toReal) h [(a, e)]| =
      ((π (as ++ [a]) es).toReal / (π as es).toReal) *
        |simStepCond μ h e - simStepCond ξ h e| := by
    intro a e
    have hc_μ : condProb (fun x => (dual μ π x).toReal) h [(a, e)] =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) * simStepCond μ h e := by
      simp only [condProb, dual, List.map_append, List.map_singleton, simStepCond]
      change (π (as ++ [a]) (es ++ [e]) * μ (as ++ [a]) (es ++ [e])).toReal /
          (π as es * μ as es).toReal =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) *
          ((μ (as ++ [Classical.arbitrary A]) (es ++ [e])).toReal / (μ as es).toReal)
      rw [hπ.percept_invariant as es hlen a e,
        hμ_sim as es hlen a (Classical.arbitrary A) e,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      field_simp
    have hc_ξ : condProb (fun x => (dual ξ π x).toReal) h [(a, e)] =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) * simStepCond ξ h e := by
      simp only [condProb, dual, List.map_append, List.map_singleton, simStepCond]
      change (π (as ++ [a]) (es ++ [e]) * ξ (as ++ [a]) (es ++ [e])).toReal /
          (π as es * ξ as es).toReal =
        ((π (as ++ [a]) es).toReal / (π as es).toReal) *
          ((ξ (as ++ [Classical.arbitrary A]) (es ++ [e])).toReal / (ξ as es).toReal)
      rw [hπ.percept_invariant as es hlen a e,
        hξ_sim as es hlen a (Classical.arbitrary A) e,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      field_simp
    rw [hc_μ, hc_ξ, ← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp only [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum, one_mul]

private theorem stageRegret_le_two_mul_blockL1Dist {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {u : A → E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu_bdd : ∀ a e, |u a e| ≤ B)
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ_sim : IsSimultaneousEnv μ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π) (hopt : IsStageBayesOptimal u ξ π)
    {c : ℝ} (hc : 0 < c)
    (hdom_dual : ∀ h : List (A × E), c * (dual μ π h).toReal ≤ (dual ξ π h).toReal)
    (h : List (A × E)) :
    stageRegret u μ π h ≤
      2 * B * blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h 1 := by
  by_cases hpos : 0 < (dual μ π h).toReal
  · have hξ_pos : 0 < (dual ξ π h).toReal := (mul_pos hc hpos).trans_le (hdom_dual h)
    rw [blockL1Dist_dual_simultaneous_eq hμ_sim hξ_sim hπ hpos hξ_pos]
    set L1 := ∑ e : E, |simStepCond μ h e - simStepCond ξ h e|
    have hpay_diff : ∀ a' : A,
        |stageExpectedPayoff u μ h a' - stageExpectedPayoff u ξ h a'| ≤ B * L1 := by
      intro a'
      simp only [stageExpectedPayoff, ← Finset.sum_sub_distrib, ← sub_mul]
      calc |∑ e : E, (simStepCond μ h e - simStepCond ξ h e) * u a' e|
          ≤ ∑ e : E, |(simStepCond μ h e - simStepCond ξ h e) * u a' e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| * |u a' e| :=
            Finset.sum_congr rfl fun e _ => abs_mul _ _
        _ ≤ ∑ e : E, |simStepCond μ h e - simStepCond ξ h e| * B :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hu_bdd a' e) (abs_nonneg _)
        _ = B * L1 := by rw [← Finset.sum_mul, mul_comm]
    set as := h.map Prod.fst
    set es := h.map Prod.snd
    have hlen : as.length = es.length := by simp [as, es]
    have hπ_ne : (π as es).toReal ≠ 0 := by
      intro hc'; unfold dual at hpos; simp [as, es, ENNReal.toReal_mul, hc'] at hpos
    let w : A → ℝ := fun a => (π (as ++ [a]) es).toReal / (π as es).toReal
    have hw_nn : ∀ a, 0 ≤ w a := fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hw_sum : ∑ a : A, w a = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div,
        ← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top hlen a),
        hπ.action_additive as es hlen, div_self hπ_ne]
    have hpol_diff :
        ∑ a : A, w a * stageExpectedPayoff u ξ h a -
          ∑ a : A, w a * stageExpectedPayoff u μ h a ≤ B * L1 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ a : A, (w a * stageExpectedPayoff u ξ h a - w a * stageExpectedPayoff u μ h a)
          = ∑ a : A, w a * (stageExpectedPayoff u ξ h a - stageExpectedPayoff u μ h a) :=
            Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm
        _ ≤ ∑ a : A, w a * (B * L1) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (by linarith [(neg_le_abs _).trans (hpay_diff a)]) (hw_nn a)
        _ = B * L1 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    unfold stageRegret
    rw [ite_eq_left hpos, sub_le_iff_le_add']
    refine Finset.sup'_le _ _ fun a' _ => ?_
    have h1 : stageExpectedPayoff u μ h a' ≤ stageExpectedPayoff u ξ h a' + B * L1 := by
      linarith [(le_abs_self _).trans (hpay_diff a')]
    have h2 : stageExpectedPayoff u ξ h a' ≤ ∑ a : A, w a * stageExpectedPayoff u ξ h a :=
      hopt h hξ_pos a'
    change stageExpectedPayoff u μ h a' ≤
      (∑ a : A, w a * stageExpectedPayoff u μ h a) + 2 * B * L1
    linarith
  · unfold stageRegret
    rw [ite_eq_right hpos]
    exact mul_nonneg (mul_nonneg zero_le_two hB0) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- **Kalai–Lehrer / Grain-of-Truth Cumulative Squared Regret Bound (`1609.05058` §§1, 4)**:
In any simultaneous-move repeated game with stage payoff `|u a e| ≤ B` (`0 ≤ B`), if player `i`'s
prior `ξ` dominates the true opponent environment `μ` (`c * μ ≤ ξ` with `0 < c`) and player `i`
plays a stage-game Bayesian best-response policy `π`, then across *every* horizon `T : ℕ`,
`∑_{t < T} E[stageRegret_t^2] ≤ 8 * B^2 * log (1 / c)`. -/
theorem kalai_lehrer_repeated_game_regret_le {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {u : A → E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu_bdd : ∀ a e, |u a e| ≤ B)
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hμ_sim : IsSimultaneousEnv μ)
    (hξ : IsChronSemimeasure ξ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π) (hopt : IsStageBayesOptimal u ξ π)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ as es, c * (μ as es).toReal ≤ (ξ as es).toReal)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 ≤
      8 * B ^ 2 * Real.log (1 / c) := by
  have hdual_μ : IsSeqMeasure (fun h => (dual μ π h).toReal) := by
    have hm := isMeasure_dual hμ hπ
    refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [hm.nil], fun h => ?_⟩
    have hf : ∀ p : A × E, dual μ π (h ++ [p]) ≠ ⊤ := fun p => hm.isSemimeasure.ne_top (h ++ [p])
    rw [← ENNReal.toReal_sum (fun p _ => hf p), hm.additive h]
  have hdual_ξ : IsSeqSemimeasure (fun h => (dual ξ π h).toReal) := by
    have hs := isSemimeasure_dual hξ hπ.isPolicy
    refine ⟨fun _ => ENNReal.toReal_nonneg, ?_, fun h => ?_⟩
    · exact ENNReal.toReal_mono ENNReal.one_ne_top hs.nil_le |>.trans_eq ENNReal.toReal_one
    · have hf : ∀ p : A × E, dual ξ π (h ++ [p]) ≠ ⊤ := fun p => hs.ne_top (h ++ [p])
      rw [← ENNReal.toReal_sum (fun p _ => hf p)]
      exact ENNReal.toReal_mono (hs.ne_top h) (hs.superadditive h Finset.univ)
  have hdom_dual : ∀ h : List (A × E), c * (dual μ π h).toReal ≤ (dual ξ π h).toReal := by
    intro h
    simp only [dual, ENNReal.toReal_mul]
    calc c * ((π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (μ (h.map Prod.fst) (h.map Prod.snd)).toReal)
        = (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (c * (μ (h.map Prod.fst) (h.map Prod.snd)).toReal) := by ring
      _ ≤ (π (h.map Prod.fst) (h.map Prod.snd)).toReal *
            (ξ (h.map Prod.fst) (h.map Prod.snd)).toReal :=
          mul_le_mul_of_nonneg_left (hdom _ _) ENNReal.toReal_nonneg
  have hreg_le := stageRegret_le_two_mul_blockL1Dist hB0 hu_bdd hμ_sim hξ_sim hπ hopt hc hdom_dual
  -- Square and sum across `t < T` using `sum_expectedSqBlockDist_le` with `k = 1`:
  have hsq_step : ∀ t : ℕ,
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 ≤
      4 * B ^ 2 * expectedSqBlockDist
        (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 := by
    intro t
    rw [expectedSqBlockDist, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have hsq : stageRegret u μ π h ^ 2 ≤
        (2 * B * blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1) ^ 2 :=
      pow_le_pow_left₀ (stageRegret_nonneg u μ hπ h) (hreg_le h) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (ENNReal.toReal_nonneg (a := dual μ π h))
    linarith [show (dual μ π h).toReal *
        (2 * B * blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1) ^ 2 =
      4 * B ^ 2 * ((dual μ π h).toReal *
        blockL1Dist (fun x => (dual μ π x).toReal)
          (fun x => (dual ξ π x).toReal) h 1 ^ 2) by ring]
  have hpinsker := sum_expectedSqBlockDist_le hdual_μ hdual_ξ hc hdom_dual T 1
  calc ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2
      ≤ ∑ t ∈ Finset.range T,
          4 * B ^ 2 * expectedSqBlockDist
            (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 :=
        Finset.sum_le_sum fun t _ => hsq_step t
    _ = 4 * B ^ 2 * ∑ t ∈ Finset.range T,
          expectedSqBlockDist
            (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) t 1 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * B ^ 2 * (2 * (1 : ℕ) * Real.log (1 / c)) :=
        mul_le_mul_of_nonneg_left hpinsker (by positivity)
    _ = 8 * B ^ 2 * Real.log (1 / c) := by push_cast; ring

/-- **Finite `ε`-Best-Response Violation Bound Across All Horizons (`1609.05058` Theorem 1)**:
for any `ε > 0`, the expected number of rounds `t < T` at which `stageRegret u μ π h > ε` is
uniformly bounded by `(8 * B^2 * log (1 / c)) / ε^2` for all `T : ℕ`. -/
theorem sum_prob_not_epsBestResponse_le {A E : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype E] [DecidableEq E]
    {u : A → E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hu_bdd : ∀ a e, |u a e| ≤ B)
    {μ ξ π : List A → List E → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hμ_sim : IsSimultaneousEnv μ)
    (hξ : IsChronSemimeasure ξ) (hξ_sim : IsSimultaneousEnv ξ)
    (hπ : IsPolicyMeasure π) (hopt : IsStageBayesOptimal u ξ π)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ as es, c * (μ as es).toReal ≤ (ξ as es).toReal)
    {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    ∑ t ∈ Finset.range T,
      ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
        (dual μ π h).toReal ≤
      (8 * B ^ 2 * Real.log (1 / c)) / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ hε2]
  have hmarkov : ∀ t : ℕ,
      (∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
        (dual μ π h).toReal) * ε ^ 2 ≤
      ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 := by
    intro t
    rw [Finset.sum_mul]
    calc ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
          (dual μ π h).toReal * ε ^ 2
        ≤ ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
            (dual μ π h).toReal * stageRegret u μ π h ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hgt : ε < stageRegret u μ π h := (Finset.mem_filter.1 hh).2
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hgt.le 2) ENNReal.toReal_nonneg
      _ ≤ ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  calc (∑ t ∈ Finset.range T,
        ∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
          (dual μ π h).toReal) * ε ^ 2
      = ∑ t ∈ Finset.range T,
          (∑ h ∈ (words (A × E) t).filter (fun h => ε < stageRegret u μ π h),
            (dual μ π h).toReal) * ε ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ t ∈ Finset.range T,
          ∑ h ∈ words (A × E) t, (dual μ π h).toReal * stageRegret u μ π h ^ 2 :=
        Finset.sum_le_sum fun t _ => hmarkov t
    _ ≤ 8 * B ^ 2 * Real.log (1 / c) :=
        kalai_lehrer_repeated_game_regret_le hB0 hu_bdd hμ hμ_sim hξ hξ_sim hπ hopt hc hdom T

/-- **Mutual Reflective Grain-of-Truth & Simultaneous Regret Convergence (`1609.05058` Theorems 1 & 4)**:
When two `O`-reflective agents `(M₁, M₂ : Code)` interact in any repeated simultaneous-move game
`(u₁, u₂)` with bounded payoffs `≤ B` by playing stage-game Bayesian best responses under
`reflectiveOpponentPrior`, *both* agents assign positive prior weight to each other's exact
reflective policies and achieve simultaneously bounded cumulative squared regret across all time `T`. -/
theorem reflective_grain_of_truth {A₁ A₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Nonempty A₁]
    [Fintype A₂] [DecidableEq A₂] [Nonempty A₂]
    (O : Query → ℝ) (M₁ M₂ : Code)
    {u₁ : A₁ → A₂ → ℝ} {u₂ : A₂ → A₁ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hu₁ : ∀ a₁ a₂, |u₁ a₁ a₂| ≤ B) (hu₂ : ∀ a₂ a₁, |u₂ a₂ a₁| ≤ B)
    (hopt₁ : IsStageBayesOptimal u₁ (reflectiveOpponentPrior A₁ A₂ O) (completedPolicy M₁ O))
    (hopt₂ : IsStageBayesOptimal u₂ (reflectiveOpponentPrior A₂ A₁ O) (completedPolicy M₂ O)) :
    let π₁ := completedPolicy (A := A₁) (E := A₂) M₁ O
    let π₂ := completedPolicy (A := A₂) (E := A₁) M₂ O
    let ξ₁ := reflectiveOpponentPrior A₁ A₂ O
    let ξ₂ := reflectiveOpponentPrior A₂ A₁ O
    ChronDominates ξ₁ (opponentAsEnv π₂) ∧
    ChronDominates ξ₂ (opponentAsEnv π₁) ∧
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A₁ × A₂) t,
          (dual (opponentAsEnv π₂) π₁ h).toReal * stageRegret u₁ (opponentAsEnv π₂) π₁ h ^ 2 ≤
        8 * B ^ 2 * ((encode M₂ + 1 : ℝ) * Real.log 2)) ∧
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        ∑ h ∈ words (A₂ × A₁) t,
          (dual (opponentAsEnv π₁) π₂ h).toReal * stageRegret u₂ (opponentAsEnv π₁) π₂ h ^ 2 ≤
        8 * B ^ 2 * ((encode M₁ + 1 : ℝ) * Real.log 2)) := by
  intro π₁ π₂ ξ₁ ξ₂
  refine ⟨reflectiveOpponentPrior_dominates O M₂, reflectiveOpponentPrior_dominates O M₁,
    fun T => ?_, fun T => ?_⟩
  · have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M₂ + 1) := by positivity
    have hdom : ∀ as es,
        (2⁻¹ : ℝ) ^ (encode M₂ + 1) * (opponentAsEnv π₂ as es).toReal ≤ (ξ₁ as es).toReal := by
      intro as es
      have hle := le_tsum
        (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
        (encode M₂)
      have hne : ξ₁ as es ≠ ⊤ :=
        (isChronMeasure_reflectiveOpponentPrior A₁ A₂ O).isChronSemimeasure.ne_top as es
      have hr := ENNReal.toReal_mono hne hle
      simpa [reflectiveWeight, ofNat_encode, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, π₂] using hr
    have hkl := kalai_lehrer_repeated_game_regret_le hB0 hu₁
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy M₂ O))
      (isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy M₂ O).isPolicy)
      (isChronMeasure_reflectiveOpponentPrior A₁ A₂ O).isChronSemimeasure
      (isSimultaneousEnv_reflectiveOpponentPrior A₁ A₂ O)
      (isPolicyMeasure_completedPolicy M₁ O) hopt₁ hc hdom T
    rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at hkl
  · have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M₁ + 1) := by positivity
    have hdom : ∀ as es,
        (2⁻¹ : ℝ) ^ (encode M₁ + 1) * (opponentAsEnv π₁ as es).toReal ≤ (ξ₂ as es).toReal := by
      intro as es
      have hle := le_tsum
        (fun k : ℕ => reflectiveWeight k * opponentAsEnv (completedPolicy (ofNat Code k) O) as es)
        (encode M₁)
      have hne : ξ₂ as es ≠ ⊤ :=
        (isChronMeasure_reflectiveOpponentPrior A₂ A₁ O).isChronSemimeasure.ne_top as es
      have hr := ENNReal.toReal_mono hne hle
      simpa [reflectiveWeight, ofNat_encode, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, π₁] using hr
    have hkl := kalai_lehrer_repeated_game_regret_le hB0 hu₂
      (isChronMeasure_opponentAsEnv (isPolicyMeasure_completedPolicy M₁ O))
      (isSimultaneousEnv_opponentAsEnv (isPolicyMeasure_completedPolicy M₁ O).isPolicy)
      (isChronMeasure_reflectiveOpponentPrior A₂ A₁ O).isChronSemimeasure
      (isSimultaneousEnv_reflectiveOpponentPrior A₂ A₁ O)
      (isPolicyMeasure_completedPolicy M₂ O) hopt₂ hc hdom T
    rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at hkl

/-- **Almost-Sure Multi-Step Merging Along Play in Reflective Multi-Agent Interaction
(`1609.05058` §3–4)**:
In any binary-alphabet `n`-player `O`-reflective game `(c_σ, c_π)`, along
`seqMeasure (dualSeq (subjEnv ...) (π i))`-almost every infinite interaction trajectory `z : Tape`,
the coupled multi-step predictions of `dualSeq (reflectiveGrainPrior n Bool Bool O i) (π i)` merge
uniformly over all horizons `k` with the true interaction trajectory. -/
theorem ae_mergesAlong_reflective_game {n : ℕ} (O : Query → ℝ) (i : Fin n)
    (c_σ : Code) (c_π : Fin n → Code) :
    let μ_i := subjEnv (completedJointEnv (n := n) (A := Bool) (E := Bool) c_σ O)
      (fun j => completedPolicy (c_π j) O) i
    let ξ_i := reflectiveGrainPrior n Bool Bool O i
    let π_i := completedPolicy (A := Bool) (E := Bool) (c_π i) O
    ∀ᵐ z ∂seqMeasure (dualSeq μ_i π_i),
      MergesAlong (fun x => (dualSeq ξ_i π_i x).toReal)
        (prefixMass (seqMeasure (dualSeq μ_i π_i))) z := by
  intro μ_i ξ_i π_i
  have hμ_i : IsChronMeasure μ_i :=
    isChronMeasure_subjEnv (isChronMeasure_completedJointEnv c_σ O)
      (fun j => isPolicyMeasure_completedPolicy (c_π j) O) i
  have hξ_i : IsChronMeasure ξ_i := isChronMeasure_reflectiveGrainPrior n Bool Bool O i
  have hπ_i : IsPolicyMeasure π_i := isPolicyMeasure_completedPolicy (c_π i) O
  have hm_true : IsMeasure (dualSeq μ_i π_i) := isMeasure_dualSeq hμ_i hπ_i
  have hm_pred : IsMeasure (dualSeq ξ_i π_i) := isMeasure_dualSeq hξ_i hπ_i
  set P := seqMeasure (dualSeq μ_i π_i)
  have hadd_true : ∀ x, dualSeq μ_i π_i (x ++ [false]) + dualSeq μ_i π_i (x ++ [true]) =
      dualSeq μ_i π_i x := fun x => by
    have h := hm_true.additive x
    rwa [Fintype.sum_bool, add_comm] at h
  have : IsProbabilityMeasure P := isProbabilityMeasure_seqMeasure hm_true.nil
  have hν_bit : IsBitSemimeasure (fun x => (dualSeq ξ_i π_i x).toReal) := by
    refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [hm_pred.nil], fun x => ?_⟩
    have h := hm_pred.additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, dualSeq ξ_i π_i y ≠ ⊤ := hm_pred.isSemimeasure.ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]
  obtain ⟨c_enn, hc0, hctop, hdom_enn⟩ :=
    grain_of_truth_in_reflectiveGrainPrior (A := Bool) (E := Bool) O i c_σ c_π
  have hc_pos : 0 < c_enn.toReal := ENNReal.toReal_pos hc0 hctop
  have hdom_real : ∀ x : List Bool,
      c_enn.toReal * prefixMass P x ≤ (dualSeq ξ_i π_i x).toReal := by
    intro x
    have hP : prefixMass P x = (dualSeq μ_i π_i x).toReal := by
      rw [prefixMass_eq, measureReal_def,
        seqMeasure_cyl (hm_true.isSemimeasure.ne_top []) hadd_true x]
    rw [hP]
    have hle_enn : c_enn * dualSeq μ_i π_i x ≤ dualSeq ξ_i π_i x := by
      simp only [dualSeq]
      calc c_enn * (π_i (splitAlt x).1 (splitAlt x).2 *
              μ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2)
          = π_i (splitAlt x).1 (splitAlt x).2 *
              (c_enn * μ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2) := by ring
        _ ≤ π_i (splitAlt x).1 (splitAlt x).2 *
              ξ_i ((splitAlt x).1.take (splitAlt x).2.length) (splitAlt x).2 :=
            mul_le_mul_right (hdom_enn _ _) _
    have hr := ENNReal.toReal_mono (hm_pred.isSemimeasure.ne_top x) hle_enn
    simpa [ENNReal.toReal_mul] using hr
  exact ae_mergesAlong hν_bit hc_pos hdom_real

end ReflectiveGamesAndGrainOfTruth

end SOA.Agency
