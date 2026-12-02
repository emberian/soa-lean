import SOA.Embedded.InfraUpdating
import SOA.Agency.Chronological.Value
import Mathlib.Topology.MetricSpace.Contracting
import SOA.Bounded.Dist
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

set_option autoImplicit false

/-! # Rectangular infra-Markov decisions and chronological credal regret

## Main definitions

* `InfraMDP` specifies a finite discounted control problem with a separate transition
  infradistribution at each state and action.
* `InfraMDP.NatureStrategy` selects actual carrier members after observing a history.
* `hedgePolicy` samples experts using exponential weights updated from the observed percepts.

## Main results

* `InfraMDP.bellman_optimality` identifies the unique Bellman fixed point with the value
  of a stationary policy against history-dependent nature.
* `knightian_credal_regret_lower_bound` exhibits two chronological environments that force
  regret at least half the horizon. For action-independent percept laws, Hedge achieves
  the square-root regret bound uniformly over a finite credal family and its crisp lower envelope.

## References

* G. Iyengar, *Robust dynamic programming*, Mathematics of Operations Research 30 (2005).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University
  Press (2006).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Embedded

/-- A finite discounted decision problem with an independent choice of transition pair
after every state and action. -/
structure InfraMDP (S A : Type*) [MeasurableSpace S] where
  step : S → A → InfraDist S
  reward : S → A → S → ℝ
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1

/-- A deterministic policy observes the previous states (most recent first) and current state. -/
abbrev HistoryPolicy (S A : Type*) := List S → S → A

namespace InfraMDP

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [Nonempty A] (M : InfraMDP S A)

/-- One-step lower value of an action with continuation payoff `V`. -/
noncomputable def actionValue (V : S → ℝ) (s : S) (a : A) : ℝ :=
  (M.step s a).eval (fun y => M.reward s a y + M.discount * V y)

noncomputable def bellman (V : S → ℝ) (s : S) : ℝ :=
  univ.sup' univ_nonempty (M.actionValue V s)

omit [Fintype A] [Nonempty A] in
private theorem actionValue_le_add {V W : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, V s ≤ W s + c)
    (s : S) (a : A) : M.actionValue V s a ≤ M.actionValue W s a + M.discount * c := by
  let f y := M.reward s a y + M.discount * W y
  have hm (y : S) : M.reward s a y + M.discount * V y ≤ f y + M.discount * c := by
    dsimp [f]
    linarith [mul_le_mul_of_nonneg_left (h y) M.discount_nonneg]
  exact ((M.step s a).eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _) hm).trans
    ((M.step s a).eval_add_const_le_of_nonneg (BoundedMeasurable.of_fintype f) (mul_nonneg M.discount_nonneg hc))

theorem bellman_contracting : ContractingWith ⟨M.discount, M.discount_nonneg⟩ M.bellman := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  have bound (P Q : S → ℝ) (s : S) : M.bellman P s ≤ M.bellman Q s + M.discount * dist P Q := by
    obtain ⟨a,_,ha⟩ := univ.exists_mem_eq_sup' univ_nonempty (M.actionValue P s)
    exact ha.le.trans ((M.actionValue_le_add dist_nonneg (fun y => by
      have hh := dist_le_pi_dist P Q y
      rw [Real.dist_eq] at hh
      linarith [(abs_le.mp hh).2]) s a).trans
        (add_le_add_left (le_sup' _ (mem_univ a)) _))
  apply (dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)).mpr
  intro s
  rw [Real.dist_eq, abs_le]
  have h₁ := bound V W s
  have h₂ := bound W V s
  rw [dist_comm W V] at h₂
  constructor <;> linarith

/-- The finite-horizon value with zero terminal payoff. -/
noncomputable def finiteValue (n : ℕ) : S → ℝ := M.bellman^[n] 0

/-- One optimizing action at each state, for any supplied continuation. -/
noncomputable def greedy (V : S → ℝ) (s : S) : A := Classical.choose
  (univ.exists_mem_eq_sup' univ_nonempty (M.actionValue V s))

omit [Fintype S] [MeasurableSingletonClass S] in
theorem greedy_eq (V : S → ℝ) (s : S) : M.actionValue V s (M.greedy V s) = M.bellman V s :=
  (Classical.choose_spec (univ.exists_mem_eq_sup' univ_nonempty (M.actionValue V s))).2.symm

/-- For a payoff on two successive states, a maximizing first action and a
state-contingent second action attain the backward-induction value on the joint law. -/
theorem optimal_two_step_semidirect (s : S) (f : S × S → ℝ) :
    ∃ a : A, ∃ k : S → A,
      ((M.step s a).semidirect (fun x => M.step x (k x))).eval f =
        univ.sup' univ_nonempty (fun b => (M.step s b).eval (fun x =>
          univ.sup' univ_nonempty (fun c => (M.step x c).eval (fun y => f (x,y))))) ∧
      ∀ (b : A) (l : S → A), ((M.step s b).semidirect (fun x => M.step x (l x))).eval f ≤
        ((M.step s a).semidirect (fun x => M.step x (k x))).eval f := by
  let value (x : S) (c : A) := (M.step x c).eval (fun y => f (x,y))
  let V (x : S) := univ.sup' univ_nonempty (value x)
  have attain (x : S) : ∃ c, value x c = V x := by
    obtain ⟨c,_,hc⟩ := univ.exists_mem_eq_sup' univ_nonempty (value x)
    exact ⟨c,hc.symm⟩
  choose k hk using attain
  obtain ⟨a,_,ha⟩ := univ.exists_mem_eq_sup' univ_nonempty (fun b => (M.step s b).eval V)
  have optimal : ((M.step s a).semidirect (fun x => M.step x (k x))).eval f =
      univ.sup' univ_nonempty (fun b => (M.step s b).eval V) := by
    rw [InfraDist.eval_semidirect _ _ (BoundedMeasurable.of_fintype f),ha]
    exact congrArg (M.step s a).eval (funext hk)
  refine ⟨a,k,optimal,fun b l => ?_⟩
  rw [optimal,InfraDist.eval_semidirect _ _ (BoundedMeasurable.of_fintype f)]
  exact ((M.step s b).eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype V)
    (fun x => le_sup' (value x) (mem_univ (l x)))).trans (le_sup' (fun c => (M.step s c).eval V) (mem_univ b))

/-- Finite-horizon worst-case value for a fixed history policy. At each history nature
takes the lower envelope over the actual transition carrier. -/
noncomputable def policyFiniteValue (π : HistoryPolicy S A) : ℕ → List S → S → ℝ
  | 0, _, _ => 0
  | n+1, h, s => M.actionValue (policyFiniteValue π n (s :: h)) s (π h s)

theorem policyFiniteValue_le (π : HistoryPolicy S A) (n : ℕ) (h : List S) (s : S) :
    M.policyFiniteValue π n h s ≤ M.finiteValue n s := by
  induction n generalizing s h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [finiteValue, Function.iterate_succ_apply']
    apply le_trans _ (le_sup' _ (mem_univ (π h s)))
    exact (M.step s _).eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _)
      fun y => add_le_add_right (mul_le_mul_of_nonneg_left (ih (s :: h) y) M.discount_nonneg) _

omit [Fintype S] [MeasurableSingletonClass S] in
theorem finite_bellman_optimality (n : ℕ) :
    ∃ π : HistoryPolicy S A, ∀ s, M.policyFiniteValue π n [] s = M.finiteValue n s := by
  let π : HistoryPolicy S A := fun h s => M.greedy (M.finiteValue (n - h.length - 1)) s
  refine ⟨π, fun s => ?_⟩
  suffices ∀ k h s, k + List.length h = n → M.policyFiniteValue π k h s = M.finiteValue k s from
    this n [] s (by simp)
  intro k
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro h s hk
    have he : M.policyFiniteValue π k (s :: h) = M.finiteValue k := funext fun y => ih _ y (by
      simp only [List.length_cons]; omega)
    rw [policyFiniteValue, he]
    change M.actionValue _ s (M.greedy (M.finiteValue (n - h.length - 1)) s) = _
    rw [show n - h.length - 1 = k by omega, M.greedy_eq]
    exact (congrFun (Function.iterate_succ_apply' M.bellman k 0) s).symm

private theorem stationary_tendsto {V : S → ℝ} (hV : M.bellman V = V) (s : S) :
    Tendsto (fun n => M.policyFiniteValue (fun _ => M.greedy V) n [] s) atTop (𝓝 (V s)) := by
  let op (W : S → ℝ) (x : S) := M.actionValue W x (M.greedy V x)
  have hc : ContractingWith ⟨M.discount, M.discount_nonneg⟩ op := by
    refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun P Q => ?_⟩
    apply (dist_pi_le_iff (mul_nonneg M.discount_nonneg dist_nonneg)).mpr
    intro x
    have side (P Q : S → ℝ) : op P x ≤ op Q x + M.discount * dist P Q :=
      M.actionValue_le_add dist_nonneg (fun y => by
        have hh := dist_le_pi_dist P Q y
        rw [Real.dist_eq] at hh
        linarith [(abs_le.mp hh).2]) x _
    have hh := side Q P
    rw [dist_comm Q P] at hh
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [side P Q]
  have hfix : Function.IsFixedPt op V := funext fun x => (M.greedy_eq V x).trans (congrFun hV x)
  have it (n : ℕ) (h : List S) : M.policyFiniteValue (fun _ => M.greedy V) n h = op^[n] 0 := by
    induction n generalizing h with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [Function.iterate_succ_apply']
      change M.actionValue _ _ _ = M.actionValue _ _ _
      rw [ih (x :: h)]
  simp_rw [it]
  rw [hc.fixedPoint_unique hfix]
  exact (continuous_apply s).continuousAt.tendsto.comp (hc.tendsto_iterate_fixedPoint 0)

/-- Nature selects a carrier member after observing the history, current state, and action. -/
abbrev NatureStrategy := List S → (s : S) → (a : A) → (M.step s a).carrier

/-- Truncated return for an actual pair of policies. -/
noncomputable def selectedValue (π : HistoryPolicy S A) (ν : M.NatureStrategy) :
    ℕ → List S → S → ℝ
  | 0, _, _ => 0
  | n+1, h, s => (ν h s (π h s)).1.eval (fun y => M.reward s (π h s) y +
      M.discount * selectedValue π ν n (s :: h) y)

omit [Fintype A] [Nonempty A] in
theorem policyFiniteValue_le_selected (π : HistoryPolicy S A) (ν : M.NatureStrategy)
    (n : ℕ) (h : List S) (s : S) : M.policyFiniteValue π n h s ≤ M.selectedValue π ν n h s := by
  induction n generalizing h s with
  | zero => exact le_rfl
  | succ n ih =>
    apply ((M.step s _).eval_le_of_mem (ν h s (π h s)).2 (BoundedMeasurable.of_fintype _)).trans
    exact (ν h s _).1.eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _)
      fun y => add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) M.discount_nonneg) _

omit [Fintype A] [Nonempty A] in
/-- Rectangularity identifies backward induction with an infimum over complete,
history-dependent nature strategies for the same horizon. -/
theorem policyFiniteValue_eq_iInf_selected (π : HistoryPolicy S A) (n : ℕ) (h : List S) (s : S) :
    M.policyFiniteValue π n h s = ⨅ ν : M.NatureStrategy, M.selectedValue π ν n h s := by
  classical
  let _ : Nonempty M.NatureStrategy := ⟨fun _ x a => Classical.choice (inferInstance : Nonempty (M.step x a).carrier)⟩
  apply le_antisymm (le_ciInf fun ν => M.policyFiniteValue_le_selected π ν n h s)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let rem (l : List S) := n + h.length - (l.length + 1)
  let f (l : List S) (x : S) (a : A) (y : S) := M.reward x a y +
    M.discount * M.policyFiniteValue π (rem l) (x :: l) y
  have close (l x a) : ∃ p : (M.step x a).carrier,
      p.1.eval (f l x a) < (M.step x a).eval (f l x a) + ε * (1-M.discount) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (mul_pos hε (sub_pos.mpr M.discount_lt_one)))
  choose ν hν using close
  have hh (k : ℕ) (l : List S) (x : S) (hk : k + l.length = n + h.length) :
      M.selectedValue π ν k l x ≤ M.policyFiniteValue π k l x + ε := by
    induction k generalizing l x with
    | zero => simpa [selectedValue, policyFiniteValue] using hε.le
    | succ k ih =>
      have hr : rem l = k := by dsimp [rem]; omega
      let a := π l x
      let p := (ν l x a).1
      have hstep := p.eval_mono (f := fun y => M.reward x a y +
        M.discount * M.selectedValue π ν k (x :: l) y) (g := fun y => f l x a y + M.discount * ε)
        (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _) (fun y => by
          dsimp [f]; rw [hr]
          have hy := ih (x :: l) y (by simp only [List.length_cons]; omega)
          linarith [mul_le_mul_of_nonneg_left hy M.discount_nonneg])
      have hs := (InfraDist.singleton p).eval_add_const_le_of_nonneg (BoundedMeasurable.of_fintype (f l x a))
        (mul_nonneg M.discount_nonneg hε.le)
      simp only [InfraDist.eval_singleton] at hs
      have hn : p.eval (f l x a) < (M.step x a).eval (f l x a) + ε * (1-M.discount) := hν l x a
      have eq : M.policyFiniteValue π (k+1) l x = (M.step x a).eval (f l x a) := by
        simp only [policyFiniteValue, actionValue, f, hr, a]
      rw [eq]
      change p.eval _ ≤ _
      linarith
  refine (ciInf_le ?_ ν).trans (hh n h s rfl)
  exact ⟨_,Set.forall_mem_range.mpr fun η => M.policyFiniteValue_le_selected π η n h s⟩

/-- Taking the infimum after evaluating each infinite nature strategy also allows
strategies whose unbounded offsets give infinite total return. -/
noncomputable def policyWorstCaseValue (π : HistoryPolicy S A) (s : S) : EReal :=
  ⨅ ν : M.NatureStrategy, liminf (fun n => (M.selectedValue π ν n [] s : EReal)) atTop

private theorem policyWorstCaseValue_le_fixed {V : S → ℝ} (hV : M.bellman V = V)
    (π : HistoryPolicy S A) (s : S) : M.policyWorstCaseValue π s ≤ V s := by
  apply EReal.le_of_forall_lt_ratCast_imp_le
  intro r hr
  have hd : 0 < (r : ℝ) - V s := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
  let ε := (r : ℝ) - V s
  have close (x : S) (a : A) : ∃ p : (M.step x a).carrier,
      p.1.eval (fun y => M.reward x a y + M.discount * V y) <
        M.actionValue V x a + ε * (1 - M.discount) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (mul_pos hd (sub_pos.mpr M.discount_lt_one)))
  choose q hq using close
  let ν : M.NatureStrategy := fun _ => q
  let C := ∑ x, |V x|
  have C0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (n : ℕ) (h : List S) (x : S) :
      M.selectedValue π ν n h x ≤ V x + ε + C * M.discount ^ n := by
    induction n generalizing h x with
    | zero =>
      change 0 ≤ _
      rw [pow_zero, mul_one]
      have hc : |V x| ≤ C := Finset.single_le_sum (fun i _ => abs_nonneg (V i)) (mem_univ x)
      linarith [(abs_le.mp hc).1]
    | succ n ih =>
      let a := π h x
      let p := (q x a).1
      let f y := M.reward x a y + M.discount * V y
      let c := M.discount * (ε + C * M.discount ^ n)
      have hc : 0 ≤ c := mul_nonneg M.discount_nonneg (add_nonneg hd.le
        (mul_nonneg C0 (pow_nonneg M.discount_nonneg _)))
      have hm := p.eval_mono (f := fun y => M.reward x a y +
          M.discount * M.selectedValue π ν n (x :: h) y) (g := fun y => f y + c)
        (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _) (fun y => by
          dsimp [f,c]
          linarith [mul_le_mul_of_nonneg_left (ih (x :: h) y) M.discount_nonneg])
      have hs := (InfraDist.singleton p).eval_add_const_le_of_nonneg (BoundedMeasurable.of_fintype f) hc
      simp only [InfraDist.eval_singleton] at hs
      have hh : p.eval f < M.actionValue V x a + ε * (1 - M.discount) := hq x a
      have hv : M.actionValue V x a ≤ V x := (le_sup' _ (mem_univ a)).trans_eq (congrFun hV x)
      change p.eval _ ≤ _
      rw [pow_succ]
      dsimp only [c] at hs
      linarith
  apply (iInf_le _ ν).trans
  have ht : Tendsto (fun n : ℕ => V s + ε + C * M.discount ^ n) atTop (𝓝 (r : ℝ)) := by
    simpa [ε] using (tendsto_const_nhds (x := V s + ε)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg M.discount_lt_one).const_mul C)
  rw [← (EReal.tendsto_coe.mpr ht).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => EReal.coe_le_coe (bound n [] s))

/-- A stationary greedy policy realizes the unique Bellman fixed point against all
history-dependent nature strategies. Every history policy has lower value at most this fixed point. -/
theorem bellman_optimality :
    ∃! V : S → ℝ, M.bellman V = V ∧ ∃ π : S → A, ∀ s,
      M.policyWorstCaseValue (fun _ => π) s = V s ∧ ∀ σ : HistoryPolicy S A,
        M.policyWorstCaseValue σ s ≤ V s := by
  let V := M.bellman_contracting.fixedPoint M.bellman
  have fixV : M.bellman V = V := M.bellman_contracting.fixedPoint_isFixedPt
  refine ⟨V, ⟨fixV, M.greedy V, fun s => ⟨le_antisymm (M.policyWorstCaseValue_le_fixed fixV _ _) ?_,
    fun σ => M.policyWorstCaseValue_le_fixed fixV σ s⟩⟩, fun W hW => M.bellman_contracting.fixedPoint_unique hW.1⟩
  refine le_iInf fun ν => ?_
  rw [← (EReal.tendsto_coe.mpr (M.stationary_tendsto fixV s)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    EReal.coe_le_coe (M.policyFiniteValue_le_selected (fun _ => M.greedy V) ν n [] s))

end InfraMDP

open SOA.Agency

/-- A hidden bit rewards the matching first action for the entire interaction. -/
def firstActionEnv (i : Bool) (as es : List Bool) : ℝ≥0∞ :=
  if es = List.replicate as.length (decide (as.head? = some i)) then 1 else 0

private theorem firstActionEnv_append (i : Bool) (as es : List Bool) (a e : Bool) :
    firstActionEnv i (as ++ [a]) (es ++ [e]) = if e = decide ((as ++ [a]).head? = some i)
      then firstActionEnv i as es else 0 := by
  cases as with
  | nil => cases es <;> simp [firstActionEnv]
  | cons b bs =>
    simp only [firstActionEnv, List.cons_append, List.head?_cons, Option.some.injEq, List.length_cons]
    let z := decide (b = i)
    change (if es ++ [e] = List.replicate ((bs ++ [a]).length + 1) z then 1 else 0) =
      if e = z then (if es = List.replicate (bs.length + 1) z then 1 else 0) else 0
    rw [List.length_append, List.length_singleton, List.replicate_succ']
    have iff : es ++ [e] = List.replicate (bs.length + 1) z ++ [z] ↔
        es = List.replicate (bs.length + 1) z ∧ e = z := by
      constructor
      · intro hh
        exact ⟨List.append_inj_left' hh rfl, List.cons.inj (List.append_inj_right' hh rfl) |>.1⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    by_cases hx : e = z <;> simp [iff, hx]

theorem isChronMeasure_firstActionEnv (i : Bool) : IsChronMeasure (firstActionEnv i) where
  nil := by simp [firstActionEnv]
  length_ne := by
    intro as es h
    simp only [firstActionEnv, ite_eq_right_iff]
    intro he
    exact (h (by simpa using (congrArg List.length he).symm)).elim
  chron_additive as es _ a := by simp [firstActionEnv_append]

private theorem sum_action_toReal {π : List Bool → List Bool → ℝ≥0∞} (hπ : IsPolicyMeasure π)
    {as es : List Bool} (he : as.length = es.length) :
    ∑ a : Bool, (π (as ++ [a]) es).toReal = (π as es).toReal := by
  rw [← ENNReal.toReal_sum (fun a _ => hπ.isPolicy.append_action_ne_top he a), hπ.action_additive as es he]

/-- Unit reward on the true percept, extended to the history reward used by `policyValue`. -/
def bitReward (_ : List Bool) (es : List Bool) : ℝ :=
  if es.getLast? = some true then 1 else 0

private theorem firstActionEnv_tail (i b : Bool) {π : List Bool → List Bool → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) (k : ℕ) (bs es : List Bool) (he : (b :: bs).length = es.length) :
    policyValueFrom (firstActionEnv i) (fun _ => 1) bitReward π (b :: bs) es k =
      k * (π (b :: bs) es).toReal * (firstActionEnv i (b :: bs) es).toReal *
        (if b = i then 1 else 0) := by
  induction k generalizing bs es with
  | zero => simp
  | succ k ih =>
    have tail (a e : Bool) := ih (bs ++ [a]) (es ++ [e]) (by simpa using he)
    have child (a e : Bool) : firstActionEnv i (b :: (bs ++ [a])) (es ++ [e]) =
        if e = decide (b = i) then firstActionEnv i (b :: bs) es else 0 := by
      simpa using firstActionEnv_append i (b :: bs) es a e
    have hp (a e : Bool) : π (b :: (bs ++ [a])) (es ++ [e]) = π (b :: (bs ++ [a])) es :=
      hπ.percept_invariant _ _ he a e
    have hs := sum_action_toReal hπ he
    simp only [Fintype.sum_bool, List.cons_append] at hs
    rw [policyValueFrom]
    simp only [List.cons_append, tail, hp, child, Fintype.sum_bool, bitReward, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.some.injEq, mul_one]
    cases b <;> cases i <;> simp [← hs] <;> ring

/-- Expected total reward in the absorbing environment is determined entirely by the
first-action probability, even for a randomized history-dependent policy. -/
theorem policyValue_firstActionEnv (i : Bool) {π : List Bool → List Bool → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) (T : ℕ) :
    policyValue (firstActionEnv i) (fun _ => 1) bitReward T π = T * (π [i] []).toReal := by
  cases T with
  | zero => simp [policyValue]
  | succ T =>
    rw [policyValue, policyValueFrom]
    simp only [List.nil_append, mul_one]
    have ht (a e : Bool) := firstActionEnv_tail i a hπ T [] [e] rfl
    have hp (a e : Bool) : π [a] [e] = π [a] [] := hπ.percept_invariant [] [] rfl a e
    simp only [ht, hp, Fintype.sum_bool]
    cases i <;> simp [bitReward, firstActionEnv] <;> ring

/-- In a two-element credal set of chronological probability measures, every causal
policy incurs at least `T / 2` regret against some constant action. -/
theorem knightian_credal_regret_lower_bound {π : List Bool → List Bool → ℝ≥0∞}
    (hπ : IsPolicyMeasure π) (T : ℕ) : ∃ i : Bool,
    (T : ℝ) / 2 ≤ policyValue (firstActionEnv i) (fun _ => 1) bitReward T
      (detPolicy (fun _ _ => i)) - policyValue (firstActionEnv i) (fun _ => 1) bitReward T π := by
  have hs := sum_action_toReal hπ (as := []) (es := []) rfl
  simp only [Fintype.sum_bool, List.nil_append, hπ.nil, ENNReal.toReal_one] at hs
  have small : ∃ i, (π [i] []).toReal ≤ 1/2 := by
    by_cases hh : (π [true] []).toReal ≤ 1/2
    · exact ⟨true, hh⟩
    · exact ⟨false, by linarith⟩
  obtain ⟨i,hi⟩ := small
  refine ⟨i, ?_⟩
  rw [policyValue_firstActionEnv _ (isPolicyMeasure_detPolicy _), policyValue_firstActionEnv _ hπ]
  have hd : detPolicy (E := Bool) (fun _ _ => i) [i] [] = 1 := by
    simpa using (detPolicy_append_action (E := Bool) (fun _ _ => i) (as := []) (es := []) rfl i)
  rw [hd, ENNReal.toReal_one, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) T)]

/-- The proposed Hedge bound for arbitrary chronological measures already fails at
horizon eight, with two environments and rewards bounded by one. -/
theorem not_knightian_credal_regret_le :
    ¬ ∃ π : List Bool → List Bool → ℝ≥0∞, IsPolicyMeasure π ∧ ∀ i : Bool,
      policyValue (firstActionEnv i) (fun _ => 1) bitReward 8 (detPolicy (fun _ _ => i)) -
        policyValue (firstActionEnv i) (fun _ => 1) bitReward 8 π ≤
        Real.sqrt (2 * 8 * Real.log (Fintype.card Bool)) := by
  rintro ⟨π,hπ,h⟩
  obtain ⟨i,hi⟩ := knightian_credal_regret_lower_bound hπ 8
  have hh := hi.trans (h i)
  have hs := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  norm_num at hh
  nlinarith [Real.sq_sqrt (show 0 ≤ 2 * 8 * Real.log 2 by positivity)]

section Hedge

open SOA.Bounded SOA.Stream
variable {I A E : Type} [Fintype I] [Nonempty I] [Fintype A] [Inhabited A] [Fintype E]

/-- The environment observes time but its percept law is independent of past and present actions. -/
def actionIndependentEnv (μ : List E → ℝ≥0∞) (as : List A) (es : List E) : ℝ≥0∞ :=
  if as.length = es.length then μ es else 0

omit [Fintype A] [Inhabited A] in
theorem isChronMeasure_actionIndependentEnv (μ : List E → ℝ≥0∞) (hμ : Stream.IsMeasure μ) :
    IsChronMeasure (actionIndependentEnv (A := A) μ) where
  nil := by simp [actionIndependentEnv,hμ.nil]
  length_ne := fun h => by simp [actionIndependentEnv,h]
  chron_additive as es h a := by simp [actionIndependentEnv,h,hμ.additive]

/-- The one-stage payoff at an interaction history. -/
def stagePayoff (u : A → E → ℝ) (as : List A) (es : List E) : ℝ :=
  match as.getLast?, es.getLast? with
  | some a, some e => u a e
  | _,_ => 0

private noncomputable def policyOfDistributions (P : List E → Bounded.Dist A) (as : List A) (es : List E) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range as.length, ENNReal.ofReal ((P (es.take i)).pmf (as.getI i))

omit [Fintype E] in
private theorem policyOfDistributions_append (P : List E → Bounded.Dist A) (as : List A) (es tail : List E)
    (h : as.length = es.length) (a : A) :
    policyOfDistributions P (as++[a]) (es++tail) = policyOfDistributions P as es * ENNReal.ofReal ((P es).pmf a) := by
  rw [policyOfDistributions,List.length_append,List.length_singleton,Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [List.take_append_of_le_length (by omega),List.getI_eq_getElem _ (by simp; omega),List.getElem_append_left hi',
      List.getI_eq_getElem _ hi']
  · have ht : (es++tail).take as.length = es := by rw [h,List.take_left]
    rw [ht,List.getI_eq_getElem _ (by simp),List.getElem_append_right (by omega)]
    simp

omit [Fintype E] in
private theorem policyOfDistributions_isPolicyMeasure (P : List E → Bounded.Dist A) :
    IsPolicyMeasure (policyOfDistributions P) where
  nil := by simp [policyOfDistributions]
  percept_invariant as es h a e := by
    rw [policyOfDistributions_append P as es [e] h]
    simpa using (policyOfDistributions_append P as es [] h a).symm
  action_additive as es h := by
    have step (a : A) := policyOfDistributions_append P as es [] h a
    simp only [List.append_nil] at step
    simp only [step,← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (P es).nonneg i),
      (P es).sum_eq_one,ENNReal.ofReal_one,mul_one]

private noncomputable def outcomeValue (μ : List E → ℝ≥0∞) (g : List E → E → ℝ) : List E → ℕ → ℝ
  | _,0 => 0
  | es,k+1 => ∑ e, ((μ (es++[e])).toReal*g es e + outcomeValue μ g (es++[e]) k)

omit [Inhabited A] in
private theorem value_of_action_independent (μ : List E → ℝ≥0∞) (u : A → E → ℝ)
    (π : List A → List E → ℝ≥0∞) (hπ : IsPolicyMeasure π) (P : List E → Bounded.Dist A)
    (hstep : ∀ as es, as.length = es.length → ∀ a, (π (as++[a]) es).toReal = (π as es).toReal * (P es).pmf a)
    (n : ℕ) (as : List A) (es : List E) (he : as.length = es.length) :
    policyValueFrom (actionIndependentEnv μ) (fun _ => 1) (stagePayoff u) π as es n =
      (π as es).toReal * outcomeValue μ (fun h e => (P h).expect (fun a => u a e)) es n := by
  induction n generalizing as es with
  | zero => simp [outcomeValue]
  | succ n ih =>
    rw [policyValueFrom,outcomeValue,Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have child (a : A) := ih (as++[a]) (es++[e]) (by simp [he])
    simp only [child,hπ.percept_invariant as es he,hstep as es he,stagePayoff,List.getLast?_append,
      List.getLast?_singleton,Option.some_or,actionIndependentEnv,List.length_append,List.length_singleton,he,ite_true,mul_one]
    rw [Bounded.Dist.expect,Finset.sum_add_distrib,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intros; ring
    · rw [← Finset.sum_mul,← Finset.mul_sum,(P es).sum_eq_one,mul_one]

private noncomputable def accumulated (g : List E → E → ℝ) (es : List E) : ℝ :=
  es.reverseRecOn (motive := fun _ => ℝ) 0 (fun h e v => v + g h e)

private theorem outcome_regret_le (μ : List E → ℝ≥0∞) (hμ : Stream.IsMeasure μ)
    (g f : List E → E → ℝ) (T : ℕ) (c : ℝ)
    (h : ∀ es, es.length = T → accumulated g es - accumulated f es ≤ c) :
    outcomeValue μ g [] T - outcomeValue μ f [] T ≤ c := by
  have aux (n : ℕ) (es : List E) (he : n+es.length=T) :
      outcomeValue μ g es n - outcomeValue μ f es n ≤ (μ es).toReal * (c - (accumulated g es-accumulated f es)) := by
    induction n generalizing es with
    | zero => simpa only [outcomeValue,sub_self] using mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (h es (by simpa using he)))
    | succ n ih =>
      have total : ∑ e, (μ (es++[e])).toReal = (μ es).toReal :=
        (ENNReal.toReal_sum (fun e _ => hμ.isSemimeasure.ne_top _)).symm.trans (congrArg ENNReal.toReal (hμ.additive es))
      rw [outcomeValue,outcomeValue,← Finset.sum_sub_distrib,← total,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e _
      have hh := ih (es++[e]) (by simp only [List.length_append,List.length_singleton]; omega)
      simp only [accumulated,List.reverseRecOn_concat] at hh
      dsimp only [accumulated]
      linarith
  simpa [accumulated,hμ.nil,List.reverseRecOn_nil] using aux T [] (by simp)

omit [Nonempty I] in
private theorem finite_hoeffding (P : Bounded.Dist I) (g : I → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, |g i| ≤ B) (η : ℝ) :
    P.expect (fun i => Real.exp (η*g i)) ≤ Real.exp (η*P.expect g + B^2*η^2/2) := by
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let μ := P.toPMF.toMeasure
  have mean (v : I → ℝ) : ∫ i, v i ∂μ = P.expect v := by
    rw [PMF.integral_eq_sum]
    simp only [Bounded.Dist.expect,Bounded.Dist.toReal_toPMF,smul_eq_mul]
  have hmg := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g) (a := -B) (b := B)
    (BoundedMeasurable.of_fintype g).1.aemeasurable (Eventually.of_forall fun i => abs_le.mp (hg i))).mgf_le η
  rw [ProbabilityTheory.mgf,mean,mean] at hmg
  have scale : (↑((‖B - -B‖₊ / 2)^2 : NNReal) : ℝ) = B^2 := by
    simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnNorm,Real.norm_eq_abs,sub_neg_eq_add,
      abs_of_nonneg (add_nonneg hB hB)]
    ring
  have eq : (fun i => Real.exp (η*g i)) = fun i => Real.exp (η*P.expect g) * Real.exp (η*(g i-P.expect g)) := by
    funext i
    rw [← Real.exp_add]; congr 1; ring
  rw [eq,Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (by simpa only [scale] using hmg) (Real.exp_pos _).le)
  generalize P.expect g = m
  unfold Bounded.Dist.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ring

private def expertScore (u : A → E → ℝ) (a : A) (es : List E) : ℝ :=
  (es.map (u a)).sum

private noncomputable def totalWeight (expert : I → A) (u : A → E → ℝ) (η : ℝ) (es : List E) : ℝ :=
  ∑ i, Real.exp (η * expertScore u (expert i) es)

omit [Fintype A] [Inhabited A] [Fintype E] in
private theorem totalWeight_pos (expert : I → A) (u : A → E → ℝ) (η : ℝ) (es : List E) :
    0 < totalWeight expert u η es :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private noncomputable def expertDistribution (expert : I → A) (u : A → E → ℝ) (η : ℝ) (es : List E) :
    Bounded.Dist I where
  pmf i := Real.exp (η * expertScore u (expert i) es) / totalWeight expert u η es
  nonneg _ := (div_pos (Real.exp_pos _) (totalWeight_pos ..)).le
  sum_eq_one := by rw [← Finset.sum_div]; exact div_self (totalWeight_pos ..).ne'

/-- Hedge samples a fixed-action expert with probability proportional to its exponentiated
cumulative payoff on the observed percepts. -/
noncomputable def hedgePolicy [DecidableEq A] (expert : I → A) (u : A → E → ℝ) (η : ℝ) :
    List A → List E → ℝ≥0∞ :=
  policyOfDistributions (fun es => (expertDistribution expert u η es).map expert)

omit [Fintype E] in
theorem isPolicyMeasure_hedgePolicy [DecidableEq A] (expert : I → A) (u : A → E → ℝ) (η : ℝ) :
    IsPolicyMeasure (hedgePolicy expert u η) := policyOfDistributions_isPolicyMeasure _

omit [Fintype A] [Inhabited A] [Fintype E] in
private theorem hedge_potential (expert : I → A) (u : A → E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ a e, |u a e| ≤ B) (η : ℝ) (es : List E) :
    Real.log (totalWeight expert u η es) ≤ Real.log (Fintype.card I) +
      η * accumulated (fun h e => (expertDistribution expert u η h).expect (fun i => u (expert i) e)) es +
      es.length * B^2 * η^2 / 2 := by
  induction es using List.reverseRecOn with
  | nil => simp [totalWeight,expertScore,accumulated]
  | append_singleton es e ih =>
    let P := expertDistribution expert u η es
    let Z := totalWeight expert u η es
    have hz : 0 < Z := totalWeight_pos ..
    have step : totalWeight expert u η (es++[e]) = Z * P.expect (fun i => Real.exp (η * u (expert i) e)) := by
      unfold totalWeight Bounded.Dist.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change Real.exp (η * expertScore u (expert i) (es++[e])) =
        Z * (Real.exp (η * expertScore u (expert i) es) / Z * Real.exp (η * u (expert i) e))
      simp only [expertScore,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,mul_add,Real.exp_add]
      field_simp
    have hh := Real.log_le_log (totalWeight_pos expert u η (es++[e]))
      (step.le.trans (mul_le_mul_of_nonneg_left (finite_hoeffding P _ hB (fun i => hu (expert i) e) η) hz.le))
    rw [Real.log_mul hz.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    simp only [accumulated,List.reverseRecOn_concat,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    dsimp only [P,Z,accumulated] at hh ih ⊢
    linarith

omit [Fintype A] [Inhabited A] [Fintype E] in
private theorem hedge_path_regret (expert : I → A) (u : A → E → ℝ) {B η : ℝ} (hB : 0 ≤ B)
    (hu : ∀ a e, |u a e| ≤ B) (hη : 0 < η) (es : List E) (i : I) :
    accumulated (fun _ e => u (expert i) e) es -
      accumulated (fun h e => (expertDistribution expert u η h).expect (fun j => u (expert j) e)) es ≤
      (Real.log (Fintype.card I) + es.length * B^2 * η^2 / 2) / η := by
  have hs : accumulated (fun _ e => u (expert i) e) es = expertScore u (expert i) es := by
    induction es using List.reverseRecOn with
    | nil => simp [expertScore,accumulated]
    | append_singleton h e ih =>
      simpa only [accumulated,List.reverseRecOn_concat,expertScore,List.map_append,List.map_singleton,
        List.sum_append,List.sum_singleton] using congrArg (· + u (expert i) e) ih
  have hi : Real.exp (η * expertScore u (expert i) es) ≤ totalWeight expert u η es :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (mem_univ i)
  have lower := Real.log_le_log (Real.exp_pos _) hi
  rw [Real.log_exp] at lower
  rw [hs,le_div_iff₀ hη]
  linarith [hedge_potential expert u hB hu η es]

/-- Expected external regret for every fixed expert under any action-independent percept law.
The same chronological policy works for all such laws. -/
theorem hedgePolicy_regret_le [DecidableEq A] (expert : I → A) (u : A → E → ℝ)
    {B η : ℝ} (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) (hη : 0 < η)
    (μ : List E → ℝ≥0∞) (hμ : Stream.IsMeasure μ) (T : ℕ) (i : I) :
    policyValue (actionIndependentEnv μ) (fun _ => 1) (stagePayoff u) T (detPolicy (fun _ _ => expert i)) -
      policyValue (actionIndependentEnv μ) (fun _ => 1) (stagePayoff u) T (hedgePolicy expert u η) ≤
      (Real.log (Fintype.card I) + T * B^2 * η^2 / 2) / η := by
  let pure : Bounded.Dist A :=
    ⟨fun a => if a = expert i then 1 else 0, fun _ => by split <;> norm_num, by simp⟩
  let P es := (expertDistribution expert u η es).map expert
  have hp (as : List A) (es : List E) (h : as.length = es.length) (a : A) :
      (detPolicy (fun _ _ => expert i) (as++[a]) es).toReal =
      (detPolicy (fun _ _ => expert i) as es).toReal * pure.pmf a := by
    rw [detPolicy_append_action _ h]
    by_cases ha : a = expert i <;> simp [ha,pure]
  have hw (as : List A) (es : List E) (h : as.length = es.length) (a : A) :
      (hedgePolicy expert u η (as++[a]) es).toReal =
      (hedgePolicy expert u η as es).toReal * (P es).pmf a := by
    have hh := policyOfDistributions_append P as es [] h a
    simp only [List.append_nil] at hh
    change (policyOfDistributions P (as++[a]) es).toReal = _
    rw [hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal ((P es).nonneg a)]
    rfl
  have uniformPayoff (e : E) : pure.expect (fun a => u a e) = u (expert i) e := by
    simp [pure,Bounded.Dist.expect,ite_mul]
  have hwPayoff (es : List E) (e : E) :
      (P es).expect (fun a => u a e) = (expertDistribution expert u η es).expect (fun j => u (expert j) e) :=
    Bounded.Dist.expect_map ..
  unfold policyValue
  rw [value_of_action_independent μ u _ (isPolicyMeasure_detPolicy _) (fun _ => pure) hp T [] [] rfl,
    value_of_action_independent μ u _ (isPolicyMeasure_hedgePolicy expert u η) P hw T [] [] rfl,
    (isPolicyMeasure_detPolicy _).nil,(isPolicyMeasure_hedgePolicy expert u η).nil,ENNReal.toReal_one,one_mul,one_mul]
  simp_rw [uniformPayoff,hwPayoff]
  apply outcome_regret_le μ hμ
  intro es he
  simpa only [← he] using hedge_path_regret expert u hB hu hη es i

/-- Uniform minimax regret across a finite credal family of action-independent environments.
For a positive horizon, payoff bound, and logarithmic cardinality the witness uses
exponential weights over one optimal fixed action from each environment. -/
theorem knightian_credal_regret_le_of_action_independent [DecidableEq A]
    (μ : I → List E → ℝ≥0∞) (hμ : ∀ i, Stream.IsMeasure (μ i))
    (u : A → E → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) (T : ℕ) :
    ∃ π : List A → List E → ℝ≥0∞, IsPolicyMeasure π ∧ ∀ i a,
      policyValue (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) T (detPolicy (fun _ _ => a)) -
        policyValue (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) T π ≤
        B * Real.sqrt (2 * T * Real.log (Fintype.card I)) := by
  let score (i : I) (a : A) := policyValue (actionIndependentEnv (μ i)) (fun _ => 1)
    (stagePayoff u) T (detPolicy (fun _ _ => a))
  have best (i : I) : ∃ b, ∀ a, score i a ≤ score i b := by
    obtain ⟨b,_,hb⟩ := univ.exists_mem_eq_sup' univ_nonempty (score i)
    exact ⟨b, fun a => (le_sup' (score i) (mem_univ a)).trans_eq hb⟩
  choose expert he using best
  by_cases hI : Fintype.card I ≤ 1
  · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hI
    let j : I := Classical.choice inferInstance
    refine ⟨detPolicy (fun _ _ => expert j), isPolicyMeasure_detPolicy _, fun i a => ?_⟩
    have hi : expert j = expert i := congrArg expert (Subsingleton.elim _ _)
    exact (sub_nonpos.mpr (show score i a ≤ score i (expert j) by rw [hi]; exact he i a)).trans
      (mul_nonneg hB (Real.sqrt_nonneg _))
  by_cases hzero : T = 0
  · subst T
    exact ⟨detPolicy (fun _ _ => default),isPolicyMeasure_detPolicy _,by simp [policyValue]⟩
  by_cases hzeroB : B = 0
  · subst B
    have hz (a : A) (e : E) := abs_nonpos_iff.mp (hu a e)
    have hr (as : List A) (es : List E) : stagePayoff u as es = 0 := by
      unfold stagePayoff
      split <;> simp [hz]
    have hv (i : I) (π : List A → List E → ℝ≥0∞) (n : ℕ) (as : List A) (es : List E) :
        policyValueFrom (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) π as es n = 0 := by
      induction n generalizing as es with
      | zero => rfl
      | succ n ih => simp [policyValueFrom,ih,hr]
    exact ⟨detPolicy (fun _ _ => default),isPolicyMeasure_detPolicy _,by simp [policyValue,hv]⟩
  let L := Real.log (Fintype.card I)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (lt_of_not_ge hI))
  have hT : 0 < (T : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
  have hB' := lt_of_le_of_ne hB (Ne.symm hzeroB)
  let s := Real.sqrt (2 * T * L)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let η := s / (T * B)
  have hη : 0 < η := div_pos hs (mul_pos hT hB')
  have hs2 : s^2 = 2 * T * L := Real.sq_sqrt (by positivity)
  have heq : (L + T * B^2 * η^2 / 2) / η = B * s := by
    have hL' : L = s^2/(2*T) := (eq_div_iff (by positivity)).mpr (by linarith)
    dsimp only [η]
    rw [hL']
    field_simp
    ring
  refine ⟨hedgePolicy expert u η,isPolicyMeasure_hedgePolicy ..,fun i a => ?_⟩
  exact ((sub_le_sub_right (he i a) _).trans (hedgePolicy_regret_le expert u hB hu hη (μ i) (hμ i) T i)).trans_eq heq

/-- The same Hedge policy controls the difference of lower expected payoffs under
every crisp infradistribution over the environment index. The comparator may depend
on that index, and each environment keeps its index throughout the horizon. -/
theorem knightian_credal_regret_le_crisp [DecidableEq A] [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : I → List E → ℝ≥0∞) (hμ : ∀ i, Stream.IsMeasure (μ i))
    (u : A → E → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) (T : ℕ) :
    ∃ π : List A → List E → ℝ≥0∞, IsPolicyMeasure π ∧ ∀ (H : InfraDist I), H.IsCrisp → ∀ a : I → A,
      H.eval (fun i => policyValue (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) T
        (detPolicy (fun _ _ => a i))) -
      H.eval (fun i => policyValue (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) T π) ≤
        B * Real.sqrt (2 * T * Real.log (Fintype.card I)) := by
  obtain ⟨π,hπ,h⟩ := knightian_credal_regret_le_of_action_independent μ hμ u hB hu T
  refine ⟨π,hπ,fun H hH a => ?_⟩
  let V i := policyValue (actionIndependentEnv (μ i)) (fun _ => 1) (stagePayoff u) T π
  let c := B * Real.sqrt (2 * T * Real.log (Fintype.card I))
  apply sub_le_iff_le_add'.mpr
  rw [← H.eval_add_const_of_isCrisp hH (BoundedMeasurable.of_fintype V) c]
  exact H.eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _)
    (fun i => sub_le_iff_le_add'.mp (h i (a i)))

end Hedge

end SOA.Embedded

#print axioms SOA.Embedded.InfraMDP.optimal_two_step_semidirect
#print axioms SOA.Embedded.InfraMDP.finite_bellman_optimality
#print axioms SOA.Embedded.InfraMDP.policyFiniteValue_eq_iInf_selected
#print axioms SOA.Embedded.InfraMDP.bellman_optimality
#print axioms SOA.Embedded.isChronMeasure_firstActionEnv
#print axioms SOA.Embedded.policyValue_firstActionEnv
#print axioms SOA.Embedded.knightian_credal_regret_lower_bound
#print axioms SOA.Embedded.not_knightian_credal_regret_le
#print axioms SOA.Embedded.isChronMeasure_actionIndependentEnv
#print axioms SOA.Embedded.isPolicyMeasure_hedgePolicy
#print axioms SOA.Embedded.hedgePolicy_regret_le
#print axioms SOA.Embedded.knightian_credal_regret_le_of_action_independent
#print axioms SOA.Embedded.knightian_credal_regret_le_crisp
