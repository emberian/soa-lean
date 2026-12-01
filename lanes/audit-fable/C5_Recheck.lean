import SOA.Stream.Experiment
/-! Re-check: (1) the "census at every stage" rule really is `filterThenEvent F G.censusBridge m`
(the definition uses the address rule for the filter stages of both versions); (2) the frozen-odds
theorem has a non-vacuous instance with a genuinely lossy filter and the incubator as the event. -/
open SOA.Stream SOA.Stream.Experiment
open scoped ENNReal

example {W W' O α : Type*} [Fintype W] [Fintype W'] [Fintype O] [DecidableEq O] [Fintype α]
    [DecidableEq α] (F : Experiment W Unit α) (G : Experiment W' O α) (m : ℕ) :
    F.censusBridge.rule.exceptAt G.censusBridge.rule m = filterThenEvent F G.censusBridge m := by
  rw [filterThenEvent, addressBridge_rule_eq_censusBridge_rule]

/-- a single-observer filter: fair coin, the observer exists only on tails, and then sees `false`. -/
noncomputable def filt : Experiment Bool Unit Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then ∅ else {()}
  reveal w _ := w

example : filt.addressBridge.emit false = 2⁻¹ ∧ filt.addressBridge.emit true = 0 := by
  constructor <;>
    simp [Bridge.emit, addressBridge, filt, Fintype.sum_bool]

/-- prediction of heads at the incubator event after m filters: prior mixture of 1/4 and 1/2. -/
example (a₀ a₁ : ℝ≥0∞) (m : ℕ) (x : List Bool) (hx : x.length = m)
    (h0 : filt.addressBridge.rule.pathProb x ≠ 0) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent filt incubator.censusBridge m).pathProb
          else (filterThenEvent filt incubator.addressBridge m).pathProb)) x [true] =
      (a₀ * 4⁻¹ + a₁ * 2⁻¹) / (a₀ + a₁) := by
  rw [cond_mixture_filterThenEvent filt incubator m a₀ a₁ hx h0, incubator_address_emit_true,
    incubator_census_emit]
