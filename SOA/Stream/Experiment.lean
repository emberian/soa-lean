import SOA.Stream.Exception

/-!
# Repeated existence-relevant experiments: address, census and exception rules

An *experiment* has a prior over finitely many worlds, a set of candidate observers who exist in
each world, and an outcome that a surviving observer then sees. A *bridge* chooses, in each world,
whose stream is output: a sub-probability distribution on the observers who exist there. Together
they give a sub-probability distribution on what is seen next (`Experiment.Bridge.emit`), and the
rule that applies the same bridge at every experiment an observer lives through is a kernel on
the prefix tree (`Experiment.Bridge.rule`). Observations are observer-specific
(`reveal : W → O → α`). Normalisation is part of the types: bridges have mass
at most `1` in every world, rules have mass at most `1` at every node, and mixture weights lie in
`ℝ≥0∞` with sum at most `1`.

* The **address bridge** names one of the candidate observers uniformly and outputs nothing if
  nobody is there. Its rule loses mass at every experiment (the observer may not exist). Its
  normalisation weights each world by its number of observers: this is SIA.
* The **census bridge** lists the observers who exist and picks one uniformly. Its rule predicts
  the world prior of the outcome: this is SSA with the experiment's subjects as reference class.

## Scope: read this before the results

* The repeated world `Experiment.pow` is repeated *duplication*: its observers are lineages, in
  every world at least one lineage exists, and in the repeated incubator all lineages see the
  same coins. It is Armstrong's paradigm anthropic event repeated, not his single-observer
  "existence-relevant evidence".
* The semimeasure that the repeated incubator yields for the address bridge is `leaky`
  (`incubator_address_rule`, `Experiment.pathProb_address_rule_ofFn`), and
  `leaky ≤ halfer` on every history (`leaky_le_halfer`).
* `thirder` is **not** derived from the repeated world. It is the per-step normalisation of
  `leaky` (`incubator_address_normalizedRule`), entered as a direct stream model; no bridge on
  `pow n` is shown to produce it, and a resampling program that did would carry its own prior
  weight (a different code, not shown to be lower or higher). The results below about `thirder` are results about that direct model, and
  sampling from `thirder.law` is a choice of bridge, not a choice of world.
* On single-observer existence filters the address and census bridges are the same bridge
  (`Experiment.addressBridge_rule_eq_censusBridge_rule`).

## The incubator

For the incubator (a fair coin; heads: one observer, tails: two; the observer then sees the
coin), the rules are `leaky = (1/4, 1/2)` for the address bridge and `halfer = (1/2, 1/2)` for the
census bridge (`incubator_address_rule`, `incubator_census_rule`).

## Main results

* `Experiment.posterior_address_div_census`, `Experiment.cond_mixture_filterThenEvent`:
  **Armstrong's situation.** After any number of single-observer existence filters the posterior
  odds of address against census are the prior odds, and the first multi-observer event is
  predicted by the prior mixture of the two bridges.

* `ae_tendsto_halfer_div_thirder`, `ae_tendsto_thirder_div_halfer`: an observer who witnesses
  the coin of one incubator-like event after another tells the direct model `thirder` and the
  census rule `halfer` apart: the
  likelihood ratio of the wrong one tends to `0` almost surely.
* `cond_mixture_heads_after_heads`, `cond_mixture_heads_after_tails`: already one witnessed coin
  moves the weights. The equal mixture predicts heads with probability `13/30` after a head and
  `17/42` after a tail. This is analogous to the `4/7` vs `6/11` of
  `lanes/audit-fable/C1_MixHistory.lean`, not a normalised version of it: it is for the direct
  model `thirder`, not for a bridge on a world.
* `inv_three_le_cond_mixture`, `cond_mixture_le_inv_two`, `cond_mixture_ne_three_fifths`: every
  mixture of the two rules predicts heads with a probability in `[1/3, 1/2]`. The value `3/5`,
  which the one-shot toy model reached with weights `a = -1`, `c = 2`
  (`SOA.labelPost_mix_slot_census`), is excluded.
* `validates_thirder_of_hack`, `not_validates_hack`: at a one-shot event, with the thirder rule
  and the hack "thirder everywhere except here, where it is a halfer" in the prior with weights
  `a₀`, `a₁`, the history validates the thirder rule at every level `ε ≥ a₁ / (a₀ + a₁)`, and
  for `ε < 1/7` it then does not validate the hack. The condition is on the prior weights alone.
* `pathProb_leaky`: the address rule that halts on an empty address assigns a history of `n`
  experiments `(3/4)ⁿ` times the probability its normalisation assigns: it loses `(3/4)ⁿ` to
  empty addresses (a missed address, not a death).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace SOA.Stream

/-! ### Experiments and bridges -/

/-- An existence-relevant experiment: a prior over finitely many worlds, the candidate observers
who exist in each world, and the outcome that a surviving observer sees afterwards. -/
structure Experiment (W O α : Type*) [Fintype W] where
  /-- The prior probability of each world. -/
  prior : W → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ w, prior w = 1
  /-- The candidate observers who exist in each world. -/
  alive : W → Finset O
  /-- What the observer `o` sees in the world `w`, if it exists there. -/
  reveal : W → O → α

namespace Experiment

variable {W O α : Type*} [Fintype W] [Fintype O]

/-- A bridge for an experiment: in each world, a sub-probability distribution on the observers
who exist there. The missing mass belongs to programs that output nobody's stream. -/
structure Bridge (E : Experiment W O α) where
  /-- The weight of outputting observer `o`'s stream in world `w`. -/
  sel : W → O → ℝ≥0∞
  /-- In every world the selection weights have total mass at most `1`. -/
  sum_le_one : ∀ w, ∑ o, sel w o ≤ 1
  /-- Only the stream of an observer who exists can be output. -/
  sel_eq_zero : ∀ w o, o ∉ E.alive w → sel w o = 0

variable {E : Experiment W O α}

namespace Bridge

/-- The total weight of the observers selected in the world `w`. -/
noncomputable def mass (b : E.Bridge) (w : W) : ℝ≥0∞ := ∑ o, b.sel w o

variable [DecidableEq α]

/-- The sub-probability that the stream that is output next shows the outcome `a`. -/
noncomputable def emit (b : E.Bridge) (a : α) : ℝ≥0∞ :=
  ∑ w, E.prior w * ∑ o, if E.reveal w o = a then b.sel w o else 0

/-- When all observers of a world see the same thing, the bridge matters only through its
mass. -/
theorem emit_eq_of_reveal_const (b : E.Bridge) (r : W → α) (hr : ∀ w o, E.reveal w o = r w)
    (a : α) : b.emit a = ∑ w, if r w = a then E.prior w * b.mass w else 0 := by
  simp only [emit, hr]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : r w = a <;> simp [h, mass]

variable [Fintype α]

theorem sum_emit (b : E.Bridge) : ∑ a, b.emit a = ∑ w, E.prior w * b.mass w := by
  simp only [emit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [mass]

theorem sum_emit_le_one (b : E.Bridge) : ∑ a, b.emit a ≤ 1 := by
  rw [sum_emit, ← E.sum_prior]
  exact Finset.sum_le_sum fun w _ => (mul_le_mul_right (b.sum_le_one w) _).trans (mul_one _).le

/-- The rule that applies the bridge at every experiment. It is a sub-probability kernel: the
stream ends when nobody is selected. -/
noncomputable def rule (b : E.Bridge) : Kernel α := ⟨fun _ => b.emit, fun _ => b.sum_emit_le_one⟩

/-- The normalised rule: the bridge conditioned on selecting somebody. -/
noncomputable def normalizedRule (b : E.Bridge) : Kernel α where
  toFun _ a := b.emit a / ∑ a', b.emit a'
  sum_le_one _ := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact ENNReal.div_self_le_one

end Bridge

section Rules

variable (E) [DecidableEq O]

/-- The **address bridge**: name one of the candidate observers uniformly; if nobody is there,
output nothing. -/
noncomputable def addressBridge : E.Bridge where
  sel w o := if o ∈ E.alive w then (Fintype.card O : ℝ≥0∞)⁻¹ else 0
  sum_le_one w := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (Finset.card_le_univ _).trans' (Finset.card_le_card Finset.inter_subset_right)
  sel_eq_zero w o ho := ite_eq_right ho

/-- The **census bridge**: list the observers who exist and pick one uniformly. -/
noncomputable def censusBridge : E.Bridge where
  sel w o := if o ∈ E.alive w then ((E.alive w).card : ℝ≥0∞)⁻¹ else 0
  sum_le_one w := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ENNReal.div_self_le_one
  sel_eq_zero w o ho := ite_eq_right ho

/-- The address bridge selects somebody with probability proportional to the number of observers
(the SIA weighting). -/
theorem mass_addressBridge (w : W) :
    E.addressBridge.mass w = (E.alive w).card / Fintype.card O := by
  simp only [Bridge.mass, addressBridge]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]

/-- The census bridge always selects somebody when somebody exists, whatever their number (the
SSA weighting). -/
theorem mass_censusBridge {w : W} (hw : (E.alive w).Nonempty) : E.censusBridge.mass w = 1 := by
  simp only [Bridge.mass, censusBridge]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast hw.card_pos.ne') (by simp)]

end Rules

/-! ### Repetition: the rule of a bridge is the bridge on the repeated world -/

section Pow

/-- A history of the rule of a bridge has the product of the one-experiment probabilities. -/
theorem Bridge.pathProb_rule [Fintype α] [DecidableEq α] (b : E.Bridge) (l : List α) :
    b.rule.pathProb l = (l.map b.emit).prod := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [Kernel.pathProb_append_singleton, ih, List.map_append, List.prod_append]
    simp [Bridge.rule]

variable (E)

/-- The world in which the experiment is run `n` times independently. A candidate observer is a
lineage: one candidate of the single experiment at every stage. It exists when every stage's
candidate does, and it sees all `n` outcomes. -/
noncomputable def pow (n : ℕ) : Experiment (Fin n → W) (Fin n → O) (Fin n → α) where
  prior ω := ∏ i, E.prior (ω i)
  sum_prior := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [E.sum_prior]
  alive ω := Fintype.piFinset fun i => E.alive (ω i)
  reveal ω o i := E.reveal (ω i) (o i)

variable {E}

/-- The bridge on the repeated world that applies `b` at every stage. -/
noncomputable def Bridge.pow (b : E.Bridge) (n : ℕ) : (E.pow n).Bridge where
  sel ω o := ∏ i, b.sel (ω i) (o i)
  sum_le_one ω := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_le_one fun i _ => b.sum_le_one _
  sel_eq_zero ω o ho := by
    obtain ⟨i, hi⟩ : ∃ i, o i ∉ E.alive (ω i) := by
      by_contra hcon
      exact ho (Fintype.mem_piFinset.2 fun i => not_not.1 fun hi => hcon ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (b.sel_eq_zero _ _ hi)

theorem Bridge.mass_pow (b : E.Bridge) (n : ℕ) (ω : Fin n → W) :
    (b.pow n).mass ω = ∏ i, b.mass (ω i) := by
  simp only [Bridge.mass, Bridge.pow]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **Repetition.** On the `n`-fold world, the bridge that applies `b` at every stage shows the
outcomes `x 0, …, x (n-1)` with the product of the one-experiment probabilities. -/
theorem Bridge.emit_pow [DecidableEq α] (b : E.Bridge) (n : ℕ) (x : Fin n → α) :
    (b.pow n).emit x = ∏ i, b.emit (x i) := by
  simp only [Bridge.emit]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
  rw [Fintype.prod_ite_zero]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (funext_iff.1 h₁) h₂
  · exact absurd (funext h₂) h₁
  · rfl

/-- **The rule of a bridge is the bridge on the repeated world.** The probability that the rule
`b.rule` assigns to a history of `n` outcomes is the probability that the `n`-fold world, with `b`
applied at every stage, shows that history. -/
theorem Bridge.pathProb_rule_ofFn [Fintype α] [DecidableEq α] (b : E.Bridge) (n : ℕ)
    (x : Fin n → α) : b.rule.pathProb (List.ofFn x) = (b.pow n).emit x := by
  rw [Bridge.pathProb_rule, Bridge.emit_pow, List.map_ofFn, List.prod_ofFn]
  rfl

variable (E) [DecidableEq O]

/-- The address bridge of the repeated world (a uniformly random lineage address) applies the
address bridge at every stage. -/
theorem addressBridge_pow_sel (n : ℕ) (ω : Fin n → W) (o : Fin n → O) :
    (E.pow n).addressBridge.sel ω o = (E.addressBridge.pow n).sel ω o := by
  simp only [addressBridge, Bridge.pow, pow, Fintype.mem_piFinset]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
  split_ifs <;> rfl

/-- The census bridge of the repeated world (a uniformly random existing lineage) applies the
census bridge at every stage. -/
theorem censusBridge_pow_sel (n : ℕ) (ω : Fin n → W) (o : Fin n → O) :
    (E.pow n).censusBridge.sel ω o = (E.censusBridge.pow n).sel ω o := by
  simp only [censusBridge, Bridge.pow, pow, Fintype.mem_piFinset]
  rw [Fintype.prod_ite_zero, Fintype.card_piFinset, Nat.cast_prod,
    ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)]
  split_ifs <;> rfl

/-- **The global address rule.** Naming a lineage address uniformly in the `n`-fold world shows
the history `x` with the probability that the address rule assigns to it. -/
theorem pathProb_address_rule_ofFn [Fintype α] [DecidableEq α] (n : ℕ) (x : Fin n → α) :
    E.addressBridge.rule.pathProb (List.ofFn x) = (E.pow n).addressBridge.emit x := by
  rw [Bridge.pathProb_rule_ofFn]
  simp only [Bridge.emit, addressBridge_pow_sel]

/-- **The global census rule.** Picking uniformly among the lineages that exist in the `n`-fold
world shows the history `x` with the probability that the census rule assigns to it. -/
theorem pathProb_census_rule_ofFn [Fintype α] [DecidableEq α] (n : ℕ) (x : Fin n → α) :
    E.censusBridge.rule.pathProb (List.ofFn x) = (E.pow n).censusBridge.emit x := by
  rw [Bridge.pathProb_rule_ofFn]
  simp only [Bridge.emit, censusBridge_pow_sel]

end Pow

/-! ### Single-observer existence filters, then one multi-observer event -/

section Filter

variable [DecidableEq O]

/-- **With one candidate observer the address and the census bridge coincide.** Evidence of the
kind "would I exist?" (one candidate, who exists in some worlds only) is treated identically by
the two bridges. -/
theorem addressBridge_sel_eq_censusBridge_sel (F : Experiment W Unit α) (w : W) (o : Unit) :
    F.addressBridge.sel w o = F.censusBridge.sel w o := by
  simp only [addressBridge, censusBridge]
  split_ifs with h
  · have : F.alive w = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩
    simp [this]
  · rfl

variable [Fintype α] [DecidableEq α]

/-- So the two bridges give the same rule on a single-observer experiment. -/
theorem addressBridge_rule_eq_censusBridge_rule (F : Experiment W Unit α) :
    F.addressBridge.rule = F.censusBridge.rule :=
  Kernel.ext fun _ a => by
    change F.addressBridge.emit a = F.censusBridge.emit a
    simp only [Bridge.emit, addressBridge_sel_eq_censusBridge_sel]

variable {W' : Type*} [Fintype W']

/-- Armstrong's situation as a stream rule: at every stage the observer passes the
single-observer existence filter `F` (on which the bridge does not matter), except at stage `m`,
where the experiment is `G`, with candidate observers `O`, and the bridge `b` is applied. -/
noncomputable def filterThenEvent (F : Experiment W Unit α) {G : Experiment W' O α}
    (b : G.Bridge) (m : ℕ) : Kernel α :=
  F.addressBridge.rule.exceptAt b.rule m

variable (F : Experiment W Unit α) (G : Experiment W' O α) (m : ℕ)

/-- **No history of existence filters separates address from census.** Up to the multi-observer
event, the address version and the census version of the rule give every history the same
probability. -/
theorem pathProb_filterThenEvent_eq {x : List α} (hx : x.length ≤ m) :
    (filterThenEvent F G.addressBridge m).pathProb x =
      (filterThenEvent F G.censusBridge m).pathProb x := by
  rw [filterThenEvent, filterThenEvent, Kernel.pathProb_exceptAt hx, Kernel.pathProb_exceptAt hx]

private theorem mixture_filterThenEvent (a₀ a₁ : ℝ≥0∞) {x : List α} (hx : x.length ≤ m) :
    mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) x =
      (a₀ + a₁) * F.addressBridge.rule.pathProb x := by
  simp only [mixture, tsum_bool, Bool.cond_false, Bool.cond_true, filterThenEvent,
    Kernel.pathProb_exceptAt hx]
  ring

/-- **Frozen odds.** In the prior that mixes the address version (weight `a₀`) and the census
version (weight `a₁`), after any history of at most `m` existence filters the posterior odds of
address against census are the prior odds. -/
theorem posterior_address_div_census {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≠ 0) (ha' : a₀ + a₁ ≠ ⊤)
    {x : List α} (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    posterior (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) false x /
      posterior (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) true x = a₀ / a₁ := by
  have htop := F.addressBridge.rule.pathProb_ne_top x
  rw [posterior_div_posterior false true
    (by rw [mixture_filterThenEvent F G m a₀ a₁ hx]; exact mul_ne_zero ha h0)
    (by rw [mixture_filterThenEvent F G m a₀ a₁ hx]; exact ENNReal.mul_ne_top ha' htop)]
  simp only [Bool.cond_false, Bool.cond_true, filterThenEvent, Kernel.pathProb_exceptAt hx]
  exact ENNReal.mul_div_mul_right _ _ h0 htop

/-- **The multi-observer event is predicted by the prior mixture.** After `m` existence filters,
the predicted probability of the outcome `b` of the event is the average of the address and the
census probabilities of `b`, with the *prior* weights. The filters have taught nothing about
which bridge to use. -/
theorem cond_mixture_filterThenEvent (a₀ a₁ : ℝ≥0∞) {x : List α} (hx : x.length = m)
    (h0 : F.addressBridge.rule.pathProb x ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb)) x [b] =
      (a₀ * G.addressBridge.emit b + a₁ * G.censusBridge.emit b) / (a₀ + a₁) := by
  have htop := F.addressBridge.rule.pathProb_ne_top x
  have hmem : x ∈ {y : List α | y.length = m} := hx
  have hstep : ∀ c : G.Bridge, (filterThenEvent F c m).pathProb (x ++ [b]) =
      F.addressBridge.rule.pathProb x * c.emit b := fun c => by
    rw [Kernel.pathProb_append_singleton, filterThenEvent, Kernel.pathProb_exceptAt hx.le,
      Kernel.exceptOn_apply_of_mem hmem]
    rfl
  rw [cond, mixture_filterThenEvent F G m a₀ a₁ hx.le]
  simp only [mixture, tsum_bool, Bool.cond_false, Bool.cond_true, hstep]
  have h1 : a₀ * (F.addressBridge.rule.pathProb x * G.addressBridge.emit b) +
      a₁ * (F.addressBridge.rule.pathProb x * G.censusBridge.emit b) =
      (a₀ * G.addressBridge.emit b + a₁ * G.censusBridge.emit b) *
        F.addressBridge.rule.pathProb x := by ring
  rw [h1, ENNReal.mul_div_mul_right _ _ h0 htop]

end Filter

end Experiment

/-! ### Coin rules -/

/-- The rule on coin streams that shows heads (`true`) with probability `p` and tails with
probability `q` at every step; the stream ends with the remaining probability. -/
noncomputable def coinRule (p q : ℝ≥0) (h : p + q ≤ 1) : Kernel Bool where
  toFun _ b := bif b then (p : ℝ≥0∞) else q
  sum_le_one _ := by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact_mod_cast h

theorem coinRule_isStochastic {p q : ℝ≥0} (h : p + q = 1) : (coinRule p q h.le).IsStochastic :=
  fun _ => by
    change ∑ b : Bool, (bif b then (p : ℝ≥0∞) else q) = 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact_mod_cast h

/-- A coin rule gives a history with `i` heads and `j` tails probability `pⁱ qʲ`. -/
theorem pathProb_coinRule (p q : ℝ≥0) (h : p + q ≤ 1) (x : List Bool) :
    (coinRule p q h).pathProb x = ((p ^ x.count true * q ^ x.count false : ℝ≥0) : ℝ≥0∞) := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [Kernel.pathProb_append_singleton, ih]
    change _ * (bif b then (p : ℝ≥0∞) else q) = _
    cases b <;> simp [List.count_append, pow_succ] <;> ring

theorem pathProb_coinRule_ne_zero {p q : ℝ≥0} (h : p + q ≤ 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : List Bool) : (coinRule p q h).pathProb x ≠ 0 := by
  rw [pathProb_coinRule]
  exact ENNReal.coe_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq))

theorem cond_coinRule_true {p q : ℝ≥0} (h : p + q ≤ 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : List Bool) : cond (coinRule p q h).pathProb x [true] = p :=
  Kernel.cond_pathProb_singleton _ (pathProb_coinRule_ne_zero h hp hq x) true

private theorem third_add : (3⁻¹ : ℝ≥0) + 2 / 3 = 1 := by
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

private theorem half_add : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

private theorem quarter_add : (4⁻¹ : ℝ≥0) + 2⁻¹ ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- The thirder rule as a direct stream model: every witnessed coin shows heads with probability
`1/3`. It is the per-step normalisation of `leaky`; it is not the rule of a bridge on the
repeated incubator. -/
noncomputable def thirder : Kernel Bool := coinRule 3⁻¹ (2 / 3) third_add.le

/-- The global halfer rule: every witnessed coin shows heads with probability `1/2`. -/
noncomputable def halfer : Kernel Bool := coinRule 2⁻¹ 2⁻¹ half_add.le

/-- The address rule that halts when the address is empty: heads `1/4`, tails `1/2`, and with
probability `1/4` the stream ends. -/
noncomputable def leaky : Kernel Bool := coinRule 4⁻¹ 2⁻¹ quarter_add

theorem thirder_isStochastic : thirder.IsStochastic := coinRule_isStochastic third_add

theorem halfer_isStochastic : halfer.IsStochastic := coinRule_isStochastic half_add

theorem thirder_pathProb_ne_zero (x : List Bool) : thirder.pathProb x ≠ 0 :=
  pathProb_coinRule_ne_zero _ (by simp) (by simp) x

theorem halfer_pathProb_ne_zero (x : List Bool) : halfer.pathProb x ≠ 0 :=
  pathProb_coinRule_ne_zero _ (by simp) (by simp) x

theorem cond_thirder_true (x : List Bool) : cond thirder.pathProb x [true] = 3⁻¹ := by
  rw [thirder, cond_coinRule_true _ (by simp) (by simp)]
  simp

theorem cond_halfer_true (x : List Bool) : cond halfer.pathProb x [true] = 2⁻¹ := by
  rw [halfer, cond_coinRule_true _ (by simp) (by simp)]
  simp

/-- **The halting address rule loses `(3/4)ⁿ` to empty addresses.** It gives a history of `n` experiments
`(3/4)ⁿ` times the probability that its normalisation, the thirder rule, gives it. -/
theorem pathProb_leaky (x : List Bool) :
    leaky.pathProb x = ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ x.length * thirder.pathProb x := by
  rw [leaky, thirder, pathProb_coinRule, pathProb_coinRule, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
    ENNReal.coe_inj, ← List.count_true_add_count_false x, pow_add]
  have h1 : (4⁻¹ : ℝ≥0) = 3 / 4 * 3⁻¹ := by
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  have h2 : (2⁻¹ : ℝ≥0) = 3 / 4 * (2 / 3) := by
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  rw [h1, h2, mul_pow, mul_pow]
  ring

/-- The halting address rule gives every history `2^{-#heads}` times what the halfer rule
gives it. -/
theorem leaky_mul_eq_halfer (x : List Bool) :
    leaky.pathProb x * 2 ^ x.count true = halfer.pathProb x := by
  rw [leaky, halfer, pathProb_coinRule, pathProb_coinRule]
  have : ((4⁻¹ : ℝ≥0) ^ x.count true * 2⁻¹ ^ x.count false) * 2 ^ x.count true =
      2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false := by
    have h4 : (4⁻¹ : ℝ≥0) = 2⁻¹ * 2⁻¹ := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    have h2 : (2⁻¹ : ℝ≥0) ^ x.count true * 2 ^ x.count true = 1 := by
      rw [← mul_pow]
      simp
    rw [h4, mul_pow]
    calc (2⁻¹ : ℝ≥0) ^ x.count true * 2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false * 2 ^ x.count true
        = 2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false *
            (2⁻¹ ^ x.count true * 2 ^ x.count true) := by ring
      _ = 2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false := by rw [h2, mul_one]
  exact_mod_cast this

/-- **In the repeated incubator the address rule never gains on the census rule.** The rule
that the repeated world yields for the address bridge is `leaky`, and it is below the halfer
rule on every history: no stream of witnessed coins moves weight from census to address. -/
theorem leaky_le_halfer (x : List Bool) : leaky.pathProb x ≤ halfer.pathProb x := by
  rw [← leaky_mul_eq_halfer]
  exact le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))

/-! ### The incubator -/

/-- The incubator: a fair coin (`true` is heads); on heads one of the two candidate observers
exists, on tails both do; the survivor then sees the coin. -/
noncomputable def incubator : Experiment Bool Bool Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {true} else Finset.univ
  reveal w _ := w

theorem incubator_address_emit_true : incubator.addressBridge.emit true = 4⁻¹ := by
  rw [Experiment.Bridge.emit_eq_of_reveal_const _ id fun _ _ => rfl]
  simp only [Experiment.mass_addressBridge, Fintype.sum_bool, incubator, id_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, Bool.cond_true,
    Finset.card_singleton, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat, one_div]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

theorem incubator_address_emit_false : incubator.addressBridge.emit false = 2⁻¹ := by
  rw [Experiment.Bridge.emit_eq_of_reveal_const _ id fun _ _ => rfl]
  simp only [Experiment.mass_addressBridge, Fintype.sum_bool, incubator, id_eq]
  simp only [Bool.true_eq_false, ite_false, ite_true, zero_add, Bool.cond_false,
    Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
  rw [ENNReal.div_self (by simp) (by simp), mul_one]

theorem incubator_census_emit (b : Bool) : incubator.censusBridge.emit b = 2⁻¹ := by
  have hm : ∀ w : Bool, incubator.censusBridge.mass w = 1 := fun w =>
    Experiment.mass_censusBridge _ (by cases w <;> simp [incubator])
  rw [Experiment.Bridge.emit_eq_of_reveal_const _ id fun _ _ => rfl]
  simp only [hm, mul_one, Fintype.sum_bool, id_eq]
  cases b <;> simp [incubator]

/-- The address rule of the incubator is the leaky rule `(1/4, 1/2)`. -/
theorem incubator_address_rule : incubator.addressBridge.rule = leaky :=
  Kernel.ext fun _ b => by
    cases b
    · exact incubator_address_emit_false.trans (by simp [leaky, coinRule])
    · exact incubator_address_emit_true.trans (by simp [leaky, coinRule])

/-- The census rule of the incubator is the halfer rule. -/
theorem incubator_census_rule : incubator.censusBridge.rule = halfer :=
  Kernel.ext fun _ b => by
    cases b <;> exact (incubator_census_emit _).trans (by simp [halfer, coinRule])

/-- The normalised address rule of the incubator is the thirder rule. -/
theorem incubator_address_normalizedRule : incubator.addressBridge.normalizedRule = thirder :=
  Kernel.ext fun _ b => by
    change incubator.addressBridge.emit b / ∑ a', incubator.addressBridge.emit a' = _
    rw [Fintype.sum_bool, incubator_address_emit_true, incubator_address_emit_false]
    have h4 : (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    have hne : (4⁻¹ : ℝ≥0) + 2⁻¹ ≠ 0 := by positivity
    cases b
    · rw [incubator_address_emit_false, h4, h2, ← ENNReal.coe_add, ← ENNReal.coe_div hne]
      change _ = ((2 / 3 : ℝ≥0) : ℝ≥0∞)
      rw [ENNReal.coe_inj, ← NNReal.coe_inj]
      push_cast
      norm_num
    · rw [incubator_address_emit_true, h4, h2, ← ENNReal.coe_add, ← ENNReal.coe_div hne]
      change _ = ((3⁻¹ : ℝ≥0) : ℝ≥0∞)
      rw [ENNReal.coe_inj, ← NNReal.coe_inj]
      push_cast
      norm_num

/-! ### History tells the direct model `thirder` and the census rule `halfer` apart -/

theorem affinity_thirder_halfer_le (x : List Bool) :
    Kernel.affinity thirder halfer x ≤ 99 / 100 := by
  have e : Kernel.affinity thirder halfer x = √(3⁻¹ * 2⁻¹) + √(2 / 3 * 2⁻¹) := by
    simp [Kernel.affinity, thirder, halfer, coinRule]
  rw [e]
  have h1 : √(3⁻¹ * 2⁻¹ : ℝ) ≤ 41 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : √(2 / 3 * 2⁻¹ : ℝ) ≤ 58 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

private theorem tendsto_prod_const :
    Tendsto (fun n => ∏ _k ∈ Finset.range n, (99 / 100 : ℝ)) atTop (𝓝 0) := by
  simp only [Finset.prod_const, Finset.card_range]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **Streams sampled from the thirder model refute the halfer rule.** (The sampling measure is
a choice of bridge: no world is "a thirder world".) Along almost every stream of witnessed coins
generated by the thirder rule, the likelihood ratio of the halfer rule to the thirder rule tends
to `0`. -/
theorem ae_tendsto_halfer_div_thirder : ∀ᵐ z ∂thirder.law,
    Tendsto (fun n => halfer.pathProb (z.take n) / thirder.pathProb (z.take n)) atTop (𝓝 0) :=
  Kernel.ae_tendsto_pathProb_div thirder_isStochastic (ρ := fun _ => 99 / 100)
    (fun _ => by norm_num) affinity_thirder_halfer_le tendsto_prod_const

/-- **Streams sampled from the halfer rule refute the thirder model.** -/
theorem ae_tendsto_thirder_div_halfer : ∀ᵐ z ∂halfer.law,
    Tendsto (fun n => thirder.pathProb (z.take n) / halfer.pathProb (z.take n)) atTop (𝓝 0) :=
  Kernel.ae_tendsto_pathProb_div halfer_isStochastic (ρ := fun _ => 99 / 100)
    (fun _ => by norm_num)
    (fun x => (Kernel.affinity_comm halfer thirder x).trans_le (affinity_thirder_halfer_le x))
    tendsto_prod_const

/-- **Validation of the thirder rule by its own streams** (§1.4): with the thirder and the
halfer rule in the prior, almost every thirder stream eventually validates the thirder rule at
every level. -/
theorem ae_eventually_validates_thirder {a₀ a₁ : ℝ≥0∞} (ha₀ : a₀ ≠ 0) (ha : a₀ + a₁ ≤ 1) :
    ∀ᵐ z ∂thirder.law, ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≤ 1 → ∀ᶠ n in atTop,
      Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then halfer.pathProb else thirder.pathProb)) thirder.pathProb
        (z.take n) ε :=
  Kernel.ae_eventually_validates thirder_isStochastic (ρ := fun _ => 99 / 100)
    (fun _ => by norm_num) affinity_thirder_halfer_le tendsto_prod_const ha₀ ha

/-- **The exception keeps its prior share**, for the incubator rules: along streams sampled from the `thirder` model, with
the thirder rule, the halfer rule and any rule "thirder, except halfer on `S`" in the prior, the
posterior weight of the exception rule before any node of `S` is reached is eventually between
`a 2 / (a 0 + a 2 + a 1 * δ)` and `a 2 / (a 2 + a 0)`. -/
theorem ae_exception_posterior_thirder (a : Fin 3 → ℝ≥0∞) :
    ∀ᵐ z ∂thirder.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ᶠ n in atTop, ∀ S : Set (List Bool),
      (∀ k < n, z.take k ∉ S) →
      a 2 / (a 0 + a 2 + a 1 * δ) ≤ posterior a
          ![thirder.pathProb, halfer.pathProb, (thirder.exceptOn halfer S).pathProb] 2
          (z.take n) ∧
        posterior a ![thirder.pathProb, halfer.pathProb, (thirder.exceptOn halfer S).pathProb] 2
          (z.take n) ≤ a 2 / (a 2 + a 0) :=
  Kernel.ae_exception_posterior thirder_isStochastic (ρ := fun _ => 99 / 100)
    (fun _ => by norm_num) affinity_thirder_halfer_le tendsto_prod_const a

/-! ### Mixtures of the direct model `thirder` and the census rule `halfer` -/

/-- The mixture of the thirder rule (weight `a`) and the halfer rule (weight `c`). -/
noncomputable def ruleMixture (a c : ℝ≥0∞) : List Bool → ℝ≥0∞ :=
  mixture (fun i : Bool => bif i then c else a)
    fun i => bif i then halfer.pathProb else thirder.pathProb

private theorem isSemimeasure_rules (i : Bool) :
    IsSemimeasure ((fun i => bif i then halfer.pathProb else thirder.pathProb) i) := by
  cases i <;> exact Kernel.isSemimeasure_pathProb _

theorem ruleMixture_apply (a c : ℝ≥0∞) (x : List Bool) :
    ruleMixture a c x = a * thirder.pathProb x + c * halfer.pathProb x := by
  simp only [ruleMixture, mixture, tsum_bool, Bool.cond_false, Bool.cond_true]

/-- Every mixture of the two rules predicts heads with probability at least `1/3`. -/
theorem inv_three_le_cond_mixture (a c : ℝ≥0∞) {x : List Bool} (h0 : ruleMixture a c x ≠ 0)
    (htop : ruleMixture a c x ≠ ⊤) : 3⁻¹ ≤ cond (ruleMixture a c) x [true] :=
  le_cond_mixture isSemimeasure_rules h0 htop fun i _ => by
    cases i
    · exact (cond_thirder_true x).ge
    · exact (ENNReal.inv_le_inv.2 (by norm_num)).trans (cond_halfer_true x).ge

/-- Every mixture of the two rules predicts heads with probability at most `1/2`. -/
theorem cond_mixture_le_inv_two (a c : ℝ≥0∞) (x : List Bool) :
    cond (ruleMixture a c) x [true] ≤ 2⁻¹ :=
  cond_mixture_le isSemimeasure_rules fun i => by
    cases i
    · exact (cond_thirder_true x).le.trans (ENNReal.inv_le_inv.2 (by norm_num))
    · exact (cond_halfer_true x).le

/-- **Negative weights are excluded.** The one-shot toy model's mixture formula gave `3/5` at
weights `a = -1`, `c = 2`. Here the weights are in `ℝ≥0∞` and no mixture of the two rules
predicts heads with probability `3/5` after any history. -/
theorem cond_mixture_ne_three_fifths (a c : ℝ≥0∞) (x : List Bool) :
    cond (ruleMixture a c) x [true] ≠ 3 / 5 := by
  refine ((cond_mixture_le_inv_two a c x).trans_lt ?_).ne
  refine (ENNReal.toReal_lt_toReal (by simp) (ENNReal.div_ne_top (by simp) (by simp))).1 ?_
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

private theorem ruleMixture_half (x : List Bool) :
    ruleMixture 2⁻¹ 2⁻¹ x = ((2⁻¹ * (3⁻¹ ^ x.count true * (2 / 3) ^ x.count false) +
      2⁻¹ * (2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false) : ℝ≥0) : ℝ≥0∞) := by
  rw [ruleMixture_apply, thirder, halfer, pathProb_coinRule, pathProb_coinRule]
  push_cast
  simp

/-- **The history moves the weights of the rules.** After one witnessed head, the equal mixture
of the direct model `thirder` and the census rule `halfer` predicts heads with probability
`13/30`. -/
theorem cond_mixture_heads_after_heads : cond (ruleMixture 2⁻¹ 2⁻¹) [true] [true] = 13 / 30 := by
  have e : (13 / 30 : ℝ≥0∞) = ((13 / 30 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [cond, ruleMixture_half, ruleMixture_half, e, ← ENNReal.coe_div (by positivity),
    ENNReal.coe_inj, ← NNReal.coe_inj]
  simp only [List.cons_append, List.nil_append, List.count_cons_self, List.count_nil,
    List.count_cons_of_ne (by decide : true ≠ false), zero_add]
  push_cast
  norm_num

/-- After one witnessed tail, the same mixture predicts heads with probability `17/42`. -/
theorem cond_mixture_heads_after_tails : cond (ruleMixture 2⁻¹ 2⁻¹) [false] [true] = 17 / 42 := by
  have e : (17 / 42 : ℝ≥0∞) = ((17 / 42 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [cond, ruleMixture_half, ruleMixture_half, e, ← ENNReal.coe_div (by positivity),
    ENNReal.coe_inj, ← NNReal.coe_inj]
  simp only [List.cons_append, List.nil_append, List.count_cons_self, List.count_nil,
    List.count_cons_of_ne (by decide : true ≠ false),
    List.count_cons_of_ne (by decide : false ≠ true), zero_add]
  push_cast
  norm_num

/-! ### The one-shot event and the hack -/

/-- Armstrong's description of Kosoy's model, taken relative to the direct model `thirder` (a
baseline that single-observer evidence does not establish): the thirder rule everywhere, except at time `m`, where the coin
is treated as a halfer would treat it. -/
noncomputable def hack (m : ℕ) : Kernel Bool := thirder.exceptAt halfer m

/-- The prior that mixes the thirder rule (weight `a₀`) and the hack at time `m` (weight `a₁`). -/
noncomputable def hackMixture (a₀ a₁ : ℝ≥0∞) (m : ℕ) : List Bool → ℝ≥0∞ :=
  mixture (fun i : Bool => bif i then a₁ else a₀)
    fun i => bif i then (hack m).pathProb else thirder.pathProb

/-- **The prediction at the one-shot event** is the prior-weighted average of `1/3` and `1/2`,
whatever the earlier history was. -/
theorem cond_hackMixture_true (a₀ a₁ : ℝ≥0∞) {m : ℕ} {x : List Bool} (hx : x.length = m) :
    cond (hackMixture a₀ a₁ m) x [true] = (a₀ * 3⁻¹ + a₁ * 2⁻¹) / (a₀ + a₁) := by
  have := Kernel.cond_mixture_exceptOn_singleton (κ := thirder) (κ' := halfer)
    (S := {y | y.length = m}) a₀ a₁ (Kernel.notMem_length_eq_of_prefix hx.le) hx
    (thirder_pathProb_ne_zero x) true
  rw [hackMixture, hack, Kernel.exceptAt, this]
  simp [thirder, halfer, coinRule]

/-- **The thirder rule is validated when the hack is expensive.** A history that has not reached
the designated event validates the thirder rule at every level `ε ≥ a₁ / (a₀ + a₁)`. -/
theorem validates_thirder_of_hack {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1) (ha₀ : a₀ ≠ 0) {m : ℕ}
    {x : List Bool} (hx : x.length ≤ m) {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε1 : ε ≤ 1) :
    Validates (hackMixture a₀ a₁ m) thirder.pathProb x ε :=
  Kernel.validates_of_exceptOn thirder_isStochastic ha ha₀ (Kernel.notMem_length_eq_of_prefix hx)
    (thirder_pathProb_ne_zero x) hε hε1

/-- **…and then the hack is not.** At the designated event, if the hack's prior share
`a₁ / (a₀ + a₁)` is at most `ε < 1/7`, the history does not validate the hack at level `ε`. -/
theorem not_validates_hack {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1) (ha₀ : a₀ ≠ 0) {m : ℕ}
    {x : List Bool} (hx : x.length = m) {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε7 : ε < 7⁻¹) :
    ¬ Validates (hackMixture a₀ a₁ m) (hack m).pathProb x ε := by
  intro hv
  have h0 : (hack m).pathProb x ≠ 0 := by
    rw [hack, Kernel.pathProb_exceptAt hx.le]
    exact thirder_pathProb_ne_zero x
  have hc : cond (hack m).pathProb x [true] = 2⁻¹ := by
    rw [Kernel.cond_pathProb_singleton _ h0, hack,
      Kernel.exceptOn_apply_of_mem (show x ∈ {y : List Bool | y.length = m} from hx)]
    simp [halfer, coinRule]
  exact not_validates_both hc (cond_thirder_true x) hε7
    ⟨hv, validates_thirder_of_hack ha ha₀ hx.le hε
      (hε7.le.trans (ENNReal.inv_le_one.2 (by norm_num)))⟩

/-- The hypotheses of the last two theorems are satisfiable: weights `1/2` on the thirder rule
and `1/16` on the hack, level `1/8`. -/
example {m : ℕ} {x : List Bool} (hx : x.length = m) :
    Validates (hackMixture 2⁻¹ 16⁻¹ m) thirder.pathProb x 8⁻¹ ∧
      ¬ Validates (hackMixture 2⁻¹ 16⁻¹ m) (hack m).pathProb x 8⁻¹ := by
  have hsum : (2⁻¹ : ℝ≥0∞) + 16⁻¹ ≤ 1 := by
    calc (2⁻¹ : ℝ≥0∞) + 16⁻¹ ≤ 2⁻¹ + 2⁻¹ := by gcongr; norm_num
      _ = 1 := ENNReal.inv_two_add_inv_two
  have hshare : (16⁻¹ : ℝ≥0∞) / (2⁻¹ + 16⁻¹) ≤ 8⁻¹ := by
    refine ENNReal.div_le_of_le_mul ?_
    calc (16⁻¹ : ℝ≥0∞) = 8⁻¹ * 2⁻¹ := by
          rw [← ENNReal.mul_inv (by simp) (by simp)]
          norm_num
      _ ≤ 8⁻¹ * (2⁻¹ + 16⁻¹) := by gcongr; exact le_self_add
  exact ⟨validates_thirder_of_hack hsum (by simp) hx.le hshare (ENNReal.inv_le_one.2 (by norm_num)),
    not_validates_hack hsum (by simp) hx hshare (ENNReal.inv_lt_inv.2 (by norm_num))⟩

/-! ### The rules inside a universal prior -/

open SOA.Solomonoff in
/-- The halfer rule is the semimeasure of the machine that copies its fair-coin tape. -/
theorem halfer_pathProb_eq_M_copyMachine (x : List Bool) :
    halfer.pathProb x = M copyMachine x := by
  rw [M_copyMachine, halfer, pathProb_coinRule, ← pow_add, List.count_true_add_count_false]
  simp [ENNReal.inv_pow]

open SOA.Solomonoff in
/-- **A direct stream model inside Solomonoff's prior.** The explicit universal machine's `M` is
exactly `2^{-k}` times the halfer rule plus a semimeasure, for some code length `k`; so every
history validates the halfer rule for it at level `1 - 2^{-k} * halfer(h) / M(h)`. -/
theorem exists_universalMachine_eq_halfer_add :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M (universalMachine Bool) h = 2⁻¹ ^ k * halfer.pathProb h + ρ h) ∧
      ∀ h, Validates (M (universalMachine Bool)) halfer.pathProb h
        (1 - 2⁻¹ ^ k * halfer.pathProb h / M (universalMachine Bool) h) := by
  obtain ⟨w, hw⟩ := universalMachine_universal Bool copyMachine
  have hhalf : halfer.pathProb = M copyMachine := funext halfer_pathProb_eq_M_copyMachine
  refine ⟨w.length, residual (universalMachine Bool) fun _ : Unit => w,
    isSemimeasure_residual _ _, fun h => ?_, fun h => ?_⟩
  · rw [hhalf]
    exact hw.M_eq_add_residual h
  · rw [hhalf]
    refine hw.validates fun h0 => ?_
    have := hw.dominates h
    rw [h0, M_copyMachine] at this
    simp at this

end SOA.Stream
