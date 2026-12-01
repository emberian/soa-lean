import SOA.Stream.UniversalMixture
import SOA.Stream.Experiment

/-!
# Experiments, bridges and Armstrong's situation inside a universal `M`

`SOA.Stream.Experiment` studies the address and the census bridge in mixtures whose weights are
chosen by hand. Here the weights are those of one decomposition of `M U`: `2^{-V.KP}` for an
arbitrary prefix machine `V` on the hypothesis labels, times the weight `2^{-k}` of one code of
the universal monotone machine `U`. All statements about
`M U` are for the binary alphabet, because Levin's theorem (`SOA.Solomonoff.Levin`) is proved
for bits only.

## Problems are semimeasures that a universal machine contains

A finite experiment with rational prior and a rational bridge gives a rational stream rule
(`Experiment.Bridge.isComputable_rule`); its semimeasure is the semimeasure of a monotone
machine (`Experiment.Bridge.exists_monoMachine_M_eq`), and for a universal `U` it is a component
of `M U` with the weight `2^{-k}` of a code (`Experiment.Bridge.exists_M_eq_add`). The same holds
for every computable rational kernel (`Kernel.IsComputable.exists_monoMachine_M_eq`,
`Kernel.IsComputable.exists_M_eq_add`), and two of them appear together with frozen odds on
the histories where they agree (`Kernel.IsComputable.exists_frozen_odds`).

## Status against ARCHITECTURE.md, "Stronger approaches" item 1

**Not met.** Item 1 asks for bridges as computable programs weighted by `2^{-K}`, mixed over
all computable bridges inside `M U`, with frozen odds as a theorem about `M U`. This file has a
two-bridge family indexed by `(bridge bit, event time)` and, for each prefix machine `V` on
those indices, one decomposition of `M U`. The weights and odds below belong to that
decomposition: they change with `V`, from `⊤` to `0`
(`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero`; these two examples
are degenerate, one component having weight `0`, and no example with two different finite odds
is formalised). The label
`(false, m)` or `(true, m)` is not a description of a bridge, so `V.KP` of it is not a bridge
complexity. What item 1 needs: a family over encoded bridge tables (a `Primcodable` type of
rational bridges of `G`, so that `KP` is the complexity of the bridge itself), and a weight
that does not depend on the decomposition (`componentWeight`) with bounds on both sides.

## One decomposition of `M U` containing both versions

`Experiment.eventFamily F b₀ b₁ (s, m)` is the rule "single-observer existence filters `F`,
except at time `m`, where the bridge `b₀` (`s = false`) or `b₁` (`s = true`) is applied to the
experiment `G`". With `b₀` the address and `b₁` the census bridge these are the hypotheses of
`Experiment.posterior_address_div_census`, for every event time at once.

* `Experiment.exists_M_eq_filterThenEvent_add`: for a universal `U` and any prefix machine `V`
  on the indices there is one constant `k` such that for every `m`

    `M U = 2^{-k} 2^{-V.KP (false, m)} * φ₀ + 2^{-k} 2^{-V.KP (true, m)} * φ₁ + ρ`

  with `ρ` a semimeasure.
* `Experiment.exists_weight_le_componentWeight`: these two weights are lower bounds for the
  component weights of the two versions in `M U`. Nothing else is proved about the component
  weights.
* `Experiment.share_filterThenEvent_div`, `Experiment.share_filterThenEvent_le`: in any `ν` of
  this form, after a history of at most `m` filters the two components have shares in the ratio
  of their weights, and neither exceeds its weight's share of the two.
* `Experiment.cond_filterThenEvent_eq`: the prediction at the event is
  `share₀ * b₀.emit o + share₁ * b₁.emit o + ρ (x ++ [o]) / ν x`. The last term is not
  controlled and can carry almost all of the prediction.
* `Experiment.exists_filterThenEvent_frozen_odds`: the two statements for `ν = M U` and the
  decomposition above.
* `PrefixMachine.Optimal.twoPowNeg_KP_flip_le`: for an optimal `V` on `Bool × ℕ`, flipping the
  Boolean label changes `2^{-V.KP}` by at most a factor `2 ^ c`. This is invariance of prefix
  complexity under a computable bijection of the labels; it is not a fact about bridges.
* `Experiment.share_filterThenEvent_div_append`: once the outcome `o` of the event has been
  seen, the odds have moved by `b₀.emit o / b₁.emit o`.

## Validation

* `Experiment.le_one_sub_share_filterThenEvent`,
  `Experiment.exists_filterThenEvent_one_sub_share_ge`: bounds on one certificate. The level
  `1 - share` that a component of this decomposition certifies through `validates_share` is at
  least the prior share of the other component, hence at least `1 / (1 + 2 ^ c)` for an optimal
  `V`. This does not bound the level at which `M U` validates either version: other parts of
  `M U` can validate a version at a level at most any given `ε ≠ 0` while this bound holds.
* `not_validates_half_and_quarter`: for every `ν` whatever, two models that give a continuation
  the probabilities `1/2` and `1/4` are not both validated at levels up to `1/8`. Nothing about
  universality or observers is used.
* `Kernel.IsComputable.exists_universal_validates`: every computable kernel is validated, after
  any history it allows and at a level at most any given `ε ≠ 0`, by some universal machine
  (the switch construction).
* `Experiment.exists_universal_validates_filterThenEvent`,
  `exists_universal_validates_census_not_address`,
  `exists_universal_validates_address_not_census`: these two generic facts applied to the
  versions of the event. For each `m` there is a universal machine, depending on `m`, that
  validates the census version and not the address version, and another that does the opposite.
  The same holds for any two computable kernels whose predictions are `1/2` and `1/4`.
-/

open scoped ENNReal NNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Rational numbers in `ℝ≥0∞` -/

/-- `x : ℝ≥0∞` is a nonnegative rational number. -/
def IsRat (x : ℝ≥0∞) : Prop := ∃ r : ℚ≥0, x = ((r : ℝ≥0) : ℝ≥0∞)

namespace IsRat

variable {x y : ℝ≥0∞}

theorem zero : IsRat 0 := ⟨0, by simp⟩

theorem add (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r + s, by push_cast; rfl⟩

theorem mul (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r * s, by push_cast; rfl⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsRat (fun _ _ => add) zero h

theorem inv_natCast {n : ℕ} (hn : n ≠ 0) : IsRat ((n : ℝ≥0∞)⁻¹) :=
  ⟨(n : ℚ≥0)⁻¹, by
    rw [NNRat.cast_inv, NNRat.cast_natCast, ENNReal.coe_inv (by exact_mod_cast hn),
      ENNReal.coe_natCast]⟩

/-- A rational number is a fraction of natural numbers. -/
theorem exists_natCast_div (hx : IsRat x) : ∃ n d : ℕ, x = (n : ℝ≥0∞) / d := by
  obtain ⟨r, rfl⟩ := hx
  refine ⟨r.num, r.den, ?_⟩
  rw [NNRat.cast_def, ENNReal.coe_div (by exact_mod_cast r.den_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

end IsRat

/-! ### Computable kernels are semimeasures of machines -/

/-- **A computable rational stream rule is the semimeasure of a monotone machine** (Levin's
theorem; binary alphabet). -/
theorem Kernel.IsComputable.exists_monoMachine_M_eq {κ : Kernel Bool} (hκ : κ.IsComputable) :
    ∃ T : MonoMachine Bool, M T = κ.pathProb :=
  SOA.Solomonoff.exists_monoMachine_M_eq hκ.lowerSemicomputable_pathProb κ.pathProb_nil
    κ.isSemimeasure_pathProb.add_le_bool

/-- **A computable rational stream rule sits inside every universal `M`** with the weight
`2^{-k}` of a code, the rest being a semimeasure (binary alphabet). -/
theorem Kernel.IsComputable.exists_M_eq_add {κ : Kernel Bool} (hκ : κ.IsComputable)
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * κ.pathProb h + ρ h :=
  hU.exists_M_eq_add_of_lowerSemicomputable hκ.lowerSemicomputable_pathProb κ.pathProb_nil
    κ.isSemimeasure_pathProb.add_le_bool

/-- **Two computable rules inside a universal `M`, with frozen odds.** For a universal `U` and
computable rational kernels `κ₀`, `κ₁` on bits there are code lengths `k₀`, `k₁` and a
semimeasure `ρ` with `M U = 2^{-k₀} * κ₀ + 2^{-k₁} * κ₁ + ρ`; and on every history to which the
two rules give the same nonzero probability, their posterior shares of `M U` are in the ratio
`2^{-k₀} / 2^{-k₁}` of the code weights, and the share of `κ₀` is at most
`2^{-k₀} / (2^{-k₀} + 2^{-k₁})`. The codes are the ones the universal machine provides; other
programs for the same rules are part of `ρ`. -/
theorem Kernel.IsComputable.exists_frozen_odds {κ₀ κ₁ : Kernel Bool} (h₀ : κ₀.IsComputable)
    (h₁ : κ₁.IsComputable) {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k₀ k₁ : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h = 2⁻¹ ^ k₀ * κ₀.pathProb h + 2⁻¹ ^ k₁ * κ₁.pathProb h + ρ h) ∧
      ∀ h, κ₀.pathProb h = κ₁.pathProb h → κ₁.pathProb h ≠ 0 →
        share (M U) κ₀.pathProb (2⁻¹ ^ k₀) h / share (M U) κ₁.pathProb (2⁻¹ ^ k₁) h =
            2⁻¹ ^ k₀ / 2⁻¹ ^ k₁ ∧
          share (M U) κ₀.pathProb (2⁻¹ ^ k₀) h ≤ 2⁻¹ ^ k₀ / (2⁻¹ ^ k₀ + 2⁻¹ ^ k₁) := by
  obtain ⟨T₀, hT₀⟩ := h₀.exists_monoMachine_M_eq
  obtain ⟨T₁, hT₁⟩ := h₁.exists_monoMachine_M_eq
  obtain ⟨k₀, k₁, ρ, hρ, hM⟩ := hU.exists_M_eq_add_add T₀ T₁
  rw [hT₀, hT₁] at hM
  refine ⟨k₀, k₁, ρ, hρ, hM, fun h heq h0 => ⟨?_, ?_⟩⟩
  · refine share_div_share_of_eq ?_ ?_ heq h0 (κ₁.pathProb_ne_top h)
      ((isSemimeasure_M U).ne_top h)
    · rw [hM, add_assoc]
      exact le_self_add
    · rw [hM]
      exact le_add_self.trans le_self_add
  · refine share_le_of_eq ?_ heq h0 (κ₁.pathProb_ne_top h)
    rw [hM]
    exact le_self_add

/-- **Every computable kernel is validated by some universal machine**, after any history it
allows and at a level at most any given `ε ≠ 0` (`exists_universal_validates`, the switch
construction). No experiment and no bridge is involved. -/
theorem Kernel.IsComputable.exists_universal_validates {κ : Kernel Bool} (hκ : κ.IsComputable)
    {x : List Bool} (hx : κ.pathProb x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine Bool, Universal U ∧ ∃ ε₀ ≤ ε, Validates (M U) κ.pathProb x ε₀ := by
  obtain ⟨T, hT⟩ := hκ.exists_monoMachine_M_eq
  obtain ⟨U, hU, ε₀, hε₀, hv⟩ :=
    SOA.Stream.exists_universal_validates (universalMachine_universal Bool) T (by rwa [hT]) hε
  exact ⟨U, hU, ε₀, hε₀, hT ▸ hv⟩

namespace Experiment

variable {W W' O : Type*} [Fintype W] [Fintype W'] [Fintype O]

/-! ### Rational experiments and bridges -/

section Rational

variable {α : Type*} {E : Experiment W O α}

/-- An experiment with rational prior probabilities. -/
def IsRational (E : Experiment W O α) : Prop := ∀ w, IsRat (E.prior w)

/-- A bridge with rational selection weights. As the worlds and observers are finitely many,
such a bridge is a finite table of rationals: a computable bridge. -/
def Bridge.IsRational (b : E.Bridge) : Prop := ∀ w o, IsRat (b.sel w o)

theorem Bridge.isRat_emit [DecidableEq α] (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) (a : α) : IsRat (b.emit a) :=
  IsRat.sum fun w _ => (hE w).mul (IsRat.sum fun o _ => by
    split_ifs
    exacts [hb w o, IsRat.zero])

/-- The address bridge is rational. -/
theorem isRational_addressBridge [DecidableEq O] (E : Experiment W O α) :
    E.addressBridge.IsRational := fun w o => by
  simp only [addressBridge]
  split_ifs
  · have : Nonempty O := ⟨o⟩
    exact IsRat.inv_natCast Fintype.card_ne_zero
  · exact IsRat.zero

/-- The census bridge is rational. -/
theorem isRational_censusBridge [DecidableEq O] (E : Experiment W O α) :
    E.censusBridge.IsRational := fun w o => by
  simp only [censusBridge]
  split_ifs with h
  · exact IsRat.inv_natCast (Finset.card_pos.2 ⟨o, h⟩).ne'
  · exact IsRat.zero

end Rational

/-! ### Problems inside `M` -/

section InM

variable {α : Type} [Fintype α] [Primcodable α] [DecidableEq α] {E : Experiment W O α}

/-- **The rule of a rational bridge on a rational experiment is a computable kernel.** -/
theorem Bridge.isComputable_rule (hE : E.IsRational) {b : E.Bridge} (hb : b.IsRational) :
    b.rule.IsComputable :=
  Kernel.IsComputableFamily.of_finite fun _ a => by
    obtain ⟨n, d, h⟩ := (b.isRat_emit hE hb a).exists_natCast_div
    exact ⟨n, d, fun _ => h⟩

/-- **Problems inside `M`.** The stream rule of a rational bridge on a rational experiment with
binary outcomes is the semimeasure of a monotone machine. -/
theorem Bridge.exists_monoMachine_M_eq {E : Experiment W O Bool} (hE : E.IsRational)
    {b : E.Bridge} (hb : b.IsRational) : ∃ T : MonoMachine Bool, M T = b.rule.pathProb :=
  (b.isComputable_rule hE hb).exists_monoMachine_M_eq

/-- The same machine gives every history `x` of `n` outcomes the probability that the `n`-fold
world, with the bridge applied at every stage, shows `x`. -/
theorem Bridge.exists_monoMachine_M_ofFn_eq {E : Experiment W O Bool} (hE : E.IsRational)
    {b : E.Bridge} (hb : b.IsRational) :
    ∃ T : MonoMachine Bool, ∀ (n : ℕ) (x : Fin n → Bool), M T (List.ofFn x) = (b.pow n).emit x := by
  obtain ⟨T, hT⟩ := b.exists_monoMachine_M_eq hE hb
  exact ⟨T, fun n x => by rw [hT, Bridge.pathProb_rule_ofFn]⟩

/-- **Problems inside a universal `M`.** For a universal `U`, the stream rule of a rational
bridge on a rational experiment with binary outcomes is a component of `M U`, with the weight
`2^{-k}` of a code: `M U = 2^{-k} * rule + ρ` for a semimeasure `ρ`. -/
theorem Bridge.exists_M_eq_add {E : Experiment W O Bool} (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * b.rule.pathProb h + ρ h :=
  (b.isComputable_rule hE hb).exists_M_eq_add hU

end InM

/-! ### Filters, then an event: the two versions in one semimeasure -/

section Filter

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Experiment W Unit α)
  {G : Experiment W' O α} {b b₀ b₁ : G.Bridge} {m : ℕ} {x : List α}

/-- Up to the event, the rule gives a history the probability of the filters. -/
theorem pathProb_filterThenEvent (b : G.Bridge) (hx : x.length ≤ m) :
    (filterThenEvent F b m).pathProb x = F.addressBridge.rule.pathProb x := by
  rw [filterThenEvent, Kernel.pathProb_exceptAt hx]

/-- At the event, the outcome `o` has the probability that the bridge gives it. -/
theorem pathProb_filterThenEvent_append_singleton (b : G.Bridge) (hx : x.length = m) (o : α) :
    (filterThenEvent F b m).pathProb (x ++ [o]) = F.addressBridge.rule.pathProb x * b.emit o := by
  rw [Kernel.pathProb_append_singleton, pathProb_filterThenEvent F b hx.le, filterThenEvent,
    Kernel.exceptOn_apply_of_mem (show x ∈ {y : List α | y.length = m} from hx)]
  rfl

/-- The prediction of the rule at the event is the bridge's. -/
theorem cond_filterThenEvent (b : G.Bridge) (hx : x.length = m)
    (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α) :
    cond (filterThenEvent F b m).pathProb x [o] = b.emit o := by
  rw [cond, pathProb_filterThenEvent_append_singleton F b hx, pathProb_filterThenEvent F b hx.le,
    mul_comm, ENNReal.mul_div_cancel_right h0 (Kernel.pathProb_ne_top _ _)]

variable {ν ρ : List α → ℝ≥0∞} {a₀ a₁ : ℝ≥0∞}

/-- **Frozen odds.** In a semimeasure that contains the `b₀`-version with weight `a₀` and the
`b₁`-version with weight `a₁`, after any history of at most `m` filters the posterior shares of
the two are in the ratio `a₀ / a₁`. -/
theorem share_filterThenEvent_div
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (htop : ν x ≠ ⊤) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ x /
      share ν (filterThenEvent F b₁ m).pathProb a₁ x = a₀ / a₁ := by
  refine share_div_share_of_eq ?_ ?_ ?_ ?_ (Kernel.pathProb_ne_top _ _) htop
  · rw [hν, add_assoc]
    exact le_self_add
  · rw [hν]
    exact le_add_self.trans le_self_add
  · rw [pathProb_filterThenEvent F b₀ hx, pathProb_filterThenEvent F b₁ hx]
  · rwa [pathProb_filterThenEvent F b₁ hx]

/-- **Neither version gains on the other.** After any history of at most `m` filters, the
posterior share of the `b₀`-version is at most its prior share `a₀ / (a₀ + a₁)` of the two. -/
theorem share_filterThenEvent_le
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ x ≤ a₀ / (a₀ + a₁) := by
  refine share_le_of_eq (φ' := (filterThenEvent F b₁ m).pathProb) ?_ ?_ ?_
    (Kernel.pathProb_ne_top _ _)
  · rw [hν]
    exact le_self_add
  · rw [pathProb_filterThenEvent F b₀ hx, pathProb_filterThenEvent F b₁ hx]
  · rwa [pathProb_filterThenEvent F b₁ hx]

/-- **The level certified by one version is at least the prior share of the other.** The
validation level `1 - share` that the `b₀`-component certifies (`validates_share`) is at least
`a₁ / (a₀ + a₁)` on every history of at most `m` filters. -/
theorem le_one_sub_share_filterThenEvent
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    a₁ / (a₀ + a₁) ≤ 1 - share ν (filterThenEvent F b₀ m).pathProb a₀ x := by
  by_cases hs0 : a₀ + a₁ = 0
  · rw [(add_eq_zero.1 hs0).2, ENNReal.zero_div]
    exact zero_le
  by_cases hstop : a₀ + a₁ = ⊤
  · rw [hstop, ENNReal.div_top]
    exact zero_le
  have hsum : a₁ / (a₀ + a₁) + a₀ / (a₀ + a₁) = 1 := by
    rw [ENNReal.div_add_div_same, add_comm, ENNReal.div_self hs0 hstop]
  rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)) hsum]
  exact tsub_le_tsub_left (share_filterThenEvent_le F hν hx h0) 1

/-- **The prediction at the event.** In a semimeasure that contains the two versions, the
predicted probability of the outcome `o` of the event is the share-weighted sum of the two
bridges' probabilities of `o`, plus the part of the remainder. The remainder term
`ρ (x ++ [o]) / ν x` is not controlled: the two shares can be arbitrarily small, and then it
carries almost all of the prediction. -/
theorem cond_filterThenEvent_eq
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α) :
    cond ν x [o] = share ν (filterThenEvent F b₀ m).pathProb a₀ x * b₀.emit o +
      share ν (filterThenEvent F b₁ m).pathProb a₁ x * b₁.emit o + ρ (x ++ [o]) / ν x := by
  rw [cond_eq_share_add_share_add (Kernel.isSemimeasure_pathProb _)
    (Kernel.isSemimeasure_pathProb _) hν, cond_filterThenEvent F b₀ hx h0,
    cond_filterThenEvent F b₁ hx h0]

/-- **After the event the odds have moved.** Once the outcome `o` of the event has been seen,
the posterior shares of the two versions are in the ratio `a₀ * b₀.emit o / (a₁ * b₁.emit o)`. -/
theorem share_filterThenEvent_div_append
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α)
    (hν0 : ν (x ++ [o]) ≠ 0) (htop : ν (x ++ [o]) ≠ ⊤) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ (x ++ [o]) /
      share ν (filterThenEvent F b₁ m).pathProb a₁ (x ++ [o]) =
        a₀ * b₀.emit o / (a₁ * b₁.emit o) := by
  have hF := Kernel.pathProb_ne_top F.addressBridge.rule x
  simp only [share, pathProb_filterThenEvent_append_singleton F _ hx, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hν0)) (Or.inr (ENNReal.inv_ne_zero.2 htop)),
    inv_inv, ← mul_assoc a₁, mul_comm a₁, mul_assoc _ a₁,
    ENNReal.mul_inv (Or.inl h0) (Or.inl hF)]
  calc a₀ * (F.addressBridge.rule.pathProb x * b₀.emit o) * (ν (x ++ [o]))⁻¹ *
        ((F.addressBridge.rule.pathProb x)⁻¹ * (a₁ * b₁.emit o)⁻¹ * ν (x ++ [o]))
      = a₀ * b₀.emit o * (a₁ * b₁.emit o)⁻¹ *
          (F.addressBridge.rule.pathProb x * (F.addressBridge.rule.pathProb x)⁻¹) *
          (ν (x ++ [o]) * (ν (x ++ [o]))⁻¹) := by ring
    _ = a₀ * b₀.emit o * (a₁ * b₁.emit o)⁻¹ := by
        rw [ENNReal.mul_inv_cancel h0 hF, ENNReal.mul_inv_cancel hν0 htop, mul_one, mul_one]

end Filter

/-! ### Armstrong's situation inside a universal `M`: one decomposition -/

section Universal

variable (F : Experiment W Unit Bool) {G : Experiment W' O Bool}

/-- The hypotheses of Armstrong's situation for all event times: existence filters `F`, and at
time `p.2` the bridge `b₀` (`p.1 = false`) or `b₁` (`p.1 = true`) on the experiment `G`. -/
noncomputable def eventFamily (b₀ b₁ : G.Bridge) (p : Bool × ℕ) : Kernel Bool :=
  filterThenEvent F (bif p.1 then b₁ else b₀) p.2

variable {F}

/-- For rational experiments and bridges the hypotheses are a uniformly computable family. -/
theorem isComputableFamily_eventFamily (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    Kernel.IsComputableFamily (eventFamily F b₀ b₁) := by
  have hfilter : Kernel.IsComputableFamily fun _ : Bool => F.addressBridge.rule :=
    Kernel.IsComputableFamily.of_finite fun _ a => by
      obtain ⟨n, d, h⟩ :=
        (F.addressBridge.isRat_emit hF F.isRational_addressBridge a).exists_natCast_div
      exact ⟨n, d, fun _ => h⟩
  have hevent : Kernel.IsComputableFamily fun s : Bool => (bif s then b₁ else b₀).rule :=
    Kernel.IsComputableFamily.of_finite fun s a => by
      have hs : (bif s then b₁ else b₀).IsRational := by cases s <;> assumption
      obtain ⟨n, d, h⟩ := (Bridge.isRat_emit hG hs a).exists_natCast_div
      exact ⟨n, d, fun _ => h⟩
  exact hfilter.exceptAt hevent

/-- **Armstrong's situation inside a universal `M`: one decomposition.** The weights are those
of the decomposition that `V` produces, not weights of the hypotheses in `M U`. Let `U` be a
universal monotone machine on
bits, `F` a rational single-observer filter, `b₀`, `b₁` rational bridges on a rational
experiment `G`, and `V` any prefix machine on the indices `(bridge, event time)`. There is one
constant `k` such that for every event time `m`

  `M U = 2^{-k} 2^{-V.KP (false, m)} * φ₀ + 2^{-k} 2^{-V.KP (true, m)} * φ₁ + ρ`,

where `φ₀`, `φ₁` are the `b₀`- and the `b₁`-version of "filters, then the event at time `m`"
and `ρ` is a semimeasure. -/
theorem exists_M_eq_filterThenEvent_add {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      ∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h := by
  obtain ⟨k, ρ, hρ, hM⟩ := hU.exists_M_eq_mixture_twoPowNeg_KP_add V
    (isComputableFamily_eventFamily hF hG h₀ h₁).lowerSemicomputable_pathProb
    fun p => Kernel.isSemimeasure_pathProb _
  refine ⟨k, fun m => ?_⟩
  have hsum : ∑' p, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP p) ≤ 1 := by
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))
      V.tsum_twoPowNeg_KP_le_one).trans (one_mul _).le
  exact exists_eq_add_add_of_mixture hsum (fun p => Kernel.isSemimeasure_pathProb _) hρ
    (M_nil U).le hM (i := (false, m)) (j := (true, m)) (by simp)

/-- **The weights of the decomposition are lower bounds for the component weights.** With the
hypotheses of `exists_M_eq_filterThenEvent_add`, for every event time `m` the weights
`2^{-k} 2^{-V.KP (false, m)}` and `2^{-k} 2^{-V.KP (true, m)}` are at most
`componentWeight (M U)` of the `b₀`- and of the `b₁`-version (`le_componentWeight`, with the
other version added to the remainder). No upper bound on the component weights is proved. -/
theorem exists_weight_le_componentWeight {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ,
      2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) ≤
        componentWeight (M U) (filterThenEvent F b₀ m).pathProb ∧
      2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) ≤
        componentWeight (M U) (filterThenEvent F b₁ m).pathProb := by
  obtain ⟨k, hk⟩ := exists_M_eq_filterThenEvent_add hU V hF hG h₀ h₁
  refine ⟨k, fun m => ?_⟩
  obtain ⟨ρ, hρ, hM⟩ := hk m
  have key : ∀ (a a' : ℝ≥0∞) (φ φ' : List Bool → ℝ≥0∞), IsSemimeasure φ' →
      (∀ h, M U h = a * φ h + a' * φ' h + ρ h) → a ≤ componentWeight (M U) φ := by
    intro a a' φ φ' hφ' hdec
    refine le_componentWeight (ρ := fun h => a' * φ' h + ρ h) ⟨?_, fun h s => ?_⟩
      (fun x => by rw [hdec, add_assoc])
    · calc a' * φ' [] + ρ [] ≤ M U [] := by rw [hdec, add_assoc]; exact le_add_self
        _ ≤ 1 := (M_nil U).le
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_right (hφ'.superadditive h s) _) (hρ.superadditive h s)
  exact ⟨key _ _ _ _ (Kernel.isSemimeasure_pathProb _) hM,
    key _ _ _ _ (Kernel.isSemimeasure_pathProb _) fun h => by
      rw [hM, add_comm (_ * (filterThenEvent F b₀ m).pathProb h)]⟩

/-- **Frozen odds and the prediction at the event, for one decomposition of `M U`.** The weights
and the odds are those of the decomposition that `V` produces; `V` is any prefix machine, and
another `V` gives other odds for the same `U`, hypotheses and history
(`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero`). With the hypotheses of
`exists_M_eq_filterThenEvent_add` there is one constant `k` such that for every event time `m`
the `b₀`-version `φ₀` and the `b₁`-version `φ₁` are components of `M U` with the weights
`a₀ = 2^{-k} 2^{-V.KP (false, m)}` and `a₁ = 2^{-k} 2^{-V.KP (true, m)}`, the rest `ρ` being a
semimeasure, and

* after every history `x` of at most `m` filters that the filters allow, the shares of these
  two components are in the ratio `2^{-V.KP (false, m)} / 2^{-V.KP (true, m)}`, whatever `x` is;
* at the event (`x` of length `m`), `M U` predicts the outcome `o` with probability
  `share₀ * b₀.emit o + share₁ * b₁.emit o + ρ (x ++ [o]) / M U x`, where the last term is not
  controlled. -/
theorem exists_filterThenEvent_frozen_odds {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h) ∧
      (∀ x : List Bool, x.length ≤ m → F.addressBridge.rule.pathProb x ≠ 0 →
        share (M U) (filterThenEvent F b₀ m).pathProb
            (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x /
          share (M U) (filterThenEvent F b₁ m).pathProb
            (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x =
          twoPowNeg (V.KP (false, m)) / twoPowNeg (V.KP (true, m))) ∧
      ∀ x : List Bool, x.length = m → F.addressBridge.rule.pathProb x ≠ 0 → ∀ o : Bool,
        cond (M U) x [o] =
          share (M U) (filterThenEvent F b₀ m).pathProb
              (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x * b₀.emit o +
            share (M U) (filterThenEvent F b₁ m).pathProb
              (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x * b₁.emit o +
            ρ (x ++ [o]) / M U x := by
  obtain ⟨k, hk⟩ := exists_M_eq_filterThenEvent_add hU V hF hG h₀ h₁
  refine ⟨k, fun m => ?_⟩
  obtain ⟨ρ, hρ, hM⟩ := hk m
  refine ⟨ρ, hρ, hM, fun x hx h0 => ?_, fun x hx h0 o => cond_filterThenEvent_eq F hM hx h0 o⟩
  rw [share_filterThenEvent_div F hM hx h0 ((isSemimeasure_M U).ne_top x)]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

/-- **Prefix complexity is invariant under flipping a Boolean label.** For an optimal prefix
machine `V` on `Bool × ℕ`, the computable bijection `(s, m) ↦ (!s, m)` changes `2^{-V.KP}` by at
most a constant factor `2 ^ c` (coding theorem, `PrefixMachine.Optimal.le_twoPowNeg_KP`). The
constant depends on `V` only. This is a fact about labels: `V.KP (s, m)` is the complexity of
the pair `(s, m)`, not of a bridge. -/
theorem _root_.SOA.Solomonoff.PrefixMachine.Optimal.twoPowNeg_KP_flip_le
    {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ (s : Bool) (m : ℕ),
      twoPowNeg (V.KP (!s, m)) ≤ 2 ^ c * twoPowNeg (V.KP (s, m)) := by
  have hcomp : Computable fun p : Bool × ℕ => (!p.1, p.2) :=
    (Primrec.pair (Primrec.not.comp Primrec.fst) Primrec.snd).to_comp
  have hsum : ∑' p : Bool × ℕ, twoPowNeg (V.KP (!p.1, p.2)) ≤ 1 :=
    (((Equiv.boolNot).prodCongr (Equiv.refl ℕ)).tsum_eq fun p => twoPowNeg (V.KP p)).trans_le
      V.tsum_twoPowNeg_KP_le_one
  obtain ⟨c, hc⟩ := hV.le_twoPowNeg_KP (V.lowerSemicomputable_twoPowNeg_KP.comp hcomp) hsum
  exact ⟨c, fun s m => hc (s, m)⟩

/-- **A bound on the certificate of one decomposition.** Let `V` be optimal and let `c` be a
constant of label-flip invariance for `V` (`PrefixMachine.Optimal.twoPowNeg_KP_flip_le`; it is
a function of `V` only, fixed before `U`). In the decomposition of
`exists_M_eq_filterThenEvent_add`, after every history `x` of at most `m` filters that the
filters allow, the level `1 - share` that either component certifies through `validates_share`
is at least `1 / (1 + 2 ^ c)`.

This bounds that certificate and nothing else. It does not bound the level at which `M U`
validates a version: for every `ε ≠ 0` some universal `U` validates the census version at a
level at most `ε` while this bound holds for the same `U` and history
(`exists_universal_validates_filterThenEvent`). -/
theorem exists_filterThenEvent_one_sub_share_ge {U : MonoMachine Bool} (hU : Universal U)
    {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) {c : ℕ}
    (hc : ∀ (s : Bool) (m : ℕ), twoPowNeg (V.KP (!s, m)) ≤ 2 ^ c * twoPowNeg (V.KP (s, m)))
    (hF : F.IsRational) (hG : G.IsRational)
    {b₀ b₁ : G.Bridge} (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h) ∧
      ∀ x : List Bool, x.length ≤ m → F.addressBridge.rule.pathProb x ≠ 0 →
        (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ 1 - share (M U) (filterThenEvent F b₀ m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x ∧
        (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ 1 - share (M U) (filterThenEvent F b₁ m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x := by
  obtain ⟨k, hk⟩ := exists_M_eq_filterThenEvent_add hU V hF hG h₀ h₁
  refine ⟨k, fun m => ?_⟩
  obtain ⟨ρ, hρ, hM⟩ := hk m
  -- the prior share of one weight against another within the factor `2 ^ c`
  have key : ∀ {a a' : ℝ≥0∞}, a' ≠ 0 → a' ≠ ⊤ → a ≤ 2 ^ c * a' →
      (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ a' / (a + a') := by
    intro a a' ha0 hatop hle
    calc (1 + 2 ^ c : ℝ≥0∞)⁻¹ = 1 * a' / ((1 + 2 ^ c) * a') := by
          rw [ENNReal.mul_div_mul_right _ _ ha0 hatop, one_div]
      _ = a' / (2 ^ c * a' + a') := by rw [one_mul, add_mul, one_mul, add_comm]
      _ ≤ a' / (a + a') := ENNReal.div_le_div_left (by gcongr) _
  have hw0 : ∀ p, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP p) ≠ 0 := fun p =>
    mul_ne_zero (by simp) fun h0 => (hV.KP_lt_top p).ne (twoPowNeg_eq_zero_iff.1 h0)
  have hwtop : ∀ p, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP p) ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top (by simp) (twoPowNeg_ne_top _)
  have hscale : ∀ s : Bool, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (!s, m)) ≤
      2 ^ c * (2⁻¹ ^ k * twoPowNeg (V.KP (s, m))) := fun s => by
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (hc s m)
  have hM' : ∀ h, M U h =
      2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h +
      2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h + ρ h :=
    fun h => by rw [hM, add_comm (_ * (filterThenEvent F b₀ m).pathProb h)]
  refine ⟨ρ, hρ, hM, fun x hx h0 => ⟨?_, ?_⟩⟩
  · exact (key (hw0 (true, m)) (hwtop (true, m)) (hscale true)).trans
      (le_one_sub_share_filterThenEvent F hM hx h0)
  · exact (key (hw0 (false, m)) (hwtop (false, m)) (hscale false)).trans
      (le_one_sub_share_filterThenEvent F hM' hx h0)

/-- **The generic switch result, applied at the event.** This is
`Kernel.IsComputable.exists_universal_validates` for the `b`-version, together with
`Validates.one_sub_mul_le_add`, which holds for every `ν`; nothing specific to experiments or
bridges enters, and the machine depends on `b`, `m`, `x` and `ε`. Let `b` be a rational bridge
and `x` a history of `m` filters that the filters allow. For every `ε ≠ 0` some universal
machine validates the `b`-version after `x` at a level `ε₀ ≤ ε`; and then, if `x` validates the
`b'`-version of any other bridge at a level `ε'`, the two bridges' probabilities of every
outcome `o` of the event satisfy both
`(1 - ε₀) * b.emit o ≤ (1 - ε') * b'.emit o + ε'` and
`(1 - ε') * b'.emit o ≤ (1 - ε₀) * b.emit o + ε₀`. -/
theorem exists_universal_validates_filterThenEvent (hF : F.IsRational) (hG : G.IsRational)
    {b : G.Bridge} (hb : b.IsRational) (b' : G.Bridge) {m : ℕ} {x : List Bool}
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine Bool, Universal U ∧ ∃ ε₀ ≤ ε,
      Validates (M U) (filterThenEvent F b m).pathProb x ε₀ ∧
      ∀ (ε' : ℝ≥0∞) (o : Bool), Validates (M U) (filterThenEvent F b' m).pathProb x ε' →
        (1 - ε₀) * b.emit o ≤ (1 - ε') * b'.emit o + ε' ∧
        (1 - ε') * b'.emit o ≤ (1 - ε₀) * b.emit o + ε₀ := by
  obtain ⟨T, hT⟩ := ((isComputableFamily_eventFamily hF hG hb hb).isComputable
    (false, m)).exists_monoMachine_M_eq
  have hT' : M T = (filterThenEvent F b m).pathProb := hT
  have hTx : M T x ≠ 0 := by rwa [hT', pathProb_filterThenEvent F b hx.le]
  obtain ⟨U, hU, ε₀, hε₀, hv⟩ :=
    exists_universal_validates (universalMachine_universal Bool) T hTx hε
  rw [hT'] at hv
  refine ⟨U, hU, ε₀, hε₀, hv, fun ε' o hv' => ?_⟩
  have h1 := hv.one_sub_mul_le_add hv' [o]
  have h2 := hv'.one_sub_mul_le_add hv [o]
  rw [cond_filterThenEvent F b hx h0, cond_filterThenEvent F b' hx h0] at h1 h2
  exact ⟨h1, h2⟩

end Universal

end Experiment

/-! ### The incubator after survival filters -/

/-- A single-observer existence filter: a fair coin; the one candidate observer exists on heads
only, and then sees `true` ("I am still here"). -/
noncomputable def survival : Experiment Bool Unit Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {()} else ∅
  reveal _ _ := true

private theorem isRat_inv_two : IsRat 2⁻¹ := by
  have := IsRat.inv_natCast (n := 2) two_ne_zero
  rwa [Nat.cast_ofNat] at this

theorem survival_isRational : survival.IsRational := fun _ => isRat_inv_two

theorem incubator_isRational : incubator.IsRational := fun _ => isRat_inv_two

theorem survival_address_emit_true : survival.addressBridge.emit true = 2⁻¹ := by
  simp [Experiment.Bridge.emit, Experiment.addressBridge, survival]

/-- A history of `m` survivals has probability `2^{-m}` under the filter. -/
theorem survival_pathProb_replicate (m : ℕ) :
    survival.addressBridge.rule.pathProb (List.replicate m true) = 2⁻¹ ^ m := by
  rw [Experiment.Bridge.pathProb_rule, List.map_replicate, List.prod_replicate,
    survival_address_emit_true]

private theorem not_seven_sixteenths_le :
    ¬ ((1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ 4⁻¹ + 8⁻¹) := by
  intro h
  have h8 : (8⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le h8 ENNReal.one_ne_top] at hr
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
  norm_num at hr

/-- **No prior validates two models with predictions `1/2` and `1/4`, both at levels up to
`1/8`.** This holds for every `ν`: nothing about universal machines, observers or bridges is
used. It is the machine-independent half of the two instances below. -/
theorem not_validates_half_and_quarter {ν φ φ' : List Bool → ℝ≥0∞} {x h' : List Bool}
    (hφ : cond φ x h' = 2⁻¹) (hφ' : cond φ' x h' = 4⁻¹) {ε ε' : ℝ≥0∞} (hε : ε ≤ 8⁻¹)
    (hε' : ε' ≤ 8⁻¹) : ¬ (Validates ν φ x ε ∧ Validates ν φ' x ε') := by
  rintro ⟨hv, hv'⟩
  have h := hv.one_sub_mul_le_add hv' h'
  rw [hφ, hφ'] at h
  refine not_seven_sixteenths_le ?_
  calc (1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ (1 - ε) * 2⁻¹ := by gcongr
    _ ≤ (1 - ε') * 4⁻¹ + ε' := h
    _ ≤ 4⁻¹ + 8⁻¹ := by
        gcongr
        exact (mul_le_mul_left tsub_le_self _).trans (one_mul _).le

/-- **An instance of two generic facts** (`Kernel.IsComputable.exists_universal_validates` and
`not_validates_half_and_quarter`); the same statement holds for any two computable kernels with
predictions `1/2` and `1/4`. For each `m` there is a universal machine, depending on `m`, for
which the census version is validated and the address version is not: after `m` survival
filters, at the incubator, it validates the census (halfer) version at a level at most `1/8`
and does not validate the address version at any level up to `1/8`. -/
theorem exists_universal_validates_census_not_address (m : ℕ) :
    ∃ U : MonoMachine Bool, Universal U ∧
      (∃ ε₀ ≤ 8⁻¹, Validates (M U)
        (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb
        (List.replicate m true) ε₀) ∧
      ∀ ε' ≤ 8⁻¹, ¬ Validates (M U)
        (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb
        (List.replicate m true) ε' := by
  obtain ⟨U, hU, ε₀, hε₀, hv, hother⟩ :=
    Experiment.exists_universal_validates_filterThenEvent survival_isRational
      incubator_isRational incubator.isRational_censusBridge incubator.addressBridge
      (x := List.replicate m true) (List.length_replicate ..)
      (by rw [survival_pathProb_replicate]; simp) (ε := 8⁻¹) (by simp)
  refine ⟨U, hU, ⟨ε₀, hε₀, hv⟩, fun ε' hε' hv' => not_seven_sixteenths_le ?_⟩
  have h := (hother ε' true hv').1
  rw [incubator_census_emit, incubator_address_emit_true] at h
  calc (1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ (1 - ε₀) * 2⁻¹ := by gcongr
    _ ≤ (1 - ε') * 4⁻¹ + ε' := h
    _ ≤ 4⁻¹ + 8⁻¹ := by
        gcongr
        exact (mul_le_mul_left tsub_le_self _).trans (one_mul _).le

/-- **The same generic instance with the roles exchanged.** For each `m` there is a universal
machine, depending on `m`, for which the address version is validated and the census version is
not: after `m` survival filters, at the incubator, it validates the
address version at a level at most `1/8` and does not validate the census (halfer) version at
any level up to `1/8`. -/
theorem exists_universal_validates_address_not_census (m : ℕ) :
    ∃ U : MonoMachine Bool, Universal U ∧
      (∃ ε₀ ≤ 8⁻¹, Validates (M U)
        (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb
        (List.replicate m true) ε₀) ∧
      ∀ ε' ≤ 8⁻¹, ¬ Validates (M U)
        (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb
        (List.replicate m true) ε' := by
  obtain ⟨U, hU, ε₀, hε₀, hv, hother⟩ :=
    Experiment.exists_universal_validates_filterThenEvent survival_isRational
      incubator_isRational incubator.isRational_addressBridge incubator.censusBridge
      (x := List.replicate m true) (List.length_replicate ..)
      (by rw [survival_pathProb_replicate]; simp) (ε := 8⁻¹) (by simp)
  refine ⟨U, hU, ⟨ε₀, hε₀, hv⟩, fun ε' hε' hv' => not_seven_sixteenths_le ?_⟩
  have h := (hother ε' true hv').2
  rw [incubator_census_emit, incubator_address_emit_true] at h
  calc (1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ (1 - ε') * 2⁻¹ := by gcongr
    _ ≤ (1 - ε₀) * 4⁻¹ + ε₀ := h
    _ ≤ 4⁻¹ + 8⁻¹ := by
        gcongr
        exact (mul_le_mul_left tsub_le_self _).trans (one_mul _).le

/-! ### The odds depend on the decomposition -/

private theorem KP_pure_ne {a b : Bool × ℕ} (h : b ≠ a) : (PrefixMachine.pure a).KP b = ⊤ := by
  unfold PrefixMachine.KP
  have : {q : List Bool | b ∈ (PrefixMachine.pure a).run q} = ∅ := by
    ext q
    simp only [PrefixMachine.pure, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp [h]
  rw [this, Set.image_empty, sInf_empty]

/-- **The odds of `Experiment.exists_filterThenEvent_frozen_odds` are not odds "in `M U`".** For
every universal `U`, a prefix machine `V` exists for which the decomposition of `M U` that `V`
produces gives the address version against the census version the odds `⊤`, at the event time
`0` and the empty history. The example is degenerate: `V = pure (false, 0)` gives the census
component the weight `0`. -/
theorem exists_prefixMachine_odds_eq_top {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, 0)) *
          (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, 0)) *
          (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb h + ρ h) ∧
      share (M U) (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = ⊤ := by
  refine ⟨PrefixMachine.pure (false, 0), ?_⟩
  obtain ⟨k, hk⟩ := Experiment.exists_filterThenEvent_frozen_odds hU
    (PrefixMachine.pure (false, 0)) survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, hρ, hM, hodds, -⟩ := hk 0
  refine ⟨k, ρ, hρ, hM, ?_⟩
  rw [hodds [] le_rfl (by simp), PrefixMachine.KP_pure, KP_pure_ne (by simp)]
  simp

/-- For the same `U`, the same two hypotheses and the same history, another prefix machine gives
a decomposition of `M U` with the odds `0`. Degenerate in the same way: `V = pure (true, 0)`
gives the address component the weight `0`. -/
theorem exists_prefixMachine_odds_eq_zero {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, 0)) *
          (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, 0)) *
          (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb h + ρ h) ∧
      share (M U) (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = 0 := by
  refine ⟨PrefixMachine.pure (true, 0), ?_⟩
  obtain ⟨k, hk⟩ := Experiment.exists_filterThenEvent_frozen_odds hU
    (PrefixMachine.pure (true, 0)) survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, hρ, hM, hodds, -⟩ := hk 0
  refine ⟨k, ρ, hρ, hM, ?_⟩
  rw [hodds [] le_rfl (by simp), PrefixMachine.KP_pure, KP_pure_ne (by simp)]
  simp

/-! ### Instances -/

/-- The hypotheses of `Experiment.exists_filterThenEvent_frozen_odds` hold for the reference
universal machine, an optimal prefix machine, the survival filter and the address and census
bridges of the incubator; and for this optimal `V` the two weights are nonzero, so the odds of
its decomposition are a positive finite number. -/
example : ∃ V : PrefixMachine (Bool × ℕ), V.Optimal ∧
    (∀ p, twoPowNeg (V.KP p) ≠ 0 ∧ twoPowNeg (V.KP p) ≠ ⊤) ∧
    ∃ k : ℕ, ∀ (m : ℕ) (x : List Bool), x.length ≤ m →
      survival.addressBridge.rule.pathProb x ≠ 0 →
      share (M (universalMachine Bool))
          (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x /
        share (M (universalMachine Bool))
          (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x =
        twoPowNeg (V.KP (false, m)) / twoPowNeg (V.KP (true, m)) := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (Bool × ℕ)
  obtain ⟨k, hk⟩ := Experiment.exists_filterThenEvent_frozen_odds
    (universalMachine_universal Bool) V survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  refine ⟨V, hV, fun p => ⟨fun h0 => (hV.KP_lt_top p).ne (twoPowNeg_eq_zero_iff.1 h0),
    twoPowNeg_ne_top _⟩, k, fun m x hx h0 => ?_⟩
  obtain ⟨ρ, -, -, hodds, -⟩ := hk m
  exact hodds x hx h0

/-- The histories in that statement exist: `m` survivals have nonzero probability. -/
example (m : ℕ) : survival.addressBridge.rule.pathProb (List.replicate m true) ≠ 0 := by
  rw [survival_pathProb_replicate]
  simp

/-- **The agreement hypothesis of the frozen-odds theorem is needed.** Once the incubator's coin
has been seen to be heads, the odds of the address version against the census version are half
the prior odds: `a₀ * (1/4) / (a₁ * (1/2))`. -/
example {ν : List Bool → ℝ≥0∞} {a₀ a₁ : ℝ≥0∞} (m : ℕ)
    (hν0 : ν (List.replicate m true ++ [true]) ≠ 0)
    (htop : ν (List.replicate m true ++ [true]) ≠ ⊤) :
    share ν (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb a₀
        (List.replicate m true ++ [true]) /
      share ν (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb a₁
        (List.replicate m true ++ [true]) = a₀ * 4⁻¹ / (a₁ * 2⁻¹) := by
  rw [Experiment.share_filterThenEvent_div_append survival (List.length_replicate ..)
    (by rw [survival_pathProb_replicate]; simp) true hν0 htop, incubator_address_emit_true,
    incubator_census_emit]

/-- The incubator's address and census rules are semimeasures of monotone machines, and
components of the reference universal `M`. -/
example : (∃ T : MonoMachine Bool, M T = incubator.addressBridge.rule.pathProb) ∧
    (∃ T : MonoMachine Bool, M T = incubator.censusBridge.rule.pathProb) ∧
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M (universalMachine Bool) h = 2⁻¹ ^ k * incubator.addressBridge.rule.pathProb h + ρ h :=
  ⟨Experiment.Bridge.exists_monoMachine_M_eq incubator_isRational
      incubator.isRational_addressBridge,
    Experiment.Bridge.exists_monoMachine_M_eq incubator_isRational
      incubator.isRational_censusBridge,
    Experiment.Bridge.exists_M_eq_add incubator_isRational incubator.isRational_addressBridge
      (universalMachine_universal Bool)⟩

end SOA.Stream

#print axioms SOA.Stream.Kernel.IsComputable.exists_monoMachine_M_eq
#print axioms SOA.Stream.Experiment.Bridge.exists_monoMachine_M_eq
#print axioms SOA.Stream.Kernel.IsComputable.exists_frozen_odds
#print axioms SOA.Stream.Experiment.Bridge.exists_M_eq_add
#print axioms SOA.Solomonoff.Universal.exists_M_eq_mixture_twoPowNeg_KP_add
#print axioms SOA.Solomonoff.Universal.exists_share_div_share_eq
#print axioms SOA.Stream.exists_universal_validates
#print axioms SOA.Stream.Experiment.exists_M_eq_filterThenEvent_add
#print axioms SOA.Stream.Experiment.exists_weight_le_componentWeight
#print axioms SOA.Stream.Experiment.exists_filterThenEvent_frozen_odds
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.twoPowNeg_KP_flip_le
#print axioms SOA.Stream.Experiment.exists_filterThenEvent_one_sub_share_ge
#print axioms SOA.Stream.Experiment.exists_universal_validates_filterThenEvent
#print axioms SOA.Stream.not_validates_half_and_quarter
#print axioms SOA.Stream.exists_prefixMachine_odds_eq_top
#print axioms SOA.Stream.exists_prefixMachine_odds_eq_zero
#print axioms SOA.Stream.exists_universal_validates_census_not_address
#print axioms SOA.Stream.exists_universal_validates_address_not_census
