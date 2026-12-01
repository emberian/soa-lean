import SOA.Stream.Divergence

/-!
# Exception rules: a global rule with a different rule at designated events

Armstrong's reply to Kosoy in the SOA thread: the model "everything functions according to these
priors … *except* for the odds of this one coin flip" is "a hack without evidence, so the hacked
model will not be validated". Here is the quantitative content of that claim.

`κ.exceptOn κ' S` is the prediction rule that follows `κ` at every node of the prefix tree except
the nodes in `S`, where it follows `κ'`. Taking `S` to be the histories of one length `m` gives the
exception at one designated time (`Kernel.exceptAt`); taking `S` to be the histories with some
feature gives a rule that treats one *kind* of event differently.

## Main results

* `Kernel.pathProb_exceptOn`: until a node of `S` has been passed, the exception rule and the
  global rule give the history the same probability.
* `Kernel.posterior_exceptOn_div`, `Kernel.posterior_exceptOn_le`: so in any mixture the
  posterior odds of the exception rule against the global rule are exactly the prior odds
  `a e / a g`, and its posterior weight is at most `a e / (a e + a g)`. No history that has not
  passed a node of `S` moves these odds in either direction.
* `Kernel.cond_mixture_exceptOn_singleton`: at the designated event, the mixture of the two
  predicts the prior-weighted average `(a g * κ h b + a e * κ' h b) / (a g + a e)`.
* `Kernel.validates_of_exceptOn`: such a history validates the global rule at every level
  `ε ≥ a e / (a g + a e)`.
* `Kernel.pathProb_exceptAt_append_cons`: after the outcome `b` of the designated event is seen,
  the odds change once, by the factor `κ' x b / κ x b`, and never again.
* `Kernel.validates_exceptAt_iff`: from then on the two rules predict alike and are validated
  together (§2.2.1).
* `Kernel.ae_exception_posterior`: with a third hypothesis, a rival global rule `κ'` that the
  history refutes (`Kernel.ae_tendsto_pathProb_div`), the posterior weight of every exception rule
  whose exceptional nodes have not yet been reached is within any `δ`-margin of its prior share
  `a e / (a e + a g)` against the sampled global rule. For a fixed `S` this says something for
  all large `n` only if `S` never meets the path (or if `S` is moved with `n`, as for an
  exception at a time `m ≥ n`); once the path passes a node of `S` the bounds no longer apply.

So the exception is discounted exactly by its prior weight relative to the global rule (in a
universal prior, `2^{-(length of its code)}` against `2^{-(length of the global rule's code)}`,
see `SOA.Stream.M_eq_tsum_add_residual`), and by nothing else.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Stream

namespace Kernel

/-- A history of length at most `m` has no proper prefix of length `m`. -/
theorem notMem_length_eq_of_prefix {α : Type*} {m : ℕ} {h : List α} (hm : h.length ≤ m)
    (x : List α) (a : α) (hx : x ++ [a] <+: h) : x ∉ {y : List α | y.length = m} :=
  fun hxm : x.length = m => by
    have := hx.length_le
    rw [List.length_append, List.length_singleton] at this
    lia

section General

variable {α : Type*} [Fintype α] {ι : Type*}

open Classical in
/-- The rule that follows `κ` except at the nodes in `S`, where it follows `κ'`. -/
noncomputable def exceptOn (κ κ' : Kernel α) (S : Set (List α)) : Kernel α where
  toFun x := if x ∈ S then κ' x else κ x
  sum_le_one x := by
    split_ifs
    exacts [κ'.sum_le_one x, κ.sum_le_one x]

/-- The rule that follows `κ` except at time `m`, where it follows `κ'`. -/
noncomputable abbrev exceptAt (κ κ' : Kernel α) (m : ℕ) : Kernel α :=
  κ.exceptOn κ' {y | y.length = m}

variable {κ κ' : Kernel α} {S : Set (List α)}

theorem exceptOn_apply_of_mem {x : List α} (hx : x ∈ S) (a : α) :
    κ.exceptOn κ' S x a = κ' x a :=
  congrFun (ite_eq_left hx) a

theorem exceptOn_apply_of_notMem {x : List α} (hx : x ∉ S) (a : α) :
    κ.exceptOn κ' S x a = κ x a :=
  congrFun (ite_eq_right hx) a

/-- **Before the exception, no difference.** If no proper prefix of `h` is an exceptional node,
the exception rule gives `h` the same probability as the global rule. -/
theorem pathProb_exceptOn {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) :
    (κ.exceptOn κ' S).pathProb h = κ.pathProb h :=
  pathProb_congr fun s a hs => exceptOn_apply_of_notMem (hS s a hs) a

/-- An exception at time `m` is invisible in histories of length at most `m`. -/
theorem pathProb_exceptAt {m : ℕ} {h : List α} (hm : h.length ≤ m) :
    (κ.exceptAt κ' m).pathProb h = κ.pathProb h :=
  pathProb_exceptOn (notMem_length_eq_of_prefix hm)

/-- **After the exception, one bounded factor.** Once the outcome `b` of the event at time `m`
has been seen after the history `x`, the likelihoods of the exception rule and of the global rule
differ by the factor `κ' x b / κ x b`, whatever is observed later. -/
theorem pathProb_exceptAt_append_cons {m : ℕ} {x : List α} (hx : x.length = m) (b : α)
    (t : List α) :
    (κ.exceptAt κ' m).pathProb (x ++ b :: t) * κ x b = κ.pathProb (x ++ b :: t) * κ' x b := by
  have hfrom : pathProbFrom (κ.exceptAt κ' m) (x ++ [b]) t = pathProbFrom κ (x ++ [b]) t :=
    pathProbFrom_congr fun s a _ => exceptOn_apply_of_notMem (fun hmem : _ = m => by
      simp only [List.length_append, List.length_singleton] at hmem
      lia) a
  rw [pathProb_append, pathProb_append, pathProbFrom_cons, pathProbFrom_cons, hfrom,
    pathProb_exceptAt hx.le, exceptOn_apply_of_mem (show x ∈ {y : List α | y.length = m} from hx)]
  ring

/-- After the designated event, the exception rule and the global rule make the same
predictions. -/
theorem cond_pathProb_exceptAt {m : ℕ} {x : List α} (hx : m < x.length)
    (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0) (h' : List α) :
    cond (κ.exceptAt κ' m).pathProb x h' = cond κ.pathProb x h' := by
  rw [cond_pathProb _ h0', cond_pathProb _ h0]
  exact pathProbFrom_congr fun s a _ => exceptOn_apply_of_notMem (fun hmem : _ = m => by
    simp only [List.length_append] at hmem
    lia) a

/-- **A past exception is validated together with the global rule** (§2.2.1: models that differ
only where the history can no longer go are validated together, or neither is). -/
theorem validates_exceptAt_iff {ν : List α → ℝ≥0∞} {m : ℕ} {x : List α} (hx : m < x.length)
    (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0) {ε : ℝ≥0∞} :
    Validates ν (κ.exceptAt κ' m).pathProb x ε ↔ Validates ν κ.pathProb x ε :=
  validates_congr (cond_pathProb_exceptAt hx h0 h0')

variable {a : ι → ℝ≥0∞} {ν : ι → List α → ℝ≥0∞} {e g : ι}

/-- **The odds of an exception rule do not move.** In any mixture containing a global rule
(index `g`) and an exception rule built on it (index `e`), after a history that has not passed
an exceptional node the posterior odds of the two are the prior odds. -/
theorem posterior_exceptOn_div (hg : ν g = κ.pathProb) (he : ν e = (κ.exceptOn κ' S).pathProb)
    {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    (hmix : mixture a ν h ≠ 0) (hmix' : mixture a ν h ≠ ⊤) :
    posterior a ν e h / posterior a ν g h = a e / a g := by
  rw [posterior_div_posterior e g hmix hmix', he, hg, pathProb_exceptOn hS,
    ENNReal.mul_div_mul_right _ _ h0 (κ.pathProb_ne_top h)]

/-- **The weight of an exception rule is at most its prior share.** In any mixture containing a
global rule and an exception rule built on it, after a history that has not passed an
exceptional node the posterior weight of the exception rule is at most `a e / (a e + a g)`. -/
theorem posterior_exceptOn_le (hne : e ≠ g) (hg : ν g = κ.pathProb)
    (he : ν e = (κ.exceptOn κ' S).pathProb) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0) :
    posterior a ν e h ≤ a e / (a e + a g) :=
  posterior_le_of_eq hne (by rw [he, hg, pathProb_exceptOn hS]) (by rwa [hg])
    (by rw [hg]; exact κ.pathProb_ne_top h)

/-- **The prediction at the designated event.** In the mixture of a global rule (weight `a₀`)
and an exception rule built on it (weight `a₁`), the predicted probability of `b` at an
exceptional node `h` that is the first on its path is the prior-weighted average of the two
rules. The history plays no part. -/
theorem cond_mixture_exceptOn_singleton (a₀ a₁ : ℝ≥0∞) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (hh : h ∈ S) (h0 : κ.pathProb h ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) h [b] =
      (a₀ * κ h b + a₁ * κ' h b) / (a₀ + a₁) := by
  have htop := κ.pathProb_ne_top h
  simp only [cond, mixture, tsum_bool, Bool.cond_false, Bool.cond_true,
    pathProb_append_singleton, pathProb_exceptOn hS, exceptOn_apply_of_mem hh]
  have h1 : a₀ * (κ.pathProb h * κ h b) + a₁ * (κ.pathProb h * κ' h b) =
      κ.pathProb h * (a₀ * κ h b + a₁ * κ' h b) := by ring
  have h2 : a₀ * κ.pathProb h + a₁ * κ.pathProb h = κ.pathProb h * (a₀ + a₁) := by ring
  rw [h1, h2, ENNReal.mul_div_mul_left _ _ h0 htop]

/-- **Which of the two is validated is decided by the prior weights.** In the mixture of a
stochastic global rule (weight `a₀`) and an exception rule built on it (weight `a₁`), a history
that has not passed an exceptional node validates the global rule at every level
`ε ≥ a₁ / (a₀ + a₁)`. -/
theorem validates_of_exceptOn (hκ : κ.IsStochastic) {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1)
    (ha₀ : a₀ ≠ 0) {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε1 : ε ≤ 1) :
    Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) κ.pathProb h ε := by
  have htop := κ.pathProb_ne_top h
  have hsemi : ∀ i : Bool,
      IsSemimeasure ((fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) i) := by
    rintro (_ | _) <;> exact isSemimeasure_pathProb _
  have hsum : ∑' i : Bool, (fun i : Bool => bif i then a₁ else a₀) i ≤ 1 := by
    rw [tsum_bool]
    exact ha
  have hmixeq : mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) h =
      (a₀ + a₁) * κ.pathProb h := by
    simp only [mixture, tsum_bool, Bool.cond_false, Bool.cond_true, pathProb_exceptOn hS]
    ring
  have hsum0 : a₀ + a₁ ≠ 0 := fun h => ha₀ (add_eq_zero.1 h).1
  have hsumtop : a₀ + a₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hmix0 : mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) h ≠ 0 := by
    rw [hmixeq]
    exact mul_ne_zero hsum0 h0
  have hpost : posterior (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) false h =
      a₀ / (a₀ + a₁) := by
    rw [posterior, hmixeq]
    exact ENNReal.mul_div_mul_right _ _ h0 htop
  have hlevel : 1 - a₀ / (a₀ + a₁) = a₁ / (a₀ + a₁) := by
    have hadd : a₁ / (a₀ + a₁) + a₀ / (a₀ + a₁) = 1 := by
      rw [ENNReal.div_add_div_same, add_comm, ENNReal.div_self hsum0 hsumtop]
    exact (ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_add_self)) hadd).symm
  have hv := validates_posterior hsum hsemi false hmix0
  rw [hpost, hlevel] at hv
  exact hv.mono (isSemimeasure_mixture hsum hsemi) (isMeasure_pathProb hκ) hmix0 h0 hε hε1

end General

/-! ### With a rival global rule that the history refutes -/

open SOA.Solomonoff

variable {κ κ' : Kernel Bool}

/-- The mixture of three hypotheses: the global rule `κ`, a rival global rule `κ'`, and a third
hypothesis `χ`. -/
theorem mixture_three (a : Fin 3 → ℝ≥0∞) (χ : List Bool → ℝ≥0∞) (x : List Bool) :
    mixture a ![κ.pathProb, κ'.pathProb, χ] x =
      a 0 * κ.pathProb x + a 1 * κ'.pathProb x + a 2 * χ x := by
  rw [mixture, tsum_fintype, Fin.sum_univ_three]
  rfl

/-- **The exception keeps its prior share.** Let `κ` be the true global rule and `κ'` a rival
global rule that the history refutes (hypotheses of `ae_tendsto_pathProb_div`). Mix `κ`, `κ'` and
an exception rule `κ.exceptOn κ' S` with weights `a 0`, `a 1`, `a 2`. Along almost every stream
generated by `κ`, for every `δ > 0` and all large `n`: for *every* set `S` of exceptional nodes
not yet reached by time `n`, the posterior weight of the exception rule after `n` observations
lies between `a 2 / (a 0 + a 2 + a 1 * δ)` and `a 2 / (a 2 + a 0)`. For an `S` that the path
never meets, this is convergence to the prior share `a 2 / (a 2 + a 0)` as `n → ∞`; for an `S`
on the path it holds only up to the time `S` is reached. -/
theorem ae_exception_posterior (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) (a : Fin 3 → ℝ≥0∞) :
    ∀ᵐ z ∂κ.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ᶠ n in atTop, ∀ S : Set (List Bool),
      (∀ k < n, z.take k ∉ S) →
      a 2 / (a 0 + a 2 + a 1 * δ) ≤
          posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ∧
        posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ≤
          a 2 / (a 2 + a 0) := by
  filter_upwards [ae_tendsto_pathProb_div hκ hρ0 hgap hρ, ae_forall_pathProb_ne_zero hκ]
    with z hz hne δ hδ
  filter_upwards [(tendsto_order.1 hz).2 δ (pos_iff_ne_zero.2 hδ)] with n hn S hS
  have h0 := hne n
  have htop := κ.pathProb_ne_top (z.take n)
  have hX : (κ.exceptOn κ' S).pathProb (z.take n) = κ.pathProb (z.take n) :=
    pathProb_exceptOn fun x b hx => by
      have hlen := hx.length_le
      rw [List.length_append, List.length_singleton, Tape.length_take] at hlen
      have hpre : x <+: z.take n := (List.prefix_append x [b]).trans hx
      rw [← (Tape.prefix_take_iff (by lia)).1 hpre]
      exact hS _ (by lia)
  refine ⟨?_, posterior_le_of_eq (ν := ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb])
    (x := 2) (g := 0) (by decide) hX h0 htop⟩
  have hrival : κ'.pathProb (z.take n) ≤ δ * κ.pathProb (z.take n) :=
    (ENNReal.div_le_iff h0 htop).1 hn.le
  have hden : mixture a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] (z.take n) ≤
      (a 0 + a 2 + a 1 * δ) * κ.pathProb (z.take n) := by
    rw [mixture_three, hX]
    calc a 0 * κ.pathProb (z.take n) + a 1 * κ'.pathProb (z.take n) + a 2 * κ.pathProb (z.take n)
        ≤ a 0 * κ.pathProb (z.take n) + a 1 * (δ * κ.pathProb (z.take n)) +
            a 2 * κ.pathProb (z.take n) := by gcongr
      _ = (a 0 + a 2 + a 1 * δ) * κ.pathProb (z.take n) := by ring
  calc a 2 / (a 0 + a 2 + a 1 * δ)
      = a 2 * κ.pathProb (z.take n) / ((a 0 + a 2 + a 1 * δ) * κ.pathProb (z.take n)) :=
        (ENNReal.mul_div_mul_right _ _ h0 htop).symm
    _ ≤ posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) := by
        rw [posterior]
        change _ ≤ a 2 * (κ.exceptOn κ' S).pathProb (z.take n) / _
        rw [hX]
        exact ENNReal.div_le_div_left hden _

end Kernel

end SOA.Stream
