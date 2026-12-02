import SOA.Stream.UniversalMixture

set_option autoImplicit false

/-!
# The component weight of a hypothesis in a semimeasure

`componentWeight ν φ` (`SOA.Stream.UniversalMixture`) is the supremum of the weights `a` for
which `ν = a * φ + ρ` with `ρ` a semimeasure. It does not depend on a choice of decomposition of
`ν`. This file develops it for an arbitrary semimeasure `ν` on a finite alphabet; nothing here
is about universal machines.

## Main definitions

* `IsComponent ν φ a`: `ν = a * φ + ρ` for some semimeasure `ρ`.
* `Kernel.uniformLeaky α`: the rule that gives each symbol the probability `1 / (|α| + 1)`, and
  stops with the same probability.

## Main results

* `isComponent_iff_forall_le`: `φ` is a component of `ν` with weight `a` iff `a * φ ≤ ν`
  pointwise and `a` times every deficit of `φ` is at most the corresponding deficit of `ν`.
* `componentWeight_eq_iInf`: for a *measure* `φ`, the component weight is the optimal
  domination constant, `⨅ x, ν x / φ x` over the `x` with `φ x ≠ 0`. This is the constant
  `c_μ` in the definition of a universally dominant semimeasure (Wood–Sunehag–Hutter 2013,
  Definition 9: "`δ(x) ≥ c_μ μ(x) ∀ x`"), taken as large as possible.
* `IsComponent.trans`, `componentWeight_mul_le_componentWeight`: components of components. If
  `φ` is a component of `ψ` with weight `c`, then
  `componentWeight ν ψ * c ≤ componentWeight ν φ`.
* `componentWeight_mul_le`: `componentWeight ν φ * φ x ≤ ν x` for every history `x`; a history
  to which `φ` gives much more than `ν` does bounds the weight from above.
* `Kernel.isComponent_exceptAt`: two rules that differ only in what they do at time `m` are
  components of each other, with a weight read off the two next-symbol tables at time `m`.
* `Kernel.isComponent_exceptAt_uniformLeaky`, `Kernel.le_componentWeight_exceptAt`: **every**
  rule "`κ`, except `κ'` at time `m`" is a component, with weight `1 / (|α| + 1)`, of the one
  rule "`κ`, except uniform at time `m`". So in any `ν` its component weight is at least
  `1 / (|α| + 1)` times that of the uniform exception, whatever `κ'` is. No property of `κ'`
  (rationality, computability, description length) enters this *lower* bound. The comparison is
  one-sided: the weight of an exception can exceed that of the uniform exception by any factor
  (`exists_componentWeight_exceptAt_uniformLeaky_eq_zero` in `SOA.Stream.HypothesisWeight`), and
  it does depend on `κ'` through its probabilities (`componentWeight_mul_le`).

## Fidelity

The source for the notion is the multiplicative domination `M(x) ≥ w_ν ν(x)` of the universal
mixture over its members (Hutter 2007, eq. (15) and the text after (16):
"`M(x) =× ξ_U(x) ≥ 2^{-K(ξ)} ξ(x)`"; Wood–Sunehag–Hutter 2013, Corollary 11 and Lemma 12).
`componentWeight` is stronger than a domination constant when `φ` is not a measure, because the
remainder has to be a semimeasure: `isComponent_iff_forall_le` gives the exact extra condition,
and `componentWeight_eq_iInf` shows the two notions agree for measures.

Negative test. The deficit condition in `isComponent_iff_forall_le` cannot be dropped:
`not_isComponent_of_deficit` exhibits `a * φ ≤ ν` pointwise with `φ` not a component of `ν`
with weight `a` (`ν` a measure and `φ` a leaky rule).

## References

* M. Hutter, *On universal prediction and Bayesian confirmation*, Theoretical Computer Science
  384 (2007) 33–48, arXiv:0709.1516.
* I. Wood, P. Sunehag, M. Hutter, *(Non-)equivalence of universal priors*, in: Algorithmic
  Probability and Friends (Solomonoff 85th Memorial Conference), LNCS 7070 (2013) 417–425,
  arXiv:1111.3854.
-/

open scoped ENNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Components -/

section Component

variable {α : Type*} {ν φ ψ : List α → ℝ≥0∞} {a c : ℝ≥0∞}

/-- `φ` is a **component of `ν` with weight `a`**: `ν = a * φ + ρ` for a semimeasure `ρ`. -/
def IsComponent (ν φ : List α → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  ∃ ρ : List α → ℝ≥0∞, IsSemimeasure ρ ∧ ∀ h, ν h = a * φ h + ρ h

theorem componentWeight_eq_sSup (ν φ : List α → ℝ≥0∞) :
    componentWeight ν φ = sSup {a | IsComponent ν φ a} := rfl

theorem IsComponent.le_componentWeight (h : IsComponent ν φ a) : a ≤ componentWeight ν φ :=
  le_sSup h

theorem IsComponent.mul_le (h : IsComponent ν φ a) (x : List α) : a * φ x ≤ ν x := by
  obtain ⟨ρ, -, hν⟩ := h
  rw [hν]
  exact le_self_add

/-- **A history bounds the weight from above.** `componentWeight ν φ * φ x ≤ ν x`. -/
theorem componentWeight_mul_le (ν φ : List α → ℝ≥0∞) (x : List α) :
    componentWeight ν φ * φ x ≤ ν x := by
  rw [componentWeight_eq_sSup, sSup_eq_iSup, ENNReal.iSup_mul]
  refine iSup_le fun a => ?_
  rw [ENNReal.iSup_mul]
  exact iSup_le fun ha => ha.mul_le x

/-- A hypothesis that starts with total mass `1` has component weight at most `1`. -/
theorem componentWeight_le_one (hν : ν [] ≤ 1) (hφ : φ [] = 1) : componentWeight ν φ ≤ 1 := by
  have := componentWeight_mul_le ν φ []
  rw [hφ, mul_one] at this
  exact this.trans hν

/-- **Components of components.** -/
theorem IsComponent.trans (hν : ν [] ≤ 1) (h : IsComponent ν ψ a) (h' : IsComponent ψ φ c) :
    IsComponent ν φ (a * c) := by
  obtain ⟨ρ, hρ, hνψ⟩ := h
  obtain ⟨σ, hσ, hψφ⟩ := h'
  refine ⟨fun x => a * σ x + ρ x, ⟨?_, fun x s => ?_⟩, fun x => ?_⟩
  · calc a * σ [] + ρ [] ≤ a * ψ [] + ρ [] := by
          gcongr
          rw [hψφ]
          exact le_add_self
      _ = ν [] := (hνψ []).symm
      _ ≤ 1 := hν
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    gcongr
    · exact hσ.superadditive x s
    · exact hρ.superadditive x s
  · rw [hνψ, hψφ]
    ring

/-- If `φ` is a component of `ψ` with weight `c`, its component weight in any `ν` is at least
`c` times that of `ψ`. -/
theorem componentWeight_mul_le_componentWeight (hν : ν [] ≤ 1) (h' : IsComponent ψ φ c) :
    componentWeight ν ψ * c ≤ componentWeight ν φ := by
  rw [componentWeight_eq_sSup ν ψ, sSup_eq_iSup, ENNReal.iSup_mul]
  refine iSup_le fun a => ?_
  rw [ENNReal.iSup_mul]
  exact iSup_le fun ha => (ha.trans hν h').le_componentWeight

/-- **Components, without naming the remainder.** `φ` is a component of the semimeasure `ν`
with weight `a` iff `a * φ ≤ ν` pointwise and, at every node `x` and for every set `s` of next
symbols, `a` times the deficit `φ x - ∑ b ∈ s, φ (x ++ [b])` is at most the deficit of `ν`
(written without subtraction). -/
theorem isComponent_iff_forall_le (hν : IsSemimeasure ν) :
    IsComponent ν φ a ↔ (∀ x, a * φ x ≤ ν x) ∧ ∀ (x : List α) (s : Finset α),
      a * φ x + ∑ b ∈ s, ν (x ++ [b]) ≤ ν x + a * ∑ b ∈ s, φ (x ++ [b]) := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    refine ⟨fun x => by rw [h]; exact le_self_add, fun x s => ?_⟩
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum]
    calc a * φ x + (∑ b ∈ s, a * φ (x ++ [b]) + ∑ b ∈ s, ρ (x ++ [b]))
        ≤ a * φ x + (∑ b ∈ s, a * φ (x ++ [b]) + ρ x) := by
          gcongr
          exact hρ.superadditive x s
      _ = a * φ x + ρ x + ∑ b ∈ s, a * φ (x ++ [b]) := by ring
  · rintro ⟨hle, hdef⟩
    refine ⟨fun x => ν x - a * φ x, ⟨tsub_le_self.trans hν.nil_le, fun x s => ?_⟩, fun x =>
      (add_tsub_cancel_of_le (hle x)).symm⟩
    have hfin : a * ∑ b ∈ s, φ (x ++ [b]) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hν.ne_top x) ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun b _ => hle _).trans (hν.superadditive x s)
    have h1 : ∑ b ∈ s, (ν (x ++ [b]) - a * φ (x ++ [b])) + a * ∑ b ∈ s, φ (x ++ [b]) =
        ∑ b ∈ s, ν (x ++ [b]) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => tsub_add_cancel_of_le (hle _)
    have h2 := hdef x s
    rw [← h1, ← add_assoc] at h2
    refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (hν.ne_top x) (hle x)) ?_
    rw [add_comm]
    exact (ENNReal.add_le_add_iff_right hfin).1 h2

end Component

/-! ### Measures: the component weight is the optimal domination constant -/

section Measure

variable {α : Type*} [Fintype α] {ν φ : List α → ℝ≥0∞} {a : ℝ≥0∞}

/-- For a measure `φ`, being a component of `ν` with weight `a` is pointwise domination
`a * φ ≤ ν`. -/
theorem isComponent_iff_of_isMeasure (hν : IsSemimeasure ν) (hφ : IsMeasure φ) :
    IsComponent ν φ a ↔ ∀ x, a * φ x ≤ ν x := by
  classical
  rw [isComponent_iff_forall_le hν]
  refine ⟨fun h => h.1, fun hle => ⟨hle, fun x s => ?_⟩⟩
  have hsplit : φ x = ∑ b ∈ s, φ (x ++ [b]) + ∑ b ∈ sᶜ, φ (x ++ [b]) := by
    rw [Finset.sum_add_sum_compl, hφ.additive]
  calc a * φ x + ∑ b ∈ s, ν (x ++ [b])
      = ∑ b ∈ sᶜ, a * φ (x ++ [b]) + ∑ b ∈ s, ν (x ++ [b]) + a * ∑ b ∈ s, φ (x ++ [b]) := by
        rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
        ring
    _ ≤ ∑ b ∈ sᶜ, ν (x ++ [b]) + ∑ b ∈ s, ν (x ++ [b]) + a * ∑ b ∈ s, φ (x ++ [b]) := by
        gcongr with b
        exact hle _
    _ ≤ ν x + a * ∑ b ∈ s, φ (x ++ [b]) := by
        gcongr
        rw [add_comm, Finset.sum_add_sum_compl]
        exact hν.superadditive x Finset.univ

/-- **For a measure, the component weight is the optimal domination constant.** -/
theorem componentWeight_eq_iInf (hν : IsSemimeasure ν) (hφ : IsMeasure φ) :
    componentWeight ν φ = ⨅ (x : List α) (_ : φ x ≠ 0), ν x / φ x := by
  have htop : ∀ x, φ x ≠ ⊤ := hφ.isSemimeasure.ne_top
  refine le_antisymm (le_iInf₂ fun x h0 => ?_) ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (htop x))]
    exact componentWeight_mul_le ν φ x
  · refine IsComponent.le_componentWeight ((isComponent_iff_of_isMeasure hν hφ).2 fun x => ?_)
    by_cases h0 : φ x = 0
    · simp [h0]
    · calc (⨅ (y : List α) (_ : φ y ≠ 0), ν y / φ y) * φ x ≤ ν x / φ x * φ x := by
            gcongr
            exact iInf₂_le x h0
        _ = ν x := ENNReal.div_mul_cancel h0 (htop x)

end Measure

/-! ### Rules that differ at one time -/

namespace Kernel

variable {α : Type*} [Fintype α]

private theorem mul_add_mul_le {p q A B : ℝ≥0∞} (hpq : p ≤ q) (hBA : B ≤ A) :
    p * A + q * B ≤ q * A + p * B := by
  obtain ⟨C, rfl⟩ := exists_add_of_le hBA
  calc p * (B + C) + q * B = p * B + q * B + p * C := by ring
    _ ≤ p * B + q * B + q * C := by gcongr
    _ = q * (B + C) + p * B := by ring

theorem sum_pathProbFrom_append_singleton_le (κ : Kernel α) (pre t : List α) (s : Finset α) :
    ∑ b ∈ s, pathProbFrom κ pre (t ++ [b]) ≤ pathProbFrom κ pre t := by
  simp only [pathProbFrom_append, pathProbFrom_cons, pathProbFrom_nil, mul_one]
  rw [← Finset.mul_sum]
  calc pathProbFrom κ pre t * ∑ b ∈ s, κ (pre ++ t) b ≤ pathProbFrom κ pre t * 1 := by
        gcongr
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (κ.sum_le_one _)
    _ = pathProbFrom κ pre t := mul_one _

/-- The probability of a history that passes the exceptional time `m`. -/
theorem pathProb_exceptAt_append_cons_eq (κ κ' : Kernel α) {m : ℕ} {x : List α}
    (hx : x.length = m) (b : α) (t : List α) :
    (κ.exceptAt κ' m).pathProb (x ++ b :: t) =
      κ.pathProb x * κ' x b * pathProbFrom κ (x ++ [b]) t := by
  have hfrom : pathProbFrom (κ.exceptAt κ' m) (x ++ [b]) t = pathProbFrom κ (x ++ [b]) t :=
    pathProbFrom_congr fun s a _ => exceptOn_apply_of_notMem (fun hmem : _ = m => by
      simp only [List.length_append, List.length_singleton] at hmem
      lia) a
  rw [pathProb_append, pathProbFrom_cons, hfrom, pathProb_exceptAt hx.le,
    exceptOn_apply_of_mem (show x ∈ {y : List α | y.length = m} from hx), mul_assoc]

/-- **Rules that differ only at time `m` are components of each other.** Let `κ'` and `κ''` be
two next-symbol tables for the time `m`, and `a ≤ 1` a weight such that at every node `x` of
length `m`, `a * κ' x b ≤ κ'' x b` for every symbol, and `a + ∑ b ∈ s, κ'' x b ≤
1 + a * ∑ b ∈ s, κ' x b` for every set `s` of symbols (for `s = univ` this says that `a` times
the stopping probability of `κ'` is at most that of `κ''`). Then "`κ`, except `κ'` at time `m`"
is a component of "`κ`, except `κ''` at time `m`" with weight `a`. -/
theorem isComponent_exceptAt (κ κ' κ'' : Kernel α) (m : ℕ) {a : ℝ≥0∞} (ha : a ≤ 1)
    (hle : ∀ x : List α, x.length = m → ∀ b, a * κ' x b ≤ κ'' x b)
    (hdef : ∀ x : List α, x.length = m → ∀ s : Finset α,
      a + ∑ b ∈ s, κ'' x b ≤ 1 + a * ∑ b ∈ s, κ' x b) :
    IsComponent (κ.exceptAt κ'' m).pathProb (κ.exceptAt κ' m).pathProb a := by
  rw [isComponent_iff_forall_le (isSemimeasure_pathProb _)]
  -- every history is short, or passes the exceptional time
  have hcases : ∀ h : List α, h.length ≤ m ∨
      ∃ x b t, x.length = m ∧ h = x ++ b :: t := fun h => by
    rcases le_or_gt h.length m with hm | hm
    · exact Or.inl hm
    · refine Or.inr ⟨h.take m, h[m], h.drop (m + 1), List.length_take_of_le hm.le, ?_⟩
      rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · rcases hcases h with hm | ⟨x, b, t, hx, rfl⟩
    · rw [pathProb_exceptAt hm, pathProb_exceptAt hm]
      exact (mul_le_mul_left ha _).trans (one_mul _).le
    · rw [pathProb_exceptAt_append_cons_eq κ κ' hx, pathProb_exceptAt_append_cons_eq κ κ'' hx]
      calc a * (κ.pathProb x * κ' x b * pathProbFrom κ (x ++ [b]) t)
          = κ.pathProb x * (a * κ' x b) * pathProbFrom κ (x ++ [b]) t := by ring
        _ ≤ κ.pathProb x * κ'' x b * pathProbFrom κ (x ++ [b]) t := by
            gcongr
            exact hle x hx b
  · rcases hcases h with hm | ⟨x, b₀, t, hx, rfl⟩
    · rcases hm.lt_or_eq with hlt | heq
      · have hs : ∀ b : α, (h ++ [b]).length ≤ m := fun b => by
          rw [List.length_append, List.length_singleton]
          exact hlt
        simp only [pathProb_exceptAt hm, pathProb_exceptAt (hs _)]
        have := mul_add_mul_le ha ((isSemimeasure_pathProb κ).superadditive h s)
        rwa [one_mul, one_mul] at this
      · simp only [pathProb_append_singleton, pathProb_exceptAt hm,
          exceptOn_apply_of_mem (show h ∈ {y : List α | y.length = m} from heq)]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        calc a * κ.pathProb h + κ.pathProb h * ∑ b ∈ s, κ'' h b
            = κ.pathProb h * (a + ∑ b ∈ s, κ'' h b) := by ring
          _ ≤ κ.pathProb h * (1 + a * ∑ b ∈ s, κ' h b) := mul_le_mul_right (hdef h heq s) _
          _ = κ.pathProb h + a * (κ.pathProb h * ∑ b ∈ s, κ' h b) := by ring
    · have happ : ∀ b : α, x ++ b₀ :: t ++ [b] = x ++ b₀ :: (t ++ [b]) := fun b => by simp
      simp only [happ, pathProb_exceptAt_append_cons_eq κ _ hx]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have := mul_add_mul_le (A := κ.pathProb x * pathProbFrom κ (x ++ [b₀]) t)
        (B := κ.pathProb x * ∑ b ∈ s, pathProbFrom κ (x ++ [b₀]) (t ++ [b])) (hle x hx b₀)
        (by gcongr; exact sum_pathProbFrom_append_singleton_le κ _ t s)
      calc a * (κ.pathProb x * κ' x b₀ * pathProbFrom κ (x ++ [b₀]) t) +
            κ.pathProb x * κ'' x b₀ * ∑ b ∈ s, pathProbFrom κ (x ++ [b₀]) (t ++ [b])
          = a * κ' x b₀ * (κ.pathProb x * pathProbFrom κ (x ++ [b₀]) t) +
            κ'' x b₀ * (κ.pathProb x * ∑ b ∈ s, pathProbFrom κ (x ++ [b₀]) (t ++ [b])) := by
            ring
        _ ≤ κ'' x b₀ * (κ.pathProb x * pathProbFrom κ (x ++ [b₀]) t) +
            a * κ' x b₀ * (κ.pathProb x * ∑ b ∈ s, pathProbFrom κ (x ++ [b₀]) (t ++ [b])) :=
            this
        _ = κ.pathProb x * κ'' x b₀ * pathProbFrom κ (x ++ [b₀]) t +
            a * (κ.pathProb x * κ' x b₀ * ∑ b ∈ s, pathProbFrom κ (x ++ [b₀]) (t ++ [b])) := by
            ring

variable (α) in
/-- The rule that gives every symbol the probability `1 / (|α| + 1)` and stops with the same
probability. -/
noncomputable def uniformLeaky : Kernel α where
  toFun _ _ := ((Fintype.card α : ℝ≥0∞) + 1)⁻¹
  sum_le_one _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)

@[simp] theorem uniformLeaky_apply (x : List α) (b : α) :
    uniformLeaky α x b = ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ := rfl

/-- **Every exception at time `m` is a component of the uniform exception at time `m`**, with
weight `1 / (|α| + 1)`. The table `κ'` is arbitrary. -/
theorem isComponent_exceptAt_uniformLeaky (κ κ' : Kernel α) (m : ℕ) :
    IsComponent (κ.exceptAt (uniformLeaky α) m).pathProb (κ.exceptAt κ' m).pathProb
      ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ := by
  have hu : ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_add_self
  refine isComponent_exceptAt κ κ' (uniformLeaky α) m hu (fun x _ b => ?_) fun x _ s => ?_
  · exact (mul_le_mul_right (κ'.apply_le_one x b) _).trans (mul_one _).le
  · simp only [uniformLeaky_apply, Finset.sum_const, nsmul_eq_mul]
    calc ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ + s.card * ((Fintype.card α : ℝ≥0∞) + 1)⁻¹
        = ((s.card : ℝ≥0∞) + 1) * ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ := by ring
      _ ≤ ((Fintype.card α : ℝ≥0∞) + 1) * ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ := by
          gcongr
          exact s.card_le_univ
      _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
      _ ≤ _ := le_self_add

/-- **A lower bound for the component weight of an exception that does not involve the
exception.** In every `ν` with `ν [] ≤ 1`, the rule "`κ`, except `κ'` at time `m`" has
component weight at least `1 / (|α| + 1)` times that of "`κ`, except uniform at time `m`", for
every table `κ'`. There is no bound in the other direction
(`exists_componentWeight_exceptAt_uniformLeaky_eq_zero` in `SOA.Stream.HypothesisWeight`). -/
theorem le_componentWeight_exceptAt {ν : List α → ℝ≥0∞} (hν : ν [] ≤ 1) (κ κ' : Kernel α)
    (m : ℕ) :
    componentWeight ν (κ.exceptAt (uniformLeaky α) m).pathProb *
        ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ ≤
      componentWeight ν (κ.exceptAt κ' m).pathProb :=
  componentWeight_mul_le_componentWeight hν (isComponent_exceptAt_uniformLeaky κ κ' m)

end Kernel

/-! ### The deficit condition is needed -/

/-- **Pointwise domination does not make a component.** Take `ν` the rule that emits `()` with
probability `1` (a measure on the one-letter alphabet) and `φ` the rule that emits it with
probability `0` (it stops at once). Then `1 * φ ≤ ν` pointwise, but `φ` is not a component of
`ν` with weight `1`: the remainder `ν - φ` would be `0` at `[]` and `1` at `[()]`. -/
theorem not_isComponent_of_deficit :
    ∃ ν φ : List Unit → ℝ≥0∞, IsSemimeasure ν ∧ IsSemimeasure φ ∧ (∀ x, 1 * φ x ≤ ν x) ∧
      ¬ IsComponent ν φ 1 := by
  refine ⟨fun _ => 1, fun x => if x = [] then 1 else 0, ⟨le_rfl, fun x s => ?_⟩,
    ⟨by simp, fun x s => ?_⟩, fun x => ?_, ?_⟩
  · calc ∑ _b ∈ s, (1 : ℝ≥0∞) ≤ ∑ _b : Unit, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ s)
      _ = 1 := by simp
  · simp
  · beta_reduce
    split_ifs <;> simp
  · rintro ⟨ρ, hρ, h⟩
    have h0 := h []
    have h1 := h [()]
    simp only [↓reduceIte, mul_one, List.cons_ne_self, mul_zero, zero_add] at h0 h1
    have hρ0 : ρ [] = 0 := by
      have : (1 : ℝ≥0∞) + ρ [] = 1 + 0 := by rw [add_zero]; exact h0.symm
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 this
    have := hρ.append_singleton_le [] ()
    rw [List.nil_append, ← h1, hρ0] at this
    exact one_ne_zero (le_antisymm this zero_le)

end SOA.Stream
