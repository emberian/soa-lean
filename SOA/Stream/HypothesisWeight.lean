import SOA.Stream.ComponentWeight
import SOA.Stream.Divergence
import SOA.Solomonoff.Coding

set_option autoImplicit false

/-!
# The weight of a hypothesis in a universal `M`: a coding theorem and its limits

For a universal monotone machine `U` on bits and a family `φ i` of semimeasures, lower
semicomputable jointly in the index and the history, this file bounds the decomposition
independent weight `componentWeight (M U) (φ i)` by the prefix complexity of the index.

## Main results

* `Universal.exists_isComponent_twoPowNeg_KP`: **lower bound.** For every prefix machine `V` on
  the indices there is a constant `k` with `2^{-k} * 2^{-V.KP i} ≤ componentWeight (M U) (φ i)`
  for all `i`.
* `PrefixMachine.Optimal.exists_M_le_twoPowNeg_KP`: **coding theorem along an antichain.** For
  an optimal `V`, a monotone machine `U` and a computable family of pairwise incomparable
  histories `x i`, `M U (x i) ≤ 2^c * 2^{-V.KP i}`.
* `Universal.exists_componentWeight_bounds`: **two-sided bound under effective separation.**
  If the hypotheses have computable, pairwise incomparable witnesses `x i`, then for an optimal
  `V` there are constants `k`, `c` with

    `2^{-k} * 2^{-V.KP i} ≤ componentWeight (M U) (φ i)`  and
    `componentWeight (M U) (φ i) * φ i (x i) ≤ 2^c * 2^{-V.KP i}`.

  When every `φ i (x i) ≥ δ`, this is `componentWeight (M U) (φ i) ≍ 2^{-K(i)}` with the
  constants `2^{-k}` and `2^c / δ` (`Universal.exists_componentWeight_le_div`).
* `not_exists_componentWeight_le_mul_iSup`: **without separation the upper bound is false.** If
  infinitely many different hypotheses all have component weight at least `w₀ > 0` in `ν`, then
  no constant `C` gives `componentWeight ν (φ i) ≤ C * 2^{-K(φ i)}`, where `2^{-K(φ i)}` is the
  largest `2^{-V.KP j}` over all indices `j` of the same hypothesis. `V` is any prefix machine.
  `SOA.Stream.EncodedBridge` shows that the bridges of one event are such a family. This is a
  fact about domination constants: a hypothesis inherits the weight of any simple hypothesis of
  which it is a component. It does not say that the total weight of the programs of `U` that
  compute `φ i` is unrelated to `K(φ i)`; that quantity is not studied here.
* `Universal.exists_cond_M_replicate_bounds`: for a universal `U` and an optimal `V` on `ℕ`,
  `2^{-k} * 2^{-V.KP m} ≤ cond (M U) (replicate m true) [false] ≤ 2^c * 2^{-V.KP m}`.
  This is an instance of the two-sided bound (the hypotheses "`true` except `false` at time
  `m`", with the witnesses `replicate m true ++ [false]`).

* Exception rules with hand-picked weights (Armstrong's reply to Kosoy):
  `Kernel.posterior_exceptOn_le` (the exception's posterior weight is at most its prior share
  until an exceptional node is passed), `Kernel.cond_mixture_exceptOn_singleton` (the prediction
  at the event is the prior-weighted average), `Kernel.validates_of_exceptOn`,
  `Kernel.validates_exceptAt_iff` (after the event the two are validated together) and
  `Kernel.ae_exception_posterior` (with a refuted rival, the exception keeps its prior share
  along almost every stream). `Universal.exists_cond_M_replicate_bounds` is the version with
  complexity weights.

## Fidelity

* *Source for the lower bound.* Hutter (2007), eq. (15) and after (16): "`M(x) =× ξ_U(x) ≥
  2^{-K(ξ)} ξ(x)`"; Wood–Sunehag–Hutter (2013), Lemma 10: a Solomonoff prior is a mixture
  `∑ 2^{-ℓ(I(i))} λ_{T_i}` over an enumeration of all machines. Proved here: the weight is at
  least `2^{-k} 2^{-V.KP i}` for the members of any jointly lower semicomputable family, for
  any prefix machine `V` on its index type, with the remainder a semimeasure. Excluded: the
  empty history is handled by Levin's theorem as stated in `SOA.Solomonoff.Levin`; the alphabet
  is binary because that theorem is.
* *Source for the upper bound.* The coding theorem (`PrefixMachine.Optimal.le_twoPowNeg_KP`),
  applied as in Hutter's proof of his bound (17): "`P(n) := M(x_{<n} x̄_n)` ... can be
  semi-computed from below ... `∑_n P(n) ≤ 1`, since `{x_{<n} x̄_n}` forms a prefix-free set.
  Hence `K(n) ≤ -log₂ P(n) + K(P)`". The witnesses `x i` play the role of `x_{<n} x̄_n`.
* *`Universal.exists_cond_M_replicate_bounds`* is Hutter's (17) for the sequence `1^∞`:
  "`M(0 | 1ⁿ) =× 2^{-K(n)}`". Both inequalities are proved, with constants depending on `U` and
  `V` only.
* *No general two-sided bound is claimed.* For a family without separating witnesses only the
  lower bound is proved, and `not_exists_componentWeight_le_mul_iSup` shows that the upper
  bound can fail by an unbounded factor, also when "the complexity of a hypothesis" is taken
  over all of its indices. Whether `componentWeight (M U) φ ≤ C * 2^{-K(φ)}` holds for families
  of mutually singular computable measures without *effective* separation (for example all
  Bernoulli measures with rational parameter, which have no uniformly separating open sets) is
  not settled here.
* *Negative test for the separation hypothesis.* In `Universal.exists_componentWeight_bounds`
  the witnesses must be pairwise incomparable: with the constant witness `x i = []` the
  conclusion `componentWeight * φ i [] ≤ 2^c * 2^{-V.KP i}` is refuted by
  `not_exists_componentWeight_le_mul_iSup` for the families described there (their members have
  `φ i [] = 1`). This refutation is an argument in prose from that theorem, not a separate Lean
  statement. The hypothesis `∑ ≤ 1` of the coding theorem is the only place incomparability
  is used (`tsum_M_le_one_of_antichain`).

## References

* M. Hutter, *On universal prediction and Bayesian confirmation*, Theoretical Computer Science
  384 (2007) 33–48, arXiv:0709.1516. (Eqs. (11e), (15), (17) and Appendix A.)
* I. Wood, P. Sunehag, M. Hutter, *(Non-)equivalence of universal priors*, LNCS 7070 (2013)
  417–425, arXiv:1111.3854. (Lemma 10, Corollary 11, Lemma 15.)
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Members of a mixture are components -/

section Mixture

variable {α : Type*} {ι : Type*} {ν ρ : List α → ℝ≥0∞} {a : ι → ℝ≥0∞}
  {φ : ι → List α → ℝ≥0∞}

/-- A member of a mixture inside `ν` is a component of `ν` with its mixture weight. -/
theorem isComponent_of_mixture (ha : ∑' i, a i ≤ 1) (hφ : ∀ i, IsSemimeasure (φ i))
    (hρ : IsSemimeasure ρ) (hν1 : ν [] ≤ 1) (hν : ∀ h, ν h = mixture a φ h + ρ h) (i : ι) :
    IsComponent ν (φ i) (a i) := by
  classical
  set a' : ι → ℝ≥0∞ := fun l => if l = i then 0 else a l with ha'def
  have ha' : IsSemimeasure (mixture a' φ) :=
    isSemimeasure_mixture ((tsum_le_tsum fun l => by
      simp only [ha'def]
      split_ifs <;> simp).trans ha) hφ
  have hsplit : ∀ h, mixture a φ h = a i * φ i h + mixture a' φ h := by
    intro h
    rw [mixture, tsum_eq_add_tsum_ite i]
    congr 1
    refine tsum_congr fun l => ?_
    simp only [ha'def]
    split_ifs <;> simp
  refine ⟨fun h => mixture a' φ h + ρ h, ha'.add_of_nil_le hρ ?_, fun h => by
    rw [hν, hsplit, add_assoc]⟩
  calc mixture a' φ [] + ρ [] ≤ mixture a φ [] + ρ [] := by
        gcongr
        rw [hsplit]
        exact le_add_self
    _ = ν [] := (hν []).symm
    _ ≤ 1 := hν1

end Mixture

/-! ### The lower bound -/

section Lower

variable {ι : Type} [Primcodable ι]

/-- **Lower bound for the weight of a hypothesis.** Let `U` be a universal monotone machine on
bits, `V` a prefix machine on the index type and `φ i` semimeasures, lower semicomputable
jointly in `i` and the history. There is a constant `k` such that every `φ i` is a component of
`M U` with weight `2^{-k} * 2^{-V.KP i}`; hence
`2^{-k} * 2^{-V.KP i} ≤ componentWeight (M U) (φ i)`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_isComponent_twoPowNeg_KP
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ k : ℕ, ∀ i, IsComponent (M U) (φ i) (2⁻¹ ^ k * twoPowNeg (V.KP i)) := by
  obtain ⟨k, ρ, hρ, hM⟩ := hU.exists_M_eq_mixture_twoPowNeg_KP_add V hφ hsemi
  have hsum : ∑' i, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP i) ≤ 1 := by
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))
      V.tsum_twoPowNeg_KP_le_one).trans (one_mul _).le
  exact ⟨k, fun i => isComponent_of_mixture hsum hsemi hρ (M_nil U).le hM i⟩

end Lower

/-! ### The coding theorem along an antichain -/

section Antichain

variable {β : Type} [Primcodable β] {ι : Type}

/-- Tapes that produce two incomparable histories do not exist. -/
theorem disjoint_produces_of_not_prefix (U : MonoMachine β) {x y : List β} (hxy : ¬ x <+: y)
    (hyx : ¬ y <+: x) : Disjoint (Produces U x) (Produces U y) := by
  rw [Set.disjoint_left]
  rintro ω ⟨n, hn⟩ ⟨n', hn'⟩
  have h1 := hn.trans (U.run_take_prefix ω (le_max_left n n'))
  have h2 := hn'.trans (U.run_take_prefix ω (le_max_right n n'))
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
  exacts [hxy h, hyx h]

/-- **Kraft's inequality for `M` along an antichain.** Pairwise incomparable histories have
total `M`-probability at most `1`. -/
theorem tsum_M_le_one_of_antichain [Countable ι] (U : MonoMachine β) {x : ι → List β}
    (hx : ∀ i j, i ≠ j → ¬ x i <+: x j) : ∑' i, M U (x i) ≤ 1 := by
  simp only [M]
  rw [← measure_iUnion (fun i j hij => disjoint_produces_of_not_prefix U (hx i j hij)
    (hx j i hij.symm)) fun i => measurableSet_produces U _]
  exact prob_le_one

variable [Primcodable ι]

/-- **The coding theorem along an antichain.** For an optimal prefix machine `V` on the index
type, a monotone machine `U` and a computable family of pairwise incomparable histories `x i`,
`M U (x i) ≤ 2 ^ c * 2^{-V.KP i}` with one constant `c`. -/
theorem _root_.SOA.Solomonoff.PrefixMachine.Optimal.exists_M_le_twoPowNeg_KP
    {V : PrefixMachine ι} (hV : V.Optimal) (U : MonoMachine β) {x : ι → List β}
    (hxc : Computable x) (hx : ∀ i j, i ≠ j → ¬ x i <+: x j) :
    ∃ c : ℕ, ∀ i, M U (x i) ≤ 2 ^ c * twoPowNeg (V.KP i) :=
  hV.le_twoPowNeg_KP ((lowerSemicomputable_M U).comp hxc) (tsum_M_le_one_of_antichain U hx)

end Antichain

/-! ### Two-sided bounds under effective separation -/

section TwoSided

variable {ι : Type} [Primcodable ι]

/-- **The weight of a hypothesis, under effective separation.** Let `U` be a universal monotone
machine on bits, `V` an optimal prefix machine on the index type, `φ i` semimeasures, lower
semicomputable jointly in `i` and the history, and `x i` a computable family of pairwise
incomparable histories (the witnesses). There are constants `k` and `c` such that for every `i`

* `2^{-k} * 2^{-V.KP i} ≤ componentWeight (M U) (φ i)`, and
* `componentWeight (M U) (φ i) * φ i (x i) ≤ 2 ^ c * 2^{-V.KP i}`.

The upper bound is useful when `φ i` gives its witness a probability bounded below
(`Universal.exists_componentWeight_le_div`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_componentWeight_bounds
    {U : MonoMachine Bool} (hU : Universal U) {V : PrefixMachine ι} (hV : V.Optimal)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) {x : ι → List Bool} (hxc : Computable x)
    (hx : ∀ i j, i ≠ j → ¬ x i <+: x j) :
    ∃ k c : ℕ, ∀ i,
      2⁻¹ ^ k * twoPowNeg (V.KP i) ≤ componentWeight (M U) (φ i) ∧
      componentWeight (M U) (φ i) * φ i (x i) ≤ 2 ^ c * twoPowNeg (V.KP i) := by
  obtain ⟨k, hk⟩ := hU.exists_isComponent_twoPowNeg_KP V hφ hsemi
  obtain ⟨c, hc⟩ := hV.exists_M_le_twoPowNeg_KP U hxc hx
  exact ⟨k, c, fun i => ⟨(hk i).le_componentWeight,
    (componentWeight_mul_le (M U) (φ i) (x i)).trans (hc i)⟩⟩

/-- **`componentWeight (M U) (φ i) ≍ 2^{-K(i)}`** when every hypothesis gives its witness a
probability at least `δ > 0`: the constants are `2^{-k}` and `2 ^ c / δ`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_componentWeight_le_div
    {U : MonoMachine Bool} (hU : Universal U) {V : PrefixMachine ι} (hV : V.Optimal)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) {x : ι → List Bool} (hxc : Computable x)
    (hx : ∀ i j, i ≠ j → ¬ x i <+: x j) {δ : ℝ≥0∞} (hδ0 : δ ≠ 0) (hδ : ∀ i, δ ≤ φ i (x i)) :
    ∃ k c : ℕ, ∀ i,
      2⁻¹ ^ k * twoPowNeg (V.KP i) ≤ componentWeight (M U) (φ i) ∧
      componentWeight (M U) (φ i) ≤ 2 ^ c * twoPowNeg (V.KP i) / δ := by
  obtain ⟨k, c, h⟩ := hU.exists_componentWeight_bounds hV hφ hsemi hxc hx
  refine ⟨k, c, fun i => ⟨(h i).1, ?_⟩⟩
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ((hsemi i).ne_top _) (hδ i)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hδ0) (Or.inl hδtop)]
  exact (mul_le_mul_right (hδ i) _).trans (h i).2

end TwoSided

/-! ### Without separation there is no upper bound -/

section NoUpper

variable {α : Type*} {ι : Type} [Primcodable ι]

/-- Among infinitely many different hypotheses there is one all of whose indices have
`2^{-V.KP}` below a given `ε > 0` (Kraft's inequality). -/
theorem exists_forall_twoPowNeg_KP_lt (V : PrefixMachine ι) {H : Type*} {f : ι → H}
    (hf : (Set.range f).Infinite) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ i, ∀ j, f j = f i → twoPowNeg (V.KP j) < ε := by
  have hfin : {j | ε ≤ twoPowNeg (V.KP j)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top V.tsum_twoPowNeg_KP_le_one) hε
  obtain ⟨y, ⟨i, rfl⟩, hy⟩ := hf.exists_notMem_finite (hfin.image f)
  exact ⟨i, fun j hj => not_le.1 fun hle => hy ⟨j, hle, hj⟩⟩

/-- **No upper bound by complexity without separation.** Let `φ i` be a family with infinitely
many different members, all of component weight at least `w₀ > 0` in `ν`. Then for no prefix
machine `V` and no finite constant `C` is
`componentWeight ν (φ i) ≤ C * ⨆ j with φ j = φ i, 2^{-V.KP j}` for all `i`: the weight is not
bounded by the complexity of the hypothesis, even when that is taken over all its indices. -/
theorem not_exists_componentWeight_le_mul_iSup (V : PrefixMachine ι) {ν : List α → ℝ≥0∞}
    {φ : ι → List α → ℝ≥0∞} (hφ : (Set.range φ).Infinite) {w₀ : ℝ≥0∞} (hw0 : w₀ ≠ 0)
    (hw : ∀ i, w₀ ≤ componentWeight ν (φ i)) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, componentWeight ν (φ i) ≤
      C * ⨆ (j : ι) (_ : φ j = φ i), twoPowNeg (V.KP j) := by
  rintro ⟨C, hCtop, hC⟩
  -- shrink `w₀` to a finite positive number
  obtain ⟨w, hw0', hwlt⟩ : ∃ w : ℝ≥0∞, w ≠ 0 ∧ w < w₀ := by
    rcases eq_or_ne w₀ ⊤ with rfl | htop
    · exact ⟨1, one_ne_zero, ENNReal.one_lt_top⟩
    · exact ⟨w₀ / 2, (ENNReal.div_pos hw0 (by simp)).ne', ENNReal.half_lt_self hw0 htop⟩
  have hC0 : C ≠ 0 := by
    rintro rfl
    obtain ⟨_, i₀, rfl⟩ := hφ.nonempty
    have := (hw i₀).trans (hC i₀)
    rw [zero_mul] at this
    exact hw0 (le_antisymm this zero_le)
  obtain ⟨i, hi⟩ := exists_forall_twoPowNeg_KP_lt V hφ (ε := w / C)
    (ENNReal.div_pos hw0' hCtop).ne'
  have hsup : ⨆ (j : ι) (_ : φ j = φ i), twoPowNeg (V.KP j) ≤ w / C :=
    iSup₂_le fun j hj => (hi j hj).le
  have := calc w₀ ≤ componentWeight ν (φ i) := hw i
    _ ≤ C * ⨆ (j : ι) (_ : φ j = φ i), twoPowNeg (V.KP j) := hC i
    _ ≤ C * (w / C) := mul_le_mul_right hsup _
    _ = w := ENNReal.mul_div_cancel hC0 hCtop
  exact not_le.2 hwlt this

end NoUpper

/-! ### Exception rules with hand-picked weights

Armstrong's reply to Kosoy in the SOA thread: the model "everything functions according to these
priors … *except* for the odds of this one coin flip" is "a hack without evidence, so the hacked
model will not be validated". With the global rule `κ` and the exception rule
`κ.exceptOn κ' S` (`SOA.Stream.Semimeasure`) in a mixture with weights chosen by hand, the
history up to the first exceptional node cannot move their odds
(`posterior_div_posterior_of_eq` with `Kernel.pathProb_exceptOn`), so everything is decided by
the prior weights. The next section prices the exception inside a universal `M`: there the
weight of "`true`, except `false` at time `m`" is `≍ 2^{-K(m)}`
(`Universal.exists_cond_M_replicate_bounds`). -/

section HandWeights

variable {α : Type*} [Fintype α] {ι : Type*} {κ κ' : Kernel α} {S : Set (List α)}

/-- **A past exception is validated together with the global rule** (§2.2.1: models that differ
only where the history can no longer go are validated together, or neither is). -/
theorem Kernel.validates_exceptAt_iff {ν : List α → ℝ≥0∞} {m : ℕ} {x : List α}
    (hx : m < x.length) (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0)
    {ε : ℝ≥0∞} :
    Validates ν (κ.exceptAt κ' m).pathProb x ε ↔ Validates ν κ.pathProb x ε :=
  validates_congr (Kernel.cond_pathProb_exceptAt hx h0 h0')

/-- The odds of an exception rule against its global rule are frozen at the prior odds until an
exceptional node is passed: an instance of `posterior_div_posterior_of_eq`. -/
example {a : ι → ℝ≥0∞} {ν : ι → List α → ℝ≥0∞} {e g : ι} (hg : ν g = κ.pathProb)
    (he : ν e = (κ.exceptOn κ' S).pathProb) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    (hmix : mixture a ν h ≠ 0) (hmix' : mixture a ν h ≠ ⊤) :
    posterior a ν e h / posterior a ν g h = a e / a g :=
  posterior_div_posterior_of_eq e g (by rw [he, hg, Kernel.pathProb_exceptOn hS]) (hg ▸ h0)
    (hg ▸ κ.pathProb_ne_top h) hmix hmix'

/-- **The weight of an exception rule is at most its prior share.** In any mixture containing a
global rule and an exception rule built on it, after a history that has not passed an
exceptional node the posterior weight of the exception rule is at most `a e / (a e + a g)`. -/
theorem Kernel.posterior_exceptOn_le {a : ι → ℝ≥0∞} {ν : ι → List α → ℝ≥0∞} {e g : ι}
    (hne : e ≠ g) (hg : ν g = κ.pathProb)
    (he : ν e = (κ.exceptOn κ' S).pathProb) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0) :
    posterior a ν e h ≤ a e / (a e + a g) :=
  posterior_le_of_eq hne (by rw [he, hg, Kernel.pathProb_exceptOn hS]) (by rwa [hg])
    (by rw [hg]; exact κ.pathProb_ne_top h)

/-- **The prediction at the designated event.** In the mixture of a global rule (weight `a₀`)
and an exception rule built on it (weight `a₁`), the predicted probability of `b` at an
exceptional node `h` that is the first on its path is the prior-weighted average of the two
rules. The history plays no part. -/
theorem Kernel.cond_mixture_exceptOn_singleton (a₀ a₁ : ℝ≥0∞) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (hh : h ∈ S) (h0 : κ.pathProb h ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) h [b] =
      (a₀ * κ h b + a₁ * κ' h b) / (a₀ + a₁) := by
  have htop := κ.pathProb_ne_top h
  simp only [cond, mixture, tsum_bool, Bool.cond_false, Bool.cond_true,
    Kernel.pathProb_append_singleton, Kernel.pathProb_exceptOn hS,
    Kernel.exceptOn_apply_of_mem hh]
  have h1 : a₀ * (κ.pathProb h * κ h b) + a₁ * (κ.pathProb h * κ' h b) =
      κ.pathProb h * (a₀ * κ h b + a₁ * κ' h b) := by ring
  have h2 : a₀ * κ.pathProb h + a₁ * κ.pathProb h = κ.pathProb h * (a₀ + a₁) := by ring
  rw [h1, h2, ENNReal.mul_div_mul_left _ _ h0 htop]

/-- **Which of the two is validated is decided by the prior weights.** In the mixture of a
stochastic global rule (weight `a₀`) and an exception rule built on it (weight `a₁`), a history
that has not passed an exceptional node validates the global rule at every level
`ε ≥ a₁ / (a₀ + a₁)`. -/
theorem Kernel.validates_of_exceptOn (hκ : κ.IsStochastic) {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1)
    (ha₀ : a₀ ≠ 0) {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε1 : ε ≤ 1) :
    Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) κ.pathProb h ε := by
  have htop := κ.pathProb_ne_top h
  have hsemi : ∀ i : Bool,
      IsSemimeasure ((fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) i) := by
    rintro (_ | _) <;> exact Kernel.isSemimeasure_pathProb _
  have hsum : ∑' i : Bool, (fun i : Bool => bif i then a₁ else a₀) i ≤ 1 := by
    rw [tsum_bool]
    exact ha
  have hmixeq : mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb) h =
      (a₀ + a₁) * κ.pathProb h := by
    simp only [mixture, tsum_bool, Bool.cond_false, Bool.cond_true, Kernel.pathProb_exceptOn hS]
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
  exact hv.mono (isSemimeasure_mixture hsum hsemi) (Kernel.isMeasure_pathProb hκ) hmix0 h0 hε hε1

end HandWeights

section HandWeightsAsymptotic

open Filter Topology

variable {κ κ' : Kernel Bool}

/-- The mixture of three hypotheses: the global rule `κ`, a rival global rule `κ'`, and a third
hypothesis `χ`. -/
theorem Kernel.mixture_three (a : Fin 3 → ℝ≥0∞) (χ : List Bool → ℝ≥0∞) (x : List Bool) :
    mixture a ![κ.pathProb, κ'.pathProb, χ] x =
      a 0 * κ.pathProb x + a 1 * κ'.pathProb x + a 2 * χ x := by
  rw [mixture, tsum_fintype, Fin.sum_univ_three]
  rfl

/-- **The exception keeps its prior share.** Let `κ` be the true global rule and `κ'` a rival
global rule that the history refutes (hypotheses of `Kernel.ae_tendsto_pathProb_div`). Mix `κ`,
`κ'` and an exception rule `κ.exceptOn κ' S` with weights `a 0`, `a 1`, `a 2`. Along almost every
stream generated by `κ`, for every `δ > 0` and all large `n`: for *every* set `S` of exceptional
nodes not yet reached by time `n`, the posterior weight of the exception rule after `n`
observations lies between `a 2 / (a 0 + a 2 + a 1 * δ)` and `a 2 / (a 2 + a 0)`. For an `S` that
the path never meets, this is convergence to the prior share `a 2 / (a 2 + a 0)` as `n → ∞`; for
an `S` on the path it holds only up to the time `S` is reached. -/
theorem Kernel.ae_exception_posterior (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, Kernel.affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) (a : Fin 3 → ℝ≥0∞) :
    ∀ᵐ z ∂κ.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ᶠ n in atTop, ∀ S : Set (List Bool),
      (∀ k < n, z.take k ∉ S) →
      a 2 / (a 0 + a 2 + a 1 * δ) ≤
          posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ∧
        posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ≤
          a 2 / (a 2 + a 0) := by
  filter_upwards [Kernel.ae_tendsto_pathProb_div hκ hρ0 hgap hρ,
    Kernel.ae_forall_pathProb_ne_zero hκ] with z hz hne δ hδ
  filter_upwards [(tendsto_order.1 hz).2 δ (pos_iff_ne_zero.2 hδ)] with n hn S hS
  have h0 := hne n
  have htop := κ.pathProb_ne_top (z.take n)
  have hX : (κ.exceptOn κ' S).pathProb (z.take n) = κ.pathProb (z.take n) :=
    Kernel.pathProb_exceptOn fun x b hx => by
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
    rw [Kernel.mixture_three, hX]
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

end HandWeightsAsymptotic

/-! ### Hutter's instantaneous bound for the constant sequence -/

section Replicate

/-- The rule that emits the symbol `b` with probability `1`. -/
noncomputable def Kernel.point {α : Type*} [Fintype α] [DecidableEq α] (b : α) : Kernel α where
  toFun _ a := if a = b then 1 else 0
  sum_le_one _ := by simp

theorem Kernel.pathProb_point_replicate {α : Type*} [Fintype α] [DecidableEq α] (b : α)
    (m : ℕ) : (Kernel.point b).pathProb (List.replicate m b) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ', Kernel.pathProb_append_singleton, ih, one_mul]
    simp [Kernel.point]

/-- The hypotheses "`true` forever, except `false` at time `m`". -/
noncomputable def trueExceptAt (m : ℕ) : Kernel Bool :=
  (Kernel.point true).exceptAt (Kernel.point false) m

theorem isComputableFamily_trueExceptAt : Kernel.IsComputableFamily trueExceptAt := by
  have h : ∀ b : Bool, Kernel.IsComputableFamily fun _ : Unit => Kernel.point b := fun b =>
    Kernel.IsComputableFamily.of_finite fun _ a => by
      by_cases h : a = b
      · exact ⟨1, 1, fun _ => by simp [Kernel.point, h]⟩
      · exact ⟨0, 1, fun _ => by simp [Kernel.point, h]⟩
  exact ((h true).exceptAt (h false)).comp
    (Computable.pair (Computable.const ()) Computable.id)

/-- **The comparison with the uniform exception is one-sided.** In
`Kernel.le_componentWeight_exceptAt` the weight of "`κ`, except `κ'` at time `m`" is bounded
below by that of the uniform exception. It is not bounded above by it: there is a `ν` in which
the uniform exception has component weight `0` and another exception has weight at least `1`. -/
theorem exists_componentWeight_exceptAt_uniformLeaky_eq_zero :
    ∃ (ν : List Bool → ℝ≥0∞) (κ κ' : Kernel Bool), ν [] ≤ 1 ∧
      componentWeight ν (κ.exceptAt (Kernel.uniformLeaky Bool) 0).pathProb = 0 ∧
      1 ≤ componentWeight ν (κ.exceptAt κ' 0).pathProb := by
  refine ⟨((Kernel.point true).exceptAt (Kernel.point true) 0).pathProb, Kernel.point true,
    Kernel.point true, (Kernel.pathProb_nil _).le, ?_, ?_⟩
  · have h := componentWeight_mul_le
      ((Kernel.point true).exceptAt (Kernel.point true) 0).pathProb
      ((Kernel.point true).exceptAt (Kernel.uniformLeaky Bool) 0).pathProb [false]
    have e1 := Kernel.pathProb_exceptAt_append_cons_eq (Kernel.point true) (Kernel.point true)
      (m := 0) (x := []) rfl false []
    have e2 := Kernel.pathProb_exceptAt_append_cons_eq (Kernel.point true)
      (Kernel.uniformLeaky Bool) (m := 0) (x := []) rfl false []
    simp only [List.nil_append] at e1 e2
    rw [e1, e2] at h
    simpa [Kernel.point] using h
  · refine IsComponent.le_componentWeight
      ((isComponent_iff_forall_le (Kernel.isSemimeasure_pathProb _)).2 ⟨fun x => ?_, fun x s => ?_⟩)
    · rw [one_mul]
    · rw [one_mul, one_mul]

theorem pathProb_trueExceptAt (m : ℕ) :
    (trueExceptAt m).pathProb (List.replicate m true ++ [false]) = 1 := by
  rw [trueExceptAt, Kernel.pathProb_exceptAt_append_cons_eq _ _ (List.length_replicate ..),
    Kernel.pathProb_point_replicate]
  simp [Kernel.point]

theorem not_replicate_append_prefix {m n : ℕ} (hmn : m ≠ n) :
    ¬ (List.replicate m true ++ [false] <+: List.replicate n true ++ [false]) := by
  intro h
  have hlen := h.length_le
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  have hlt : m < n := by lia
  have := h.getElem (i := m) (by simp)
  simp [hlt] at this

/-- **After `m` ones, `M` predicts a zero with probability `≍ 2^{-K(m)}`** (Hutter 2007,
eq. (17) for the sequence `1^∞`: "`M(0 | 1ⁿ) =× 2^{-K(n)}`"). For a universal monotone machine
`U` on bits and an optimal prefix machine `V` on `ℕ` there are constants `k`, `c` with

  `2^{-k} * 2^{-V.KP m} ≤ cond (M U) (replicate m true) [false] ≤ 2 ^ c * 2^{-V.KP m}`

for every `m`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_cond_M_replicate_bounds
    {U : MonoMachine Bool} (hU : Universal U) {V : PrefixMachine ℕ} (hV : V.Optimal) :
    ∃ k c : ℕ, ∀ m : ℕ,
      2⁻¹ ^ k * twoPowNeg (V.KP m) ≤ cond (M U) (List.replicate m true) [false] ∧
      cond (M U) (List.replicate m true) [false] ≤ 2 ^ c * twoPowNeg (V.KP m) := by
  obtain ⟨k, hk⟩ := hU.exists_isComponent_twoPowNeg_KP V
    isComputableFamily_trueExceptAt.lowerSemicomputable_pathProb
    fun m => Kernel.isSemimeasure_pathProb _
  have hxc : Computable fun m : ℕ => List.replicate m true ++ [false] := by
    have hrec : Primrec fun m : ℕ => (Nat.rec [false] (fun _ l => true :: l) m : List Bool) :=
      Primrec.nat_rec₁ [false]
        (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂
    refine (hrec.of_eq fun m => ?_).to_comp
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.cons_append, ← ih]
  obtain ⟨c, hc⟩ := hV.exists_M_le_twoPowNeg_KP U hxc fun i j hij =>
    not_replicate_append_prefix hij
  -- `M U` gives the all-ones histories a probability bounded below
  have hpoint : (Kernel.point true).IsComputable :=
    Kernel.IsComputableFamily.of_finite fun _ a => by
      by_cases h : a = true
      · exact ⟨1, 1, fun _ => by simp [Kernel.point, h]⟩
      · exact ⟨0, 1, fun _ => by simp [Kernel.point, h]⟩
  obtain ⟨k', ρ, -, hρ⟩ := hU.exists_M_eq_add_of_lowerSemicomputable
    hpoint.lowerSemicomputable_pathProb (Kernel.pathProb_nil _)
    (Kernel.isSemimeasure_pathProb _).add_le_bool
  have hones : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ k' ≤ M U (List.replicate m true) := fun m => by
    rw [hρ, Kernel.pathProb_point_replicate, mul_one]
    exact le_self_add
  refine ⟨k, c + k', fun m => ⟨?_, ?_⟩⟩
  · have h1 := (hk m).mul_le (List.replicate m true ++ [false])
    rw [pathProb_trueExceptAt, mul_one] at h1
    calc 2⁻¹ ^ k * twoPowNeg (V.KP m) ≤ M U (List.replicate m true ++ [false]) := h1
      _ = M U (List.replicate m true ++ [false]) / 1 := (div_one _).symm
      _ ≤ cond (M U) (List.replicate m true) [false] :=
          ENNReal.div_le_div_left (M_le_one U _) _
  · calc cond (M U) (List.replicate m true) [false]
        ≤ 2 ^ c * twoPowNeg (V.KP m) / 2⁻¹ ^ k' :=
          ENNReal.div_le_div (hc m) (hones m)
      _ = 2 ^ (c + k') * twoPowNeg (V.KP m) := by
          rw [div_eq_mul_inv, ← ENNReal.inv_pow, inv_inv, pow_add]
          ring

end Replicate

end SOA.Stream

#print axioms SOA.Solomonoff.Universal.exists_isComponent_twoPowNeg_KP
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.exists_M_le_twoPowNeg_KP
#print axioms SOA.Solomonoff.Universal.exists_componentWeight_bounds
#print axioms SOA.Solomonoff.Universal.exists_componentWeight_le_div
#print axioms SOA.Stream.not_exists_componentWeight_le_mul_iSup
#print axioms SOA.Stream.exists_componentWeight_exceptAt_uniformLeaky_eq_zero
#print axioms SOA.Solomonoff.Universal.exists_cond_M_replicate_bounds
