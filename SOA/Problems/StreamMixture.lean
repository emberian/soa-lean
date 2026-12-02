import SOA.Stream.Mixture
import SOA.Problems.Temporal

set_option autoImplicit false

/-!
# Problem models as stream mixtures

`SOA.Stream` works with semimeasures `List α → ℝ≥0∞` and their mixtures, with no
observers and no worlds. This file is the plug: a problem of `SOA/Problems/` is a mixture, in
that sense, of its observer-streams.

* `threadHypothesis X L (w, t)`: the observer-stream of thread `t` in world `w` as a stream
  hypothesis (`1` on its prefixes), a `Stream.IsSemimeasure`
  (`isSemimeasure_threadHypothesis`).
* `threadWeight X L b (w, t) = prior w * b.sel w t` on threads, `0` elsewhere.
* `ofReal_rho_eq_mixture`: for a nonnegative bridge, `rho X L b univ` is
  `Stream.mixture (threadWeight X L b) (threadHypothesis X L)`.
* `ofReal_cred_eq_sum_posterior`: **`cred` is `Stream.posterior`**: the credence in a world
  event is the total posterior weight of the observer-streams of its worlds.
* `IsSemimeasure.toStream`: a rational semimeasure in the sense of `Temporal.lean` is a
  `Stream.IsSemimeasure` after the cast.

Scope: the mixture identity is for the whole world space (`univ`) and for the thread weights
of a bridge (`rho`, i.e. bridges that are sure to continue; not `rhoAll`), and bridges carry no
Kraft bound, so `isSemimeasure_rho` applies
only to bridges of total weight at most one (the census, not the address bridge).
-/

open scoped ENNReal
open Finset

namespace SOA.Problems

variable {W S α : Type*} [DecidableEq S] [DecidableEq α] (X : Experiment W S α)
  (L : W → Lineage S)

/-- The observer-stream of thread `i.2` in world `i.1`, as a hypothesis about a stream. -/
noncomputable def threadHypothesis (i : W × S) (h : List α) : ℝ≥0∞ :=
  if h <+: stream X L i.1 i.2 then 1 else 0

omit [DecidableEq S] in
/-- Every observer-stream is a semimeasure on finite streams. -/
theorem isSemimeasure_threadHypothesis (i : W × S) :
    SOA.Stream.IsSemimeasure (threadHypothesis X L i) where
  nil_le := by simp [threadHypothesis]
  superadditive h s := by
    simp only [threadHypothesis]
    by_cases hp : h <+: stream X L i.1 i.2
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_boole]
      have : (s.filter fun a => h ++ [a] <+: stream X L i.1 i.2).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        have h3 := List.prefix_of_prefix_length_le h1 h2 (by simp)
        simpa using (List.prefix_append_right_inj h).1 h3
      exact_mod_cast this
    · have h1 : ∀ a, ¬ h ++ [a] <+: stream X L i.1 i.2 :=
        fun a ha => hp ((List.prefix_append h [a]).trans ha)
      simp [h1]

/-- The prior weight of an observer-stream under a bridge. -/
noncomputable def threadWeight (b : Bridge W S) (i : W × S) : ℝ≥0∞ :=
  if i.2 ∈ threads X L i.1 then ENNReal.ofReal (X.prior i.1 * b.sel i.1 i.2 : ℚ) else 0

/-- `rho` on a world event `E`, as the part of the stream mixture carried by the worlds of
`E`. -/
theorem ofReal_rho_eq_sum [Fintype S] (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S} (hb : b.Nonneg)
    (E : Finset W) (h : List α) :
    ENNReal.ofReal (rho X L b E h : ℚ) =
      ∑ w ∈ E, ∑ t, threadWeight X L b (w, t) * threadHypothesis X L (w, t) h := by
  rw [rho]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (by exact_mod_cast hp w)
    (Finset.sum_nonneg fun t _ => by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (by exact_mod_cast hp w)
    (by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t => t ∈ threads X L w)]
  have hz : ∑ t ∈ univ.filter (fun t => ¬ t ∈ threads X L w),
      threadWeight X L b (w, t) * threadHypothesis X L (w, t) h = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [threadWeight, (Finset.mem_filter.1 ht).2]
  rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [threadWeight, ht, ite_true, threadHypothesis]
  split_ifs <;> simp

/-- **A problem is a stream mixture of its observer-streams.** -/
theorem ofReal_rho_eq_mixture [Fintype W] [Fintype S] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W S} (hb : b.Nonneg) (h : List α) :
    ENNReal.ofReal (rho X L b univ h : ℚ) =
      SOA.Stream.mixture (threadWeight X L b) (threadHypothesis X L) h := by
  rw [ofReal_rho_eq_sum X L hp hb, SOA.Stream.mixture, tsum_fintype, Fintype.sum_prod_type]

/-- **The credence of a problem is a stream posterior.** For a nonnegative prior and bridge,
the credence `cred X L b E h` in the world event `E` is the total `SOA.Stream.posterior` weight,
after `h`, of the observer-streams of the worlds of `E` in the mixture of
`ofReal_rho_eq_mixture`. So the Bayesian machinery of `SOA.Stream` (`posterior_append`,
`posterior_div_posterior_of_eq`, validation) applies to the problem models verbatim. -/
theorem ofReal_cred_eq_sum_posterior [Fintype W] [Fintype S] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W S} (hb : b.Nonneg) (E : Finset W) (h : List α) :
    ENNReal.ofReal (cred X L b E h : ℚ) =
      ∑ w ∈ E, ∑ t, SOA.Stream.posterior (threadWeight X L b) (threadHypothesis X L) (w, t) h := by
  simp only [SOA.Stream.posterior, ← ENNReal.sum_div]
  rw [← ofReal_rho_eq_sum X L hp hb, ← ofReal_rho_eq_mixture X L hp hb, cred]
  have hE := rho_nonneg X L hp hb E h
  rcases (rho_nonneg X L hp hb univ h).lt_or_eq with hU | hU
  · push_cast
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hU)]
  · have hle : rho X L b E h ≤ rho X L b univ h := by
      simp only [rho]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun w _ _ =>
        mul_nonneg (hp w) (Finset.sum_nonneg fun t _ => ?_)
      split_ifs <;> [exact hb w t; exact le_rfl]
    have hE0 : rho X L b E h = 0 := le_antisymm (hU ▸ hle) hE
    simp [← hU, hE0]

omit [DecidableEq S] [DecidableEq α] in
/-- A rational semimeasure is a semimeasure in the sense of `SOA.Stream`. -/
theorem IsSemimeasure.toStream [Fintype α] {ν : List α → ℚ} (hν : IsSemimeasure ν) :
    SOA.Stream.IsSemimeasure fun h => ENNReal.ofReal (ν h : ℚ) where
  nil_le := ENNReal.ofReal_le_one.2 (by exact_mod_cast hν.nil_le_one)
  superadditive h s := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => by exact_mod_cast hν.nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∑ a ∈ s, ν (h ++ [a]) ≤ ∑ a, ν (h ++ [a]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ => hν.nonneg _
    exact_mod_cast h1.trans (hν.sum_append_singleton_le h)

end SOA.Problems
