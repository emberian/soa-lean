import SOA.Stream.SizeBias

/-!
# Classic size-bias effects: inspection, friendship, Berkson

Three textbook "paradoxes" as instances of `SOA.Stream.SizeBias`.

**Sampling a unit, reporting its group.** If every element `t` of a finite set `T` belongs to a
group `π t`, the group of a uniformly random element is the size-biased law of a uniformly random
group, with the group's cardinality as its size (`map_unif_eq_sizeBiased`,
`sum_comp_div_card_eq_integral_sizeBiased`). Arratia and Goldstein's cafeteria (§2): ask the
*students* how many sat at their table and you get the size-biased law of the table size.

* **Inspection / waiting-time paradox** (`inspection_mean`, `inspection_mean_ge`,
  `inspection_wait`): a timetable of `ι` consecutive intervals of lengths `ℓ i` (whole time
  slots). A uniformly random slot lies in an interval whose expected length is
  `E[ℓ] + Var[ℓ] / E[ℓ] = ∑ ℓ² / ∑ ℓ`, not `E[ℓ]`, and the expected wait to the end of that
  interval is half of that plus a half slot.
* **Friendship paradox** (Feld 1991; `feld_mean`, `feld_mean_ge`, `feld_mean_eq_iff`): the
  person at the far end of a uniformly random friendship tie has `E[d] + Var[d] / E[d]` friends
  on average. `card_dart_le_sum_degree_div`, `sum_degree_le_sum_mean_neighbor_degree`: the
  individual-level form: the average over people of the mean number of friends of their friends
  is at least the mean number of friends.
* **Berkson's paradox** (`berkson`, `berkson_neg_iff`): two independent events are negatively
  correlated among the cases in which at least one occurs, with covariance exactly
  `- P(A) P(B) (1 - P(A ∪ B)) / P(A ∪ B)²`. By `sizeBiased_indicator_one`, that selection is
  the size bias with size `1_{A ∪ B}`.

## Fidelity

* **Feld.** "the mean number of friends of friends is always greater than the mean number of
  friends of individuals" (abstract, p. 1464; the body, p. 1470, says "always at least as
  great"); "mean number of friends of friends = (Σxᵢ²)/(Σxᵢ) = mean(x) + variance(x)/mean(x)"
  (p. 1470 and note 4). Proved: `feld_mean_eq_sum_sq`, `feld_mean`
  (variance with the population normalisation `1/n`, as in Feld). "Always greater" is "at least,
  with equality iff every person has the same number of friends" (`feld_mean_eq_iff`).
  Feld's "mean individual mean number of friends' friends", `ΣΣ(xⱼ/xᵢ)/n` (p. 1472, note 6),
  and his remark that it is minimised, at the mean number of friends, when every pair of friends
  has equal numbers of friends, give the inequality `sum_degree_le_sum_mean_neighbor_degree`.
  Isolated people contribute `0` to both sides, so it holds whether one averages over all `n`
  people (as Feld's formula does) or over those with friends. Feld's conjectured maximum
  `mean + 2 variance/mean` (note 7) is not formalised.
* **Arratia–Goldstein §1 (after Feller).** Their waiting-time paradox is for a Poisson process
  on the line. What is proved here is the finite timetable version (a uniformly random slot of a
  finite schedule): no renewal theory and no limit theorem. The general statement about any law
  of lengths is `integral_sizeBiased_self`.
* **Negative tests.** `inspection_mean_eq_iff` / `feld_mean_eq_iff`: the excess vanishes iff the
  variance does. `berkson_neg_iff`: no negative correlation when one event is null or the
  selection is almost sure.
* **Non-vacuity.** `feld_star` (a star with three leaves: mean degree `3/2`, mean degree of a
  friend `2`).

## References

* S. L. Feld, *Why your friends have more friends than you do*, American Journal of Sociology
  96 (6) (1991) 1464–1477, doi:10.1086/229693. Full text obtained (JSTOR scan, OCR; figures
  and tables illegible); the passages used are the abstract (p. 1464), pp. 1469–72 and
  notes 4–7.
* R. Arratia, L. Goldstein, *Size bias, sampling, the waiting time paradox, and infinite
  divisibility: when is the increment independent?*, arXiv:1007.3910 (2010). Read: §§1–3.
* J. Berkson, *Limitations of the application of fourfold table analysis to hospital data*,
  Biometrics Bulletin 2 (1946) 47–53. Not obtained; the statement proved is the standard one
  for independent events and is self-contained.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SOA.Stream

/-! ### Sampling a unit, reporting its group -/

section Fibre

variable {T I : Type*} [Fintype T] [Nonempty T] [Fintype I] [Nonempty I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

/-- The number of elements in the group `i`, as a size. -/
def fibreCard (π : T → I) (i : I) : ℝ≥0 := (#{t | π t = i} : ℕ)

omit [Nonempty T] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem sum_fibreCard (π : T → I) : ∑ i, (fibreCard π i : ℝ) = Fintype.card T := by
  have h := Finset.card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ =>
    mem_univ _
  simp only [fibreCard, NNReal.coe_natCast]
  rw [← Nat.cast_sum, ← h, Finset.card_univ]

omit [Nonempty T] [Nonempty I] in
theorem integral_fibreCard (π : T → I) :
    ∫ i, (fibreCard π i : ℝ) ∂unif I = Fintype.card T / Fintype.card I := by
  rw [integral_unif, sum_fibreCard]

theorem integral_fibreCard_pos (π : T → I) : 0 < ∫ i, (fibreCard π i : ℝ) ∂unif I := by
  rw [integral_fibreCard]
  positivity

omit [Nonempty T] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem sum_comp_eq_sum_fibreCard_mul (π : T → I) (g : I → ℝ) :
    ∑ t, g (π t) = ∑ i, (fibreCard π i : ℝ) * g i := by
  rw [← Finset.sum_fiberwise (s := univ) (g := π)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], Finset.sum_const,
    nsmul_eq_mul]
  simp [fibreCard]

/-- **Sampling a unit, reporting its group**: the average over the elements `t` of a quantity
`g` of their group is the size-biased average of `g` over the groups. -/
theorem sum_comp_div_card_eq_integral_sizeBiased (π : T → I) (g : I → ℝ) :
    (∑ t, g (π t)) / Fintype.card T = ∫ i, g i ∂sizeBiased (unif I) (fibreCard π) := by
  rw [integral_sizeBiased .of_discrete .of_finite (integral_fibreCard_pos π),
    integral_fibreCard, integral_unif, sum_comp_eq_sum_fibreCard_mul]
  field_simp

/-- **Sampling a unit, reporting its group**, as an identity of laws: the group of a uniformly
random element has the size-biased law of a uniformly random group. -/
theorem map_unif_eq_sizeBiased [MeasurableSpace T] [MeasurableSingletonClass T] (π : T → I) :
    (unif T).map π = sizeBiased (unif I) (fibreCard π) := by
  have := isProbabilityMeasure_sizeBiased' (μ := unif I) (n := fibreCard π) .of_finite
    (integral_fibreCard_pos π)
  refine Measure.ext_of_singleton fun i => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((unif T).map π).real {i} = (sizeBiased (unif I) (fibreCard π)).real {i}
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton i),
    sizeBiased_real .of_discrete .of_finite (integral_fibreCard_pos π) (measurableSet_singleton i),
    integral_fibreCard, ← integral_indicator_one (.of_discrete),
    ← integral_indicator (measurableSet_singleton i), integral_unif, integral_unif]
  have h1 : ∑ t, (π ⁻¹' {i}).indicator (1 : T → ℝ) t = fibreCard π i := by
    simp [Set.indicator, fibreCard, Finset.sum_boole]
  have h2 : ∑ j, ({i} : Set I).indicator (fun j => (fibreCard π j : ℝ)) j = fibreCard π i := by
    simp [Set.indicator]
  rw [h1, h2]
  field_simp

end Fibre

/-! ### The inspection paradox -/

section Inspection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] (ℓ : ι → ℕ)

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem fibreCard_sigma_fst (i : ι) :
    fibreCard (fun t : Σ i, Fin (ℓ i) => t.1) i = ℓ i := by
  have : ({t | t.1 = i} : Finset (Σ i, Fin (ℓ i))) = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨k, rfl⟩
    · rintro ⟨k', h⟩
      exact (congrArg Sigma.fst h).symm
  simp [fibreCard, this]

variable (hℓ : 0 < ∑ i, ℓ i)

omit [DecidableEq ι] in
include hℓ in
theorem integral_length_pos : 0 < ∫ i, ((ℓ i : ℝ≥0) : ℝ) ∂unif ι := by
  rw [integral_unif]
  simp only [NNReal.coe_natCast]
  have : (0 : ℝ) < ∑ i, (ℓ i : ℝ) := by exact_mod_cast hℓ
  positivity

include hℓ in
/-- **The inspection paradox.** In a timetable of intervals of lengths `ℓ i`, the interval that
covers a uniformly random time slot has expected length `E[ℓ] + Var[ℓ] / E[ℓ]`, where `E` and
`Var` are over a uniformly random interval. -/
theorem inspection_mean :
    (∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) =
      ∫ i, (ℓ i : ℝ) ∂unif ι + Var[fun i => (ℓ i : ℝ); unif ι] / ∫ i, (ℓ i : ℝ) ∂unif ι := by
  have : Nonempty (Σ i, Fin (ℓ i)) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hℓ.ne'
    exact ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩⟩
  have h := sum_comp_div_card_eq_integral_sizeBiased (fun t : Σ i, Fin (ℓ i) => t.1)
    (fun i => ((ℓ i : ℝ≥0) : ℝ))
  have hfc : fibreCard (fun t : Σ i, Fin (ℓ i) => t.1) = fun i => (ℓ i : ℝ≥0) :=
    funext (fibreCard_sigma_fst ℓ)
  rw [hfc, integral_sizeBiased_self (n := fun i => (ℓ i : ℝ≥0)) .of_discrete
    (integral_length_pos ℓ hℓ) .of_discrete] at h
  simpa using h

include hℓ in
/-- **The inspection inequality**: the covering interval is longer on average than an
interval. -/
theorem inspection_mean_ge :
    ∫ i, (ℓ i : ℝ) ∂unif ι ≤ (∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) := by
  rw [inspection_mean ℓ hℓ]
  have := integral_length_pos ℓ hℓ
  simp only [NNReal.coe_natCast] at this
  exact le_add_of_nonneg_right (div_nonneg (variance_nonneg _ _) this.le)

include hℓ in
/-- The covering interval has the mean length exactly when the lengths have no variance. -/
theorem inspection_mean_eq_iff :
    (∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) = ∫ i, (ℓ i : ℝ) ∂unif ι ↔
      Var[fun i => (ℓ i : ℝ); unif ι] = 0 := by
  have := integral_length_pos ℓ hℓ
  simp only [NNReal.coe_natCast] at this
  rw [inspection_mean ℓ hℓ, add_eq_left, div_eq_zero_iff]
  simp [this.ne']

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The covering interval has expected length `∑ ℓ² / ∑ ℓ`. -/
theorem inspection_mean_eq_sum_sq :
    (∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) =
      (∑ i, (ℓ i : ℝ) ^ 2) / ∑ i, (ℓ i : ℝ) := by
  rw [Fintype.sum_sigma]
  simp [sq]

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **The waiting-time paradox.** From a uniformly random time slot, the expected wait to the
end of the current interval (counting the current slot) is half the expected length of the
covering interval plus half a slot, so it exceeds `(E[ℓ] + 1) / 2` by `Var[ℓ] / (2 E[ℓ])`. -/
theorem inspection_wait :
    (∑ t : Σ i, Fin (ℓ i), ((ℓ t.1 : ℝ) - (t.2 : ℕ))) / ∑ i, (ℓ i : ℝ) =
      ((∑ t : Σ i, Fin (ℓ i), (ℓ t.1 : ℝ)) / ∑ i, (ℓ i : ℝ) +
        (∑ i, (ℓ i : ℝ)) / ∑ i, (ℓ i : ℝ)) / 2 := by
  have gauss : ∀ m : ℕ, ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have key : ∀ m : ℕ, ∑ k : Fin m, ((m : ℝ) - (k : ℕ)) = ((m : ℝ) * m + m) / 2 := by
    intro m
    rw [Fin.sum_univ_eq_sum_range (fun k => (m : ℝ) - (k : ℝ)) m, Finset.sum_sub_distrib,
      Finset.sum_const, card_range, nsmul_eq_mul, gauss]
    ring
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← add_div, ← Finset.sum_add_distrib, ← Finset.sum_div]
  ring

end Inspection

/-! ### The friendship paradox -/

section Friendship

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

omit [Nonempty V] in
theorem fibreCard_dart_snd (v : V) : fibreCard (fun d : G.Dart => d.snd) v = G.degree v := by
  have h : #{d : G.Dart | d.snd = v} = #{d : G.Dart | d.fst = v} :=
    Finset.card_equiv SimpleGraph.Dart.symm_involutive.toPerm fun d => by simp
  simp [fibreCard, h, G.dart_fst_fiber_card_eq_degree]

omit [Nonempty V] in
/-- Feld's formula: the mean number of friends of the person at the far end of a friendship tie
is `∑ d² / ∑ d`. -/
theorem feld_mean_eq_sum_sq :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart =
      (∑ v, (G.degree v : ℝ) ^ 2) / ∑ v, (G.degree v : ℝ) := by
  rw [sum_comp_eq_sum_fibreCard_mul (fun d : G.Dart => d.snd) (fun v => (G.degree v : ℝ)),
    G.dart_card_eq_sum_degrees]
  simp [fibreCard_dart_snd, sq]

variable [MeasurableSpace V] [MeasurableSingletonClass V] (hG : 0 < ∑ v, G.degree v)

omit [DecidableEq V] in
include hG in
theorem integral_degree_pos : 0 < ∫ v, ((G.degree v : ℝ≥0) : ℝ) ∂unif V := by
  rw [integral_unif]
  simp only [NNReal.coe_natCast]
  have : (0 : ℝ) < ∑ v, (G.degree v : ℝ) := by exact_mod_cast hG
  positivity

include hG in
/-- **The friendship paradox** (Feld 1991). The person at the far end of a uniformly random
friendship tie has `E[d] + Var[d] / E[d]` friends on average, where `E` and `Var` are over a
uniformly random person. -/
theorem feld_mean :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart =
      ∫ v, (G.degree v : ℝ) ∂unif V +
        Var[fun v => (G.degree v : ℝ); unif V] / ∫ v, (G.degree v : ℝ) ∂unif V := by
  have : Nonempty G.Dart := by
    rw [← Fintype.card_pos_iff, G.dart_card_eq_sum_degrees]
    exact hG
  have h := sum_comp_div_card_eq_integral_sizeBiased (fun d : G.Dart => d.snd)
    (fun v => ((G.degree v : ℝ≥0) : ℝ))
  rw [G.dart_card_eq_sum_degrees] at h
  have hfc : fibreCard (fun d : G.Dart => d.snd) = fun v => (G.degree v : ℝ≥0) :=
    funext (fibreCard_dart_snd G)
  rw [hfc, integral_sizeBiased_self (n := fun v => (G.degree v : ℝ≥0)) .of_discrete
    (integral_degree_pos G hG) .of_discrete] at h
  rw [G.dart_card_eq_sum_degrees]
  simpa using h

include hG in
/-- **Your friends have at least as many friends as you do, on average.** -/
theorem feld_mean_ge :
    ∫ v, (G.degree v : ℝ) ∂unif V ≤
      (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart := by
  rw [feld_mean G hG]
  have := integral_degree_pos G hG
  simp only [NNReal.coe_natCast] at this
  exact le_add_of_nonneg_right (div_nonneg (variance_nonneg _ _) this.le)

include hG in
/-- Equality holds in the friendship paradox exactly when the number of friends has no
variance. -/
theorem feld_mean_eq_iff :
    (∑ d : G.Dart, (G.degree d.snd : ℝ)) / Fintype.card G.Dart = ∫ v, (G.degree v : ℝ) ∂unif V ↔
      Var[fun v => (G.degree v : ℝ); unif V] = 0 := by
  have := integral_degree_pos G hG
  simp only [NNReal.coe_natCast] at this
  rw [feld_mean G hG, add_eq_left, div_eq_zero_iff]
  simp [this.ne']

omit [Nonempty V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The individual-level friendship paradox, over ties: the ratio "friend's number of friends
over one's own" averages to at least `1` over the friendship ties. -/
theorem card_dart_le_sum_degree_div :
    (Fintype.card G.Dart : ℝ) ≤ ∑ d : G.Dart, (G.degree d.snd : ℝ) / G.degree d.fst := by
  have hpos : ∀ d : G.Dart, (0 : ℝ) < G.degree d.fst ∧ (0 : ℝ) < G.degree d.snd := fun d =>
    ⟨by exact_mod_cast (G.degree_pos_iff_exists_adj d.fst).2 ⟨d.snd, d.adj⟩,
      by exact_mod_cast (G.degree_pos_iff_exists_adj d.snd).2 ⟨d.fst, d.adj.symm⟩⟩
  have hsymm : ∑ d : G.Dart, (G.degree d.snd : ℝ) / G.degree d.fst =
      ∑ d : G.Dart, (G.degree d.fst : ℝ) / G.degree d.snd :=
    Equiv.sum_comp SimpleGraph.Dart.symm_involutive.toPerm
      (fun d : G.Dart => (G.degree d.fst : ℝ) / G.degree d.snd)
  have h2 : ∑ _d : G.Dart, (2 : ℝ) ≤
      ∑ d : G.Dart, ((G.degree d.snd : ℝ) / G.degree d.fst +
        (G.degree d.fst : ℝ) / G.degree d.snd) := by
    refine Finset.sum_le_sum fun d _ => ?_
    obtain ⟨h1, h2⟩ := hpos d
    rw [div_add_div _ _ h1.ne' h2.ne', le_div_iff₀ (mul_pos h1 h2)]
    nlinarith [sq_nonneg ((G.degree d.snd : ℝ) - G.degree d.fst)]
  rw [Finset.sum_add_distrib, ← hsymm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

omit [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- **The individual-level friendship paradox.** The sum over people of the mean number of
friends of their friends is at least the sum of the numbers of friends (people without friends
contribute `0` to both sides). -/
theorem sum_degree_le_sum_mean_neighbor_degree :
    ∑ v, (G.degree v : ℝ) ≤ ∑ v, (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / G.degree v := by
  have h := card_dart_le_sum_degree_div G
  rw [G.dart_card_eq_sum_degrees, Nat.cast_sum] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise (s := univ) (g := fun d : G.Dart => d.fst)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [G.dart_fst_fiber v, Finset.sum_image fun _ _ _ _ h => G.dartOfNeighborSet_injective v h,
    Finset.sum_div]
  simp only [SimpleGraph.dartOfNeighborSet]
  rw [← Finset.sum_coe_sort (G.neighborFinset v) fun u => (G.degree u : ℝ) / G.degree v]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp) _ _ fun _ => rfl

end Friendship

/-! ### An instance: the star with three leaves -/

/-- The star: person `0` is friends with `1`, `2`, `3`, who have no other friends. -/
def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a _ => a = 0

instance : DecidableRel star.Adj := fun a b => by
  unfold star
  simp only [SimpleGraph.fromRel_adj]
  infer_instance

theorem degree_star : ∀ v, star.degree v = if v = 0 then 3 else 1 := by decide

/-- In the star, a person has `3/2` friends on average, and the person at the far end of a
friendship tie has `2`. -/
theorem feld_star :
    (∑ v, (star.degree v : ℝ)) / 4 = 3 / 2 ∧
      (∑ d : star.Dart, (star.degree d.snd : ℝ)) / Fintype.card star.Dart = 2 := by
  rw [feld_mean_eq_sum_sq]
  simp [Fin.sum_univ_four, degree_star]
  norm_num

/-! ### Berkson's paradox -/

section Berkson

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem cond_real {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  simp [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- **Berkson's paradox, exactly.** If `A` and `B` are independent, then among the cases in
which at least one of them occurs their covariance is
`- P(A) P(B) (1 - P(A ∪ B)) / P(A ∪ B)²`. -/
theorem berkson (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : μ.real (A ∩ B) = μ.real A * μ.real B) (hU : μ.real (A ∪ B) ≠ 0) :
    cov[A.indicator 1, B.indicator 1; μ[|A ∪ B]] =
      -(μ.real A * μ.real B * (1 - μ.real (A ∪ B)) / μ.real (A ∪ B) ^ 2) := by
  have hU0 : μ (A ∪ B) ≠ 0 := fun h => hU (by simp [Measure.real, h])
  have := cond_isProbabilityMeasure hU0
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ[|A ∪ B] :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [covariance_indicator_one_left hA hi, integral_indicator_one hB,
    integral_indicator_one hB, measureReal_restrict_apply hB, cond_real (hA.union hB),
    cond_real (hA.union hB), cond_real (hA.union hB),
    show (A ∪ B) ∩ (B ∩ A) = A ∩ B by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto,
    Set.inter_eq_self_of_subset_right Set.subset_union_left,
    Set.inter_eq_self_of_subset_right Set.subset_union_right, hAB]
  field_simp
  ring

/-- **Berkson's paradox.** Two independent events are negatively correlated given that at least
one occurs, iff both have positive probability and the selection is not almost sure. -/
theorem berkson_neg_iff (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : μ.real (A ∩ B) = μ.real A * μ.real B) (hU : μ.real (A ∪ B) ≠ 0) :
    cov[A.indicator 1, B.indicator 1; μ[|A ∪ B]] < 0 ↔
      0 < μ.real A ∧ 0 < μ.real B ∧ μ.real (A ∪ B) < 1 := by
  rw [berkson hA hB hAB hU, neg_lt_zero]
  have hU' : 0 < μ.real (A ∪ B) ^ 2 := by positivity
  have h1 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  rw [div_pos_iff_of_pos_right hU']
  constructor
  · intro h
    have hA0 : μ.real A ≠ 0 := fun h0 => by simp [h0] at h
    have hB0 : μ.real B ≠ 0 := fun h0 => by simp [h0] at h
    have hU1 : μ.real (A ∪ B) ≠ 1 := fun h0 => by simp [h0] at h
    exact ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0),
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0), lt_of_le_of_ne h1 hU1⟩
  · rintro ⟨h1, h2, h3⟩
    exact mul_pos (mul_pos h1 h2) (sub_pos.2 h3)

end Berkson

end SOA.Stream
