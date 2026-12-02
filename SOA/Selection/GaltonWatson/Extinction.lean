import SOA.Selection.GaltonWatson.KestenStigumLLogL
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

/-!
# Branching on the canonical offspring array

Shifting the array restarts the process at generation one. Splicing two arrays
places the second population after the first separately at each type and generation.

## Main results

* `measurePreserving_gwSplice` and `pgf_zeroGrowthProb_eq` give the branching law for zero growth.
* `eq_extinctProb_of_pgf_fixedPoint` identifies each nontrivial fixed point in the unit cube.
* `ae_iff_perronLimit_pos_survival` and `measureReal_perronLimit_eq_zero` identify the positive
  limit event and its complementary mass under the offspring log moment condition.
* `ae_tendsto_gwZ_proportions_on_survival` gives the limiting type proportions on survival.
* `extinctProb_lt_one_of_supercritical_firstMoment` gives positive survival under first moments.

## References

* K. B. Athreya and P. E. Ney, *Branching Processes* (1972), Chapter V.
* H. Kesten and B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes* (1966).
-/

open Finset Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace SOA.Selection

variable {T : Type*}

/-- Offspring array beginning in the next generation. -/
def gwShift (ω : GWSpc T) : GWSpc T := fun i => ω (i.1 + 1, i.2)

/-- The generation shift preserves the offspring product law. -/
theorem measurePreserving_gwShift (p : T → PMF (T → ℕ)) :
    MeasurePreserving gwShift (gwMeasure p) (gwMeasure p) := by
  refine ⟨by unfold gwShift; fun_prop, ?_⟩
  apply Measure.map_infinitePi_infinitePi_of_inj (f := fun i : GWIdx T => (i.1 + 1, i.2))
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simpa using h

/-- The entire generation-zero array is independent of all subsequent generations. -/
theorem indepFun_gwShift (p : T → PMF (T → ℕ)) :
    IndepFun (fun (ω : GWSpc T) (i : T × ℕ) => ω (0, i)) gwShift (gwMeasure p) := by
  let S : Set (GWIdx T) := {i | i.1 = 0}
  let U : Set (GWIdx T) := {i | 0 < i.1}
  have hSU : Disjoint S U := Set.disjoint_left.mpr fun _ hi hj => (Nat.ne_of_gt hj) hi
  exact ((iIndepFun_gwOffspring p).indepFun_set S U hSU measurable_gwOffspring).comp
    (φ := fun (f : S → T → ℕ) (i : T × ℕ) => f ⟨(0,i), rfl⟩)
    (ψ := fun (f : U → T → ℕ) (i : GWIdx T) => f ⟨(i.1+1, i.2), Nat.succ_pos _⟩)
    (by fun_prop) (by fun_prop)

variable [Fintype T]

/-- Each generation is measurable in the product σ-algebra of the complete offspring array. -/
theorem measurable_gwZ_pi (z : T → ℕ) (n : ℕ) : Measurable (gwZ z n) :=
  (measurable_gwZ z n).mono ((gwFiltration T).le n) le_rfl

/-- Normalized reproductive value is measurable on the canonical offspring array. -/
theorem measurable_perronMartingale_gwZ (z : T → ℕ) (r : ℝ) (v : T → ℝ) (n : ℕ) :
    Measurable (perronMartingale (gwZ z) r v n) :=
  (Measurable.of_discrete (f := fun c : T → ℕ => (∑ t, (c t : ℝ) * v t) / r^n)).comp
    (measurable_gwZ_pi z n)

/-- Restarting after one generation keeps all later populations pointwise. -/
theorem gwZ_succ_gwShift (z : T → ℕ) (m : ℕ) (ω : GWSpc T) :
    gwZ z (m + 1) ω = gwZ (gwZ z 1 ω) m (gwShift ω) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext t
    rw [gwZ_succ, gwZ_succ, ih]
    rfl

/-- After one reproduction, the shifted forest starts from the founding individual’s litter. -/
theorem gwZ_single_succ_gwShift [DecidableEq T] (s : T) (m : ℕ) (ω : GWSpc T) :
    gwZ (Pi.single s 1) (m + 1) ω = gwZ (gwOffspring (0, s, 0) ω) m (gwShift ω) := by
  rw [gwZ_succ_gwShift]
  congr 1
  funext t
  rw [gwZ_succ, sum_eq_single s]
  · simp
  · intro u _ hu
    simp [Pi.single_eq_of_ne hu]
  · simp

/-- Concatenate each row at the current size of the first population. -/
def gwSplice (z : T → ℕ) (a b : GWSpc T) : GWSpc T := fun i =>
  if i.2.2 < gwZ z i.1 a i.2.1 then a i else b (i.1, i.2.1, i.2.2 - gwZ z i.1 a i.2.1)

/-- Pathwise branching additivity for deterministic starting populations. -/
theorem gwZ_gwSplice (z y : T → ℕ) (n : ℕ) (a b : GWSpc T) :
    gwZ (z + y) n (gwSplice z a b) = gwZ z n a + gwZ y n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [Pi.add_apply, gwZ_succ, ih, sum_range_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    congr 1
    · apply sum_congr rfl
      intro k hk
      simp [gwOffspring, gwSplice, mem_range.mp hk]
    · apply sum_congr rfl
      intro k _
      simp [gwOffspring, gwSplice]

/-- Vanishing of the normalized total population. -/
def ZeroGrowth (z : T → ℕ) (r : ℝ) : Set (GWSpc T) :=
  {ω | Tendsto (fun n => (∑ t, (gwZ z n ω t : ℝ)) / r ^ n) atTop (𝓝 0)}

/-- Zero normalized growth is a measurable event on the offspring array. -/
theorem measurableSet_zeroGrowth (z : T → ℕ) (r : ℝ) : MeasurableSet (ZeroGrowth z r) := by
  apply measurableSet_tendsto
  intro n
  exact Measurable.div_const (Finset.measurable_sum _ fun t _ =>
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_pi_apply t).comp (measurable_gwZ_pi z n))) _

private theorem zeroGrowth_abs (z : T → ℕ) (r : ℝ) : ZeroGrowth z r = ZeroGrowth z |r| := by
  ext ω
  change Tendsto _ atTop (𝓝 (0 : ℝ)) ↔ Tendsto _ atTop (𝓝 (0 : ℝ))
  rw [tendsto_zero_iff_abs_tendsto_zero (fun n => (∑ t, (gwZ z n ω t : ℝ))/r^n)]
  have h (n : ℕ) : 0 ≤ ∑ t, (gwZ z n ω t : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [Function.comp_def, abs_div, abs_pow, abs_of_nonneg (h _)]

/-- The splice has zero growth exactly when both component populations do. -/
theorem preimage_zeroGrowth_gwSplice (z y : T → ℕ) (r : ℝ) :
    (fun q : GWSpc T × GWSpc T => gwSplice z q.1 q.2) ⁻¹' ZeroGrowth (z + y) r =
      ZeroGrowth z r ×ˢ ZeroGrowth y r := by
  rw [zeroGrowth_abs (z+y) r, zeroGrowth_abs z r, zeroGrowth_abs y r]
  ext ⟨a,b⟩
  simp only [Set.mem_preimage, ZeroGrowth, Set.mem_ofPred_eq, Set.mem_prod, gwZ_gwSplice,
    Pi.add_apply, Nat.cast_add, sum_add_distrib, add_div]
  constructor
  · intro h
    exact ⟨squeeze_zero (by intro n; positivity) (by intro n; apply le_add_of_nonneg_right; positivity) h,
      squeeze_zero (by intro n; positivity) (by intro n; apply le_add_of_nonneg_left; positivity) h⟩
  · rintro ⟨ha,hb⟩
    simpa using ha.add hb

private def reindexArray (f : T → ℕ → ℕ) (ω : GWSpc T) : GWSpc T :=
  fun i => ω (i.1,i.2.1,f i.2.1 i.2.2)

omit [Fintype T] in
private theorem preserve_reindex (p : T → PMF (T → ℕ)) {f : T → ℕ → ℕ}
    (hf : ∀ t, Function.Injective (f t)) :
    MeasurePreserving (reindexArray f) (gwMeasure p) (gwMeasure p) := by
  refine ⟨by unfold reindexArray; fun_prop, ?_⟩
  apply Measure.map_infinitePi_infinitePi_of_inj (f := fun i : GWIdx T => (i.1,i.2.1,f i.2.1 i.2.2))
  rintro ⟨n,s,k⟩ ⟨m,t,l⟩ h
  obtain ⟨rfl, rfl, he⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  exact congrArg (fun j => (n,s,j)) (hf s he)

private theorem measurable_before {i : GWIdx T} {n : ℕ} (hi : i.1 < n) :
    Measurable[gwFiltration T n] (gwOffspring i) := Measurable.of_comap_le <|
  le_iSup₂ (f := fun (j : GWIdx T) (_ : j.1 < n) =>
    MeasurableSpace.comap (gwOffspring j) inferInstance) i hi

private theorem reindex_adapted (f : T → ℕ → ℕ) (n : ℕ) :
    @Measurable _ _ (gwFiltration T n) (gwFiltration T n) (reindexArray f) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (⨆ (i : GWIdx T) (_ : i.1 < n), MeasurableSpace.comap (gwOffspring i) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff]
  intro i hi
  exact (measurable_before (i := (i.1,i.2.1,f i.2.1 i.2.2)) hi).comap_le

private def splitPair (ω : GWSpc T) : GWSpc T × GWSpc T :=
  (reindexArray (fun _ k => 2*k) ω, reindexArray (fun _ k => 2*k+1) ω)

omit [Fintype T] in
private theorem preserve_splitPair (p : T → PMF (T → ℕ)) :
    MeasurePreserving splitPair (gwMeasure p) ((gwMeasure p).prod (gwMeasure p)) := by
  let S : Set (GWIdx T) := {i | i.2.2 % 2 = 0}
  let U : Set (GWIdx T) := {i | i.2.2 % 2 = 1}
  have hSU : Disjoint S U := Set.disjoint_left.mpr fun _ hi hj =>
    Nat.zero_ne_one (hi.symm.trans hj)
  have h := ((iIndepFun_gwOffspring p).indepFun_set S U hSU measurable_gwOffspring).comp
    (φ := fun (f : S → T → ℕ) (i : GWIdx T) => f ⟨(i.1,i.2.1,2*i.2.2), by dsimp [S]; omega⟩)
    (ψ := fun (f : U → T → ℕ) (i : GWIdx T) => f ⟨(i.1,i.2.1,2*i.2.2+1), by dsimp [U]; omega⟩)
    (by fun_prop) (by fun_prop)
  have ha := preserve_reindex p (f := fun _ k => 2*k) (fun _ _ _ h => by dsimp at h; omega)
  have hb := preserve_reindex p (f := fun _ k => 2*k+1) (fun _ _ _ h => by dsimp at h; omega)
  have hind : IndepFun (fun ω : GWSpc T => (splitPair ω).1) (fun ω => (splitPair ω).2)
      (gwMeasure p) := h
  exact ⟨ha.measurable.prodMk hb.measurable,
    (hind.map_prod_eq_prod_map_map ha.measurable.aemeasurable hb.measurable.aemeasurable).trans
      (congrArg₂ Measure.prod ha.map_eq hb.map_eq)⟩

private def spliceIndex (z : T → ℕ) (s : T) (k : ℕ) : ℕ :=
  if k < z s then 2*k else 2*(k-z s)+1

omit [Fintype T] in
private theorem spliceIndex_injective (z : T → ℕ) (t : T) :
    Function.Injective (spliceIndex z t) := by
  intro a b he
  unfold spliceIndex at he
  split_ifs at he <;> omega

private def spliceArray (z : T → ℕ) (ω : GWSpc T) : GWSpc T := fun i =>
  reindexArray (spliceIndex (gwZ z i.1 (splitPair ω).1)) ω i

private theorem measurable_splice_before (z : T → ℕ) (i : GWIdx T) (N : ℕ) (hi : i.1 < N) :
    Measurable[gwFiltration T N] (fun ω => spliceArray z ω i) := by
  have hz := ((measurable_gwZ z i.1).comp (reindex_adapted (fun _ k => 2*k) i.1)).mono
    ((gwFiltration T).mono hi.le) le_rfl
  let : MeasurableSpace (GWSpc T) := gwFiltration T N
  exact (measurable_from_prod_countable_left (f := fun q : GWSpc T × (T → ℕ) =>
    reindexArray (spliceIndex q.2) q.1 i) (fun a =>
      measurable_before (i := (i.1,i.2.1,spliceIndex a i.2.1 i.2.2)) hi)).comp
    (measurable_id.prodMk hz)

private theorem measurable_splice_pair (z : T → ℕ) :
    Measurable (fun q : GWSpc T × GWSpc T => gwSplice z q.1 q.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hz : Measurable (fun q : GWSpc T × GWSpc T => gwZ z i.1 q.1) := (measurable_gwZ_pi z i.1).comp (measurable_fst (β := GWSpc T))
  apply (measurable_from_prod_countable_left (f := fun a : (GWSpc T × GWSpc T) × (T → ℕ) =>
    if i.2.2 < a.2 i.2.1 then a.1.1 i else a.1.2 (i.1,i.2.1,i.2.2-a.2 i.2.1)) ?_).comp
    (measurable_id.prodMk hz)
  intro a
  by_cases h : i.2.2 < a i.2.1 <;> simp only [h, ite_true, ite_false] <;> fun_prop

private theorem spliceArray_cylinders (p : T → PMF (T → ℕ)) (z : T → ℕ)
    (t : GWIdx T → Set (T → ℕ)) (ht : ∀ i, MeasurableSet (t i)) (N : ℕ)
    (I : Finset (GWIdx T)) (hi : ∀ i ∈ I, i.1 < N) :
    gwMeasure p (spliceArray z ⁻¹' Set.pi I t) = ∏ i ∈ I, (p i.2.1).toMeasure (t i) := by
  classical
  let P := gwMeasure p
  let prob := fun i : GWIdx T => (p i.2.1).toMeasure (t i)
  induction N generalizing I with
  | zero =>
    have hempty : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i h => Nat.not_lt_zero _ (hi i h)
    simp [hempty]
  | succ n ih =>
    let A := I.filter (fun i => i.1 < n)
    let B := I.filter (fun i => ¬ i.1 < n)
    have hB (i) (h : i ∈ B) : i.1 = n := by
      obtain ⟨hi', hn⟩ := mem_filter.mp h
      have := hi i hi'; omega
    let past := spliceArray z ⁻¹' Set.pi A t
    let Z := fun ω : GWSpc T => gwZ z n (splitPair ω).1
    let E := fun a : T → ℕ => past ∩ Z ⁻¹' {a}
    let F := fun a : T → ℕ => reindexArray (spliceIndex a) ⁻¹' Set.pi B t
    have hpre : MeasurableSet[gwFiltration T n] past := by
      have he : past = ⋂ i ∈ A, (fun ω => spliceArray z ω i) ⁻¹' t i := by ext; simp [past]
      rw [he]
      exact A.measurableSet_biInter fun i h =>
        measurable_splice_before z i n (mem_filter.mp h).2 (ht i)
    have hE (a) : MeasurableSet[gwFiltration T n] (E a) :=
      hpre.inter (((measurable_gwZ z n).comp (reindex_adapted (fun _ k => 2*k) n)) (measurableSet_singleton a))
    have hF (a) : MeasurableSet[gwCurrSigma T n] (F a) := by
      have he : F a = ⋂ i ∈ B, (fun ω => reindexArray (spliceIndex a) ω i) ⁻¹' t i := by
        ext; simp [F]
      rw [he]
      refine B.measurableSet_biInter fun ⟨j,s,k⟩ hj => ?_
      obtain rfl : j = n := hB _ hj
      exact measurable_gwCurrSigma_offspring j s (spliceIndex a s k) (ht _)
    have hdis : Pairwise fun a b => Disjoint (E a) (E b) :=
      fun _ _ hab => Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
    have hP (a) : P (F a) = ∏ i ∈ B, prob i := by
      rw [show P (F a) = P (Set.pi B t) from
        (preserve_reindex p (spliceIndex_injective a)).measure_preimage
          (MeasurableSet.pi B.countable_toSet (fun i _ => ht i)).nullMeasurableSet]
      exact Measure.infinitePi_pi _ (fun i _ => ht i)
    have heq : spliceArray z ⁻¹' Set.pi I t = ⋃ a, E a ∩ F a := by
      ext ω
      constructor
      · intro h
        refine Set.mem_iUnion.mpr ⟨Z ω, ⟨fun i hi => h i (mem_filter.mp hi).1, rfl⟩, ?_⟩
        intro i hi
        have := h i (mem_filter.mp hi).1
        simpa only [spliceArray, hB i hi, Z] using this
      · intro h i hi'
        obtain ⟨a, ⟨ha,hz⟩, hb⟩ := Set.mem_iUnion.mp h
        change Z ω = a at hz
        subst a
        by_cases hn : i.1 < n
        · exact ha i (mem_filter.mpr ⟨hi',hn⟩)
        · have hm : i ∈ B := mem_filter.mpr ⟨hi',hn⟩
          simpa only [spliceArray, hB i hm, Z] using hb i hm
    have hu : (⋃ a, E a) = past := by ext ω; simp [E]
    have hI : P past = ∏ i ∈ A, prob i := ih A fun i hi => (mem_filter.mp hi).2
    have hsep (a) : P (E a ∩ F a) = P (E a) * P (F a) :=
      ((indep_iff_forall_indepSet _).mp (indep_gwFiltration_gwCurrSigma p n) _ _
        (hE a) (hF a)).measure_inter_eq_mul
    rw [heq, measure_iUnion (fun a b hab => (hdis hab).mono Set.inter_subset_left
      Set.inter_subset_left) (fun a => ((gwFiltration T).le n _ (hE a)).inter
        (gwCurrSigma_le n _ (hF a)))]
    change ∑' a, P (E a ∩ F a) = _
    simp_rw [hsep, hP]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hdis (fun a => (gwFiltration T).le n _ (hE a)),
      hu, hI]
    exact prod_filter_mul_prod_filter_not I _ prob

/-- Splicing two independent arrays preserves the complete offspring law. -/
theorem measurePreserving_gwSplice (p : T → PMF (T → ℕ)) (z : T → ℕ) :
    MeasurePreserving (fun q : GWSpc T × GWSpc T => gwSplice z q.1 q.2)
      ((gwMeasure p).prod (gwMeasure p)) (gwMeasure p) := by
  classical
  let f := fun q : GWSpc T × GWSpc T => gwSplice z q.1 q.2
  have hcomp : f ∘ splitPair = spliceArray z := by
    funext ω i
    dsimp [f, Function.comp, gwSplice, spliceArray, spliceIndex, reindexArray, splitPair]
    split <;> rfl
  refine ⟨measurable_splice_pair z, ?_⟩
  rw [← (preserve_splitPair p).map_eq, Measure.map_map (measurable_splice_pair z)
    (preserve_splitPair p).measurable, show (fun q : GWSpc T × GWSpc T => gwSplice z q.1 q.2) = f from rfl,
    hcomp]
  apply Measure.eq_infinitePi
  intro I t ht
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i =>
    (measurable_splice_before z i (i.1+1) (Nat.lt_succ_self _)).mono ((gwFiltration T).le _) le_rfl)
    (MeasurableSet.pi I.countable_toSet (fun i _ => ht i))]
  exact spliceArray_cylinders p z t ht (I.sup Prod.fst + 1) I fun i hi =>
    Nat.lt_succ_of_le (le_sup (f := Prod.fst) hi)

private theorem zeroGrowth_zero (r : ℝ) : ZeroGrowth (0 : T → ℕ) r = Set.univ := by
  have hz (n : ℕ) (ω : GWSpc T) : gwZ 0 n ω = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact gwZ_eq_zero_mono _ ih
  ext ω
  simp [ZeroGrowth, hz]

/-- Zero-growth probabilities multiply when initial populations are added. -/
theorem measureReal_zeroGrowth_add (p : T → PMF (T → ℕ)) (z y : T → ℕ) (r : ℝ) :
    (gwMeasure p).real (ZeroGrowth (z+y) r) =
      (gwMeasure p).real (ZeroGrowth z r) * (gwMeasure p).real (ZeroGrowth y r) := by
  have h := (measurePreserving_gwSplice p z).measure_preimage
    (measurableSet_zeroGrowth (z+y) r).nullMeasurableSet
  rw [preimage_zeroGrowth_gwSplice z y r] at h
  exact (congrArg ENNReal.toReal h).symm.trans (measureReal_prod_prod _ _)

/-- The probability of zero growth from one individual of each possible initial type. -/
noncomputable def zeroGrowthProb [DecidableEq T] (p : T → PMF (T → ℕ)) (r : ℝ) (s : T) : ℝ :=
  (gwMeasure p).real (ZeroGrowth (Pi.single s 1) r)

/-- The single-seed zero-growth probabilities belong to the unit cube. -/
theorem zeroGrowthProb_mem_unitCube [DecidableEq T] (p : T → PMF (T → ℕ)) (r : ℝ) :
    zeroGrowthProb p r ∈ UnitCube T :=
  ⟨fun _ => measureReal_nonneg, fun s => by simp [zeroGrowthProb]⟩

/-- The branching product for an arbitrary finite initial population. -/
theorem measureReal_zeroGrowth [DecidableEq T] (p : T → PMF (T → ℕ)) (z : T → ℕ)
    (r : ℝ) : (gwMeasure p).real (ZeroGrowth z r) =
      ∏ s, zeroGrowthProb p r s ^ z s := by
  let g := fun y : T → ℕ => (gwMeasure p).real (ZeroGrowth y r)
  have hg : g 0 = 1 := by simp [g, zeroGrowth_zero]
  have hadd (a b) : g (a+b) = g a * g b := measureReal_zeroGrowth_add p a b r
  have hsingle (s : T) (k : ℕ) : g (Pi.single s k) = zeroGrowthProb p r s ^ k := by
    induction k with
    | zero => simpa using hg
    | succ k ih => rw [show Pi.single s (k+1) = (Pi.single s k : T → ℕ) + Pi.single s 1 by
                        ext t; by_cases he : t = s <;> simp [he],
                      hadd, ih, pow_succ]; rfl
  have hsum (I : Finset T) : g (∑ s ∈ I, Pi.single s (z s)) = ∏ s ∈ I, zeroGrowthProb p r s ^ z s := by
    induction I using Finset.induction_on with
    | empty => simpa using hg
    | insert i I hi ih => rw [sum_insert hi, prod_insert hi, hadd, hsingle, ih]
  simpa only [Finset.univ_sum_single] using hsum univ

/-- A single seed has zero growth exactly when its offspring do in the shifted forest. -/
theorem zeroGrowth_iff_shift [DecidableEq T] (s : T) {r : ℝ} (hr : 0 < r) (ω : GWSpc T) :
    ω ∈ ZeroGrowth (Pi.single s 1) r ↔ gwShift ω ∈ ZeroGrowth (gwOffspring (0,s,0) ω) r := by
  unfold ZeroGrowth
  simp only [Set.mem_ofPred_eq]
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [gwZ_single_succ_gwShift, pow_succ, ← div_div]
  constructor
  · intro h
    simpa [hr.ne'] using h.mul_const r
  · intro h
    simpa using h.div_const r

/-- First-generation disintegration makes the vector of zero-growth probabilities a PGF fixed point. -/
theorem pgf_zeroGrowthProb_eq [DecidableEq T] (p : T → PMF (T → ℕ)) {r : ℝ} (hr : 0 < r) :
    (fun s => pgf p s (zeroGrowthProb p r)) = zeroGrowthProb p r := by
  funext s
  let P := gwMeasure p
  let X := gwOffspring (0,s,0)
  let E : Set ((T → ℕ) × GWSpc T) := {a | a.2 ∈ ZeroGrowth a.1 r}
  have hE : MeasurableSet E := by
    have he : E = ⋃ z : T → ℕ, {z} ×ˢ ZeroGrowth z r := by ext ⟨a,b⟩; simp [E]
    rw [he]; exact .iUnion fun z => (measurableSet_singleton z).prod (measurableSet_zeroGrowth z r)
  have hi : IndepFun X gwShift P := (indepFun_gwShift p).comp
    (φ := fun (f : T × ℕ → T → ℕ) => f (s,0)) (ψ := (id : GWSpc T → GWSpc T)) (measurable_pi_apply (s,0)) measurable_id
  have hMP : MeasurePreserving (fun ω => (X ω, gwShift ω)) P ((p s).toMeasure.prod P) := by
    have hX := measurable_gwOffspring (0,s,0)
    have hS := measurePreserving_gwShift p
    exact ⟨hX.prodMk hS.measurable, (hi.map_prod_eq_prod_map_map hX.aemeasurable
      hS.measurable.aemeasurable).trans (congrArg₂ Measure.prod (hasLaw_gwOffspring p 0 s 0).map_eq hS.map_eq)⟩
  have he : (fun ω => (X ω,gwShift ω)) ⁻¹' E = ZeroGrowth (Pi.single s 1) r :=
    Set.ext fun ω => (zeroGrowth_iff_shift s hr ω).symm
  have hm := hMP.measure_preimage hE.nullMeasurableSet
  rw [he, Measure.prod_apply hE] at hm
  change P (ZeroGrowth (Pi.single s 1) r) = ∫⁻ z, P (ZeroGrowth z r) ∂(p s).toMeasure at hm
  rw [pgf_eq_integral p s (zeroGrowthProb_mem_unitCube p r)]
  simp_rw [← measureReal_zeroGrowth p _ r]
  exact (integral_toReal Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun z => measure_lt_top P (ZeroGrowth z r))).trans (congrArg ENNReal.toReal hm.symm)

/-- The pathwise zero-growth event represents the zero set of the martingale limit
under first moments. Positive reproductive values make the two normalizations equivalent. -/
theorem perronLimit_zero_ae_eq_zeroGrowth {p : T → PMF (T → ℕ)}
    (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w)
    (z : T → ℕ) :
    {ω | perronLimit (gwZ z) (gwFiltration T) (gwMeasure p) r v ω = 0} =ᵐ[gwMeasure p]
      ZeroGrowth z r := by
  classical
  filter_upwards [(canonical_multitypeGW hp z).ae_tendsto_perronMartingale htr] with ω hω
  let f := fun n t => (gwZ z n ω t : ℝ) / r ^ n
  have hf (n t) : 0 ≤ f n t := div_nonneg (Nat.cast_nonneg _) (pow_nonneg htr.pos.le _)
  have hW (n) : perronMartingale (gwZ z) r v n ω = ∑ t, f n t * v t := by
    simp [f, perronMartingale, sum_div, div_mul_eq_mul_div]
  have hS (n) : (∑ t, (gwZ z n ω t : ℝ)) / r ^ n = ∑ t, f n t := sum_div ..
  change _ = 0 ↔ Tendsto _ _ _
  simp_rw [hS]
  constructor
  · intro h
    rw [h] at hω
    have ht (t) : Tendsto (fun n => f n t * v t) atTop (𝓝 0) :=
      squeeze_zero (fun n => mul_nonneg (hf n t) (htr.right_pos t).le) (fun n => by
        rw [hW]; exact single_le_sum (fun i _ => mul_nonneg (hf n i) (htr.right_pos i).le) (mem_univ t)) hω
    have hft (t) : Tendsto (fun n => f n t) atTop (𝓝 0) := by
      simpa [(htr.right_pos t).ne'] using (ht t).div_const (v t)
    simpa using tendsto_finsetSum univ (fun t _ => hft t)
  · intro h
    have ht (t) : Tendsto (fun n => f n t) atTop (𝓝 0) := squeeze_zero (fun n => hf n t)
      (fun n => single_le_sum (fun i _ => hf n i) (mem_univ t)) h
    apply tendsto_nhds_unique hω
    simpa [hW] using tendsto_finsetSum univ (fun t _ => (ht t).mul_const (v t))

/-- A product of numbers in the unit interval is bounded by each of its factors. -/
theorem prod_le_factor {ι : Type*} {I : Finset ι} {f : ι → ℝ}
    (h₀ : ∀ i ∈ I, 0 ≤ f i) (h₁ : ∀ i ∈ I, f i ≤ 1) {j : ι} (hj : j ∈ I) :
    ∏ i ∈ I, f i ≤ f j := by
  classical
  simpa using prod_mono_of_subset_of_le_one₀ (singleton_subset_iff.mpr hj) h₀
    (fun i _ => le_rfl (a := f i)) (fun i hi _ => h₁ i hi)

private def populationMonomial (x : T → ℝ) (z : T → ℕ) := ∏ t, x t ^ z t

private theorem integrable_monomial (p : T → PMF (T → ℕ)) (s : T) [DecidableEq T]
    (k : ℕ) {x : T → ℝ} (hx : x ∈ UnitCube T) :
    Integrable (fun ω => populationMonomial x (gwZ (Pi.single s 1) k ω)) (gwMeasure p) :=
  (integrable_const (1 : ℝ)).mono'
    ((Measurable.of_discrete : Measurable (populationMonomial x)).comp
      (measurable_gwZ_pi _ k)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      have hb := prod_pow_mem_Icc hx (gwZ (Pi.single s 1) k ω)
      change ‖∏ t, x t ^ gwZ (Pi.single s 1) k ω t‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2)

private theorem fixed_monomial_integral [DecidableEq T] (p : T → PMF (T → ℕ)) (s : T) (k : ℕ)
    {x : T → ℝ} (hx : x ∈ UnitCube T) (hfix : (fun t => pgf p t x) = x) :
    ∫ ω, populationMonomial x (gwZ (Pi.single s 1) k ω) ∂(gwMeasure p) = x s := by
  rw [show (fun ω => populationMonomial x (gwZ (Pi.single s 1) k ω)) =
    (fun ω => ∏ t, x t ^ gwZ (Pi.single s 1) k ω t) from rfl, integral_prod_pow_gwZ p _ _ hx,
    (show Function.IsFixedPt (fun y t => pgf p t y) x from hfix).iterate k]
  rw [prod_eq_single s] <;> simp +contextual [Pi.single_eq_of_ne]

private theorem fixed_lt_one [DecidableEq T] {p : T → PMF (T → ℕ)} (hp : HasFirstMoment p)
    (hM : (offspringMean p).IsPrimitive) {x : T → ℝ} (hx : x ∈ UnitCube T)
    (hfix : (fun t => pgf p t x) = x) (hne : x ≠ 1) (s : T) : x s < 1 := by
  by_contra! hs
  have he := (hx.2 s).antisymm hs
  obtain ⟨u, hu⟩ : ∃ u, x u < 1 := by
    by_contra! hall; exact hne (funext fun u => (hx.2 u).antisymm (hall u))
  obtain ⟨k, _, hk⟩ := hM.exists_pos_pow
  let z : T → ℕ := Pi.single s 1
  let Z := gwZ z k
  have hval : (fun ω => populationMonomial x (Z ω)) =ᵐ[gwMeasure p] fun _ => 1 :=
    (integral_eq_iff_of_ae_le (integrable_monomial p s k hx) (integrable_const _)
      (ae_of_all _ fun ω => (prod_pow_mem_Icc hx (Z ω)).2)).mp
      (by simpa using (fixed_monomial_integral p s k hx hfix).trans he)
  have hzero : (fun ω => (Z ω u : ℝ)) =ᵐ[gwMeasure p] 0 := by
    filter_upwards [hval] with ω hω
    have hle := prod_le_factor (I := univ) (f := fun i => x i ^ Z ω i)
      (fun i _ => pow_nonneg (hx.1 i) _) (fun i _ => pow_le_one₀ (hx.1 i) (hx.2 i)) (mem_univ u)
    change (∏ i, x i ^ Z ω i) = 1 at hω
    rw [hω] at hle
    by_cases h : Z ω u = 0
    · simp [h]
    · exact False.elim ((pow_lt_one₀ (hx.1 u) hu h).not_ge hle)
  have hmean := congrFun ((canonical_multitypeGW hp z).integral_Z_eq_vecMul k) u
  change ∫ ω, (Z ω u : ℝ) ∂(gwMeasure p) = _ at hmean
  rw [integral_congr_ae hzero] at hmean
  have hz : (fun t => (z t : ℝ)) = Pi.single s 1 := by ext t; by_cases h : t=s <;> simp [z,h]
  simp only [gwZ_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmean
  rw [hz, single_vecMul] at hmean
  simpa using (hk s u).ne' (by simpa using hmean.symm)

/-- On a segment from `x` to the all-ones vector, a product lies below the
chord joining its endpoint values, strictly so for two or more factors. -/
private theorem product_chord {ι : Type*} (I : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hx' : ∀ i, x i < 1) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let f := fun y : ℝ => a + (1-a)*y
    (∏ i ∈ I, f (x i)) ≤ f (∏ i ∈ I, x i) ∧
      (2 ≤ I.card → (∏ i ∈ I, f (x i)) < f (∏ i ∈ I, x i)) := by
  classical
  let f := fun y : ℝ => a+(1-a)*y
  change (∏ i ∈ I, f (x i)) ≤ _ ∧ _
  induction I using Finset.induction_on with
  | empty => simp [f]
  | insert j S hj ih =>
    simp only [prod_insert hj, card_insert_of_notMem hj]
    have hprod : (∏ i ∈ S, x i) ≤ 1 := prod_le_one₀ (fun i _ => hx i) (fun i _ => (hx' i).le)
    have hf : 0 ≤ f (x j) := add_nonneg ha.le (mul_nonneg (sub_nonneg.mpr ha'.le) (hx j))
    have hle := mul_le_mul_of_nonneg_left ih.1 hf
    have hid : f (x j * ∏ i ∈ S, x i) - f (x j) * f (∏ i ∈ S, x i) =
        a*(1-a)*(1-x j)*(1-∏ i ∈ S, x i) := by dsimp [f]; ring
    refine ⟨hle.trans (sub_nonneg.mp (hid ▸ mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha'.le)) (sub_nonneg.mpr (hx' j).le)) (sub_nonneg.mpr hprod))), fun hcard => hle.trans_lt ?_⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have hlt := (prod_le_factor (fun i _ => hx i) (fun i _ => (hx' i).le) hi).trans_lt (hx' i)
    exact sub_pos.mp (hid ▸ mul_pos (mul_pos (mul_pos ha (sub_pos.mpr ha'))
      (sub_pos.mpr (hx' j))) (sub_pos.mpr hlt))

private theorem monomial_chord (z : T → ℕ) {x y : T → ℝ} (hx : x ∈ UnitCube T)
    (hx' : ∀ t, x t < 1) (hy : y ∈ UnitCube T) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hle : ∀ t, y t ≤ a+(1-a)*x t) :
    populationMonomial y z ≤ a+(1-a)*populationMonomial x z ∧
      (2 ≤ ∑ t, z t → populationMonomial y z < a+(1-a)*populationMonomial x z) := by
  let J := Σ t : T, Fin (z t)
  have h := product_chord (univ : Finset J) (fun i => x i.1) (fun i => hx.1 i.1)
    (fun i => hx' i.1) ha ha'
  have h' := prod_le_prod₀ (s := (univ : Finset J)) (fun i _ => hy.1 i.1) (fun i _ => hle i.1)
  simp only [J, Fintype.prod_sigma, prod_const, card_univ, Fintype.card_fin, Fintype.card_sigma] at h h'
  exact ⟨h'.trans h.1, fun hcard => h'.trans_lt (h.2 hcard)⟩

/-- A nontrivial generating-function fixed point equals the extinction vector
for a primitive supercritical mean with finite first moments. -/
theorem eq_extinctProb_of_pgf_fixedPoint [DecidableEq T] [Nonempty T] {p : T → PMF (T → ℕ)}
    (hp : HasFirstMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    {y : T → ℝ} (hy : y ∈ UnitCube T) (hfix : (fun t => pgf p t y) = y) (hne : y ≠ 1) :
    y = extinctProb p := by
  let x := extinctProb p
  have hx := extinctProb_mem_unitCube p
  have hxy : x ≤ y := extinctProb_le_of_fixedPoint p hy (fun t => (congrFun hfix t).le)
  have hy' := fixed_lt_one hp hM hy hfix hne
  have hx' (t) : x t < 1 := (hxy t).trans_lt (hy' t)
  by_contra hdiff
  obtain ⟨u, hu⟩ : ∃ u, x u < y u := by
    by_contra! h; exact hdiff (le_antisymm h hxy)
  let ratio := fun t => (y t-x t)/(1-x t)
  obtain ⟨s, _, hmax⟩ := univ.exists_max_image ratio univ_nonempty
  let a := ratio s
  have ha : 0 < a := (div_pos (sub_pos.mpr hu) (sub_pos.mpr (hx' u))).trans_le (hmax u (mem_univ _))
  have ha' : a < 1 := (div_lt_one (sub_pos.mpr (hx' s))).mpr (by linarith [hy' s])
  have hle (t) : y t ≤ a+(1-a)*x t := by
    have := (div_le_iff₀ (sub_pos.mpr (hx' t))).mp (hmax t (mem_univ _))
    linarith
  have heq : y s = a+(1-a)*x s := by
    have := div_mul_cancel₀ (y s-x s) (sub_ne_zero.mpr (hx' s).ne')
    change y s = ratio s + (1-ratio s)*x s
    dsimp [ratio] at *; linarith
  let z : T → ℕ := Pi.single s 1
  let B := ∑ t, v t
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/v s) hr
  let Z := gwZ z k
  let f := fun ω => populationMonomial x (Z ω)
  let g := fun ω => populationMonomial y (Z ω)
  have hf : Integrable f (gwMeasure p) := integrable_monomial p s k hx
  have hg : Integrable g (gwMeasure p) := integrable_monomial p s k hy
  have hch (ω) := monomial_chord (Z ω) hx hx' hy ha ha' hle
  have hsame : g =ᵐ[gwMeasure p] fun ω => a + (1-a)*f ω :=
    (integral_eq_iff_of_ae_le hg ((integrable_const a).add (hf.const_mul (1-a)))
      (ae_of_all _ fun ω => (hch ω).1)).mp (by
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) (hf.const_mul _), integral_const_mul,
          show ∫ ω, f ω ∂(gwMeasure p) = x s from fixed_monomial_integral p s k hx (pgf_extinctProb_eq p),
          show ∫ ω, g ω ∂(gwMeasure p) = y s from fixed_monomial_integral p s k hy hfix]
        simpa using heq)
  have hbound : perronMartingale (gwZ z) r v k ≤ᵐ[gwMeasure p] fun _ => B/r^k := by
    filter_upwards [hsame] with ω he
    have hsize : (∑ t, Z ω t) ≤ 1 := by
      by_contra! h; exact ((hch ω).2 h).ne he
    apply div_le_div_of_nonneg_right _ (pow_nonneg htr.pos.le _)
    apply sum_le_sum
    intro t _
    have hcount := (single_le_sum (fun i _ => Nat.zero_le (Z ω i)) (mem_univ t)).trans hsize
    exact mul_le_of_le_one_left (htr.right_pos t).le (by exact_mod_cast hcount)
  have hgw := canonical_multitypeGW hp z
  have hb := integral_mono_ae (hgw.integrable_perronMartingale r v k) (integrable_const _) hbound
  rw [hgw.integral_perronMartingale_eq htr k] at hb
  have hstart : perronMartingale (gwZ z) r v 0 = fun _ => v s := by
    ext ω
    simp [perronMartingale, z, Pi.single_apply, ite_mul]
  rw [hstart] at hb
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
  have h₁ := (le_div_iff₀ (pow_pos htr.pos k)).mp hb
  have h₂ := (div_lt_iff₀ (htr.right_pos s)).mp hk
  linarith

private theorem measurableSet_extinction (z : T → ℕ) :
    MeasurableSet {ω | ∃ n, gwZ z n ω = 0} := by
  rw [show {ω | ∃ n, gwZ z n ω = 0} = ⋃ n, {ω | gwZ z n ω = 0} by ext; simp]
  exact .iUnion fun n => measurable_gwZ_pi z n (measurableSet_singleton 0)

/-- The probability of eventual extinction from a deterministic population. -/
theorem measureReal_eventual_extinction (p : T → PMF (T → ℕ)) (z : T → ℕ) :
    (gwMeasure p).real {ω | ∃ n, gwZ z n ω = 0} = ∏ t, extinctProb p t ^ z t := by
  classical
  let E := fun n => {ω | gwZ z n ω = 0}
  have hm : Monotone E := monotone_nat_of_le_succ fun _ _ h => gwZ_eq_zero_mono z h
  have h := (ENNReal.tendsto_toReal (measure_ne_top (gwMeasure p) (⋃ n, E n))).comp
    (tendsto_measure_iUnion_atTop (μ := gwMeasure p) hm)
  change Tendsto (fun n => (gwMeasure p).real (E n)) atTop (𝓝 _) at h
  simp only [E, gwMeasure_gwZ_eq_zero] at h
  have he : {ω | ∃ n, gwZ z n ω = 0} = ⋃ n, E n := by ext; simp [E]
  rw [he]
  exact tendsto_nhds_unique h (tendsto_finsetProd univ fun t _ =>
    ((tendsto_pi_nhds.mp (tendsto_extinctSeq p)) t).pow _)

private theorem perronLimit_zero_ae_eq_extinction [DecidableEq T] [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z : T → ℕ) :
    {ω | perronLimit (gwZ z) (gwFiltration T) (gwMeasure p) r v ω = 0} =ᵐ[gwMeasure p]
      {ω | ∃ n, gwZ z n ω = 0} := by
  let P := gwMeasure p
  have hn : zeroGrowthProb p r ≠ 1 := by
    intro heq
    let s : T := Classical.arbitrary T
    let y : T → ℕ := Pi.single s 1
    have hy : y ≠ 0 := fun h => by simpa [y] using congrFun h s
    have hpos := measureReal_perronLimit_pos_llogL hL htr hr hy
    let W := perronLimit (gwZ y) (gwFiltration T) P r v
    have he := perronLimit_zero_ae_eq_zeroGrowth hL.1 htr y
    have hmono : P.real {ω | 0 < W ω} ≤ P.real (ZeroGrowth y r)ᶜ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
      filter_upwards [he] with ω hω hpos hzero
      exact hpos.ne' ((hω.mpr hzero) : W ω = 0)))
    rw [measureReal_compl (measurableSet_zeroGrowth y r), probReal_univ,
      show P.real (ZeroGrowth y r) = 1 from congrFun heq s] at hmono
    exact hpos.not_ge (by simpa [W, P] using hmono)
  have hfix := eq_extinctProb_of_pgf_fixedPoint hL.1 hM htr hr
    (zeroGrowthProb_mem_unitCube p r) (pgf_zeroGrowthProb_eq p htr.pos) hn
  let E := {ω | ∃ n, gwZ z n ω = 0}
  let G := ZeroGrowth z r
  have hEG : E ⊆ G := by
    rintro ω ⟨n, hn⟩
    apply Tendsto.congr' (f₁ := fun _ => (0 : ℝ)) _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [(canonical_multitypeGW hL.1 z).zero_absorbing_le hk hn]
  have hprob : P.real G = ∏ t, extinctProb p t ^ z t := by
    rw [show P.real G = _ from measureReal_zeroGrowth p z r, hfix]
  have hnull : P (G \ E) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [measureReal_sdiff hEG (measurableSet_extinction z), hprob, show P.real E = _ from
      measureReal_eventual_extinction p z, sub_self]
  have hae : G =ᵐ[P] E := ae_eq_set.mpr ⟨hnull, by simp [Set.sdiff_eq_empty.mpr hEG]⟩
  exact (perronLimit_zero_ae_eq_zeroGrowth hL.1 htr z).trans hae

/-- The zero-limit mass is the product of the single-seed extinction probabilities. -/
theorem measureReal_perronLimit_eq_zero [DecidableEq T] [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z : T → ℕ) :
    (gwMeasure p).real {ω | perronLimit (gwZ z) (gwFiltration T) (gwMeasure p) r v ω = 0} =
      ∏ t, extinctProb p t ^ z t :=
  (measureReal_congr (perronLimit_zero_ae_eq_extinction hL hM htr hr z)).trans
    (measureReal_eventual_extinction p z)

/-- Positivity of the Perron limit agrees almost surely with survival under
the `L log L` moment condition. -/
theorem ae_iff_perronLimit_pos_survival [DecidableEq T] [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p), 0 < perronLimit (gwZ z) (gwFiltration T) (gwMeasure p) r v ω ↔
      ∀ n, gwZ z n ω ≠ 0 := by
  filter_upwards [perronLimit_zero_ae_eq_extinction hL hM htr hr z,
    (canonical_multitypeGW hL.1 z).ae_nonneg_perronLimit htr] with ω hω hw₀
  change (_ = 0 ↔ ∃ n, gwZ z n ω = 0) at hω
  constructor
  · intro hp n hn
    exact hp.ne' (hω.mpr ⟨n,hn⟩)
  · intro hs
    exact lt_of_le_of_ne hw₀ (fun he => (hω.mp he.symm).elim fun n hn => hs n hn)

/-- Type proportions converge along almost every surviving path. -/
theorem ae_tendsto_gwZ_proportions_on_survival [DecidableEq T] [Nonempty T] {p : T → PMF (T → ℕ)}
    (hL : HasLLogLMoment p) (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (z : T → ℕ) :
    ∀ᵐ ω ∂(gwMeasure p), (∀ n, gwZ z n ω ≠ 0) → ∀ t,
      Tendsto (fun n => (gwZ z n ω t : ℝ) / ∑ s, (gwZ z n ω s : ℝ)) atTop (𝓝 (w t / ∑ s, w s)) := by
  filter_upwards [ae_iff_perronLimit_pos_survival hL hM htr hr z,
    ae_tendsto_gwZ_proportions_llogL hL hM htr hr z] with ω he hp hs
  exact hp (he.mpr hs)

private theorem tendsto_exp_defect (x : ℝ) :
    Tendsto (fun h : ℝ => (1-Real.exp (-(h*x)))/h) (𝓝[≠] 0) (𝓝 x) := by
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const x).neg.exp).const_sub 1
  simpa [slope_fun_def_field, id] using hd.tendsto_slope

private theorem exp_defect_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    0 ≤ (1-Real.exp (-(h*x)))/h ∧ (1-Real.exp (-(h*x)))/h ≤ x := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le hx)))) hh.le
  · apply (div_le_iff₀ hh).mpr
    linarith [Real.add_one_le_exp (-(h*x))]

/-- Finite first moments suffice for strictly positive survival from every
type. Small exponential perturbations of one give a strict PGF supersolution. -/
theorem extinctProb_lt_one_of_supercritical_firstMoment {p : T → PMF (T → ℕ)}
    (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (s : T) :
    extinctProb p s < 1 := by
  let h := fun n : ℕ => 1/((n : ℝ)+1)
  have hh (n) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => (hh n).ne'⟩
  let V := fun c : T → ℕ => ∑ t, (c t : ℝ)*v t
  have hV (c) : 0 ≤ V c := sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (htr.right_pos t).le
  let x := fun n t => Real.exp (-(h n*v t))
  have hx (n) : x n ∈ UnitCube T := ⟨fun t => Real.exp_nonneg _, fun t =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hh n).le (htr.right_pos t).le))⟩
  have hmono (t) : ∀ᶠ n in atTop, pgf p t (x n) ≤ x n t := by
    have hI : Integrable V (p t).toMeasure := integrable_finsetSum _ (fun u _ => (hp t u).mul_const _)
    have hmean : ∫ c, V c ∂(p t).toMeasure = r*v t := by
      rw [show V = (fun c : T → ℕ => ∑ u, (c u : ℝ)*v u) from rfl,
        integral_finsetSum _ (fun u _ => (hp t u).mul_const _)]
      simp_rw [integral_mul_const]
      exact congrFun htr.mulVec_eq t
    have he (n) (c) : (∏ u, x n u ^ c u) = Real.exp (-(h n*V c)) := by
      simp only [x, ← Real.exp_nat_mul, ← Real.exp_sum, V, mul_sum, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun u _ => by ring
    have hconv : Tendsto (fun n => ∫ c, (1-Real.exp (-(h n*V c)))/h n ∂(p t).toMeasure)
        atTop (𝓝 (r*v t)) := by
      rw [← hmean]
      apply tendsto_integral_of_dominated_convergence V (fun _ => Measurable.of_discrete.aestronglyMeasurable) hI
      · intro n
        exact ae_of_all _ fun c => by
          have hb := exp_defect_bounds (hh n) (hV c)
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2
      · exact ae_of_all _ fun c => (tendsto_exp_defect _).comp hlim
    have hgt := ((tendsto_exp_defect (v t)).comp hlim).eventually_lt hconv
      (lt_mul_left (htr.right_pos t) hr)
    filter_upwards [hgt] with n hn
    have hInt : Integrable (fun c => Real.exp (-(h n*V c))) (p t).toMeasure :=
      (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hh n).le (hV c))))
    change (1-x n t)/h n < _ at hn
    rw [integral_div, integral_sub (integrable_const _) hInt] at hn
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hn
    rw [pgf_eq_integral p t (hx n)]
    simp_rw [he]
    linarith [(div_lt_div_iff_of_pos_right (hh n)).mp hn]
  obtain ⟨n, hn⟩ := (eventually_all.mpr hmono).exists
  exact (extinctProb_le_of_fixedPoint p (hx n) hn s).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (hh n) (htr.right_pos s))))

end SOA.Selection
