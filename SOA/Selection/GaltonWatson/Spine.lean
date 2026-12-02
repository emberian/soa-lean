import SOA.Selection.GaltonWatson.Extinction

set_option autoImplicit false

/-!
# A reproductive-value-biased spine

A spine step chooses an offspring vector and the type of the distinguished
child jointly. Finite-horizon size bias and the exponential bound on the
probability of avoiding large marked litters give the necessity direction
of the multitype Kesten–Stigum theorem.

## Main results

* `lintegral_spineZ_history` identifies the law of a marked history by terminal size bias.
* `spineMeasure_exists_perronMartingale_gt` proves almost-sure unboundedness under the
  marked law when the log moment diverges.
* `perronLimit_ae_eq_zero_of_not_hasLLogLMoment` transfers that divergence back to the
  ordinary forest. `kesten_stigum_multitype_iff` gives the four equivalent criteria.
* `GaltonWatsonExample.not_llogL_collapse_witness` exhibits survival with a zero Perron limit.

## References

* R. Lyons, R. Pemantle and Y. Peres, *Conceptual proofs of L log L criteria for mean
  behavior of branching processes* (1995).
* T. G. Kurtz, R. Lyons, R. Pemantle and Y. Peres, *A conceptual proof of the
  Kesten–Stigum theorem for multi-type branching processes* (1997).
-/

open Finset Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

namespace SOA.Selection

variable {T : Type*} [Fintype T]

private theorem seedWeight_pos {z : T → ℕ} {v : T → ℝ} (hz : z ≠ 0) (hv : ∀ t, 0 < v t) :
    0 < ∑ t, (z t : ℝ) * v t := by
  obtain ⟨t, ht⟩ : ∃ t, z t ≠ 0 := by
    by_contra! h; exact hz (funext h)
  exact sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hv i).le)
    ⟨t, mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ht) (hv t)⟩

/-- The founding spine individual is chosen proportionally to reproductive value. -/
noncomputable def initSpinePMF (z : T → ℕ) (v : T → ℝ) (hz : z ≠ 0) (hv : ∀ t, 0 < v t) :
    PMF T :=
  PMF.ofFintype (fun t => ENNReal.ofReal ((z t : ℝ) * v t / ∑ u, (z u : ℝ) * v u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv t).le) (seedWeight_pos hz hv).le), ← sum_div,
      div_self (seedWeight_pos hz hv).ne', ENNReal.ofReal_one])

private noncomputable def spineMass (p : T → PMF (T → ℕ)) (r : ℝ) (v : T → ℝ) (s : T)
    (a : (T → ℕ) × T) : ℝ≥0∞ :=
  p s a.1 * ENNReal.ofReal ((a.1 a.2 : ℝ) * v a.2 / (r * v s))

private theorem tsum_spineMass (p : T → PMF (T → ℕ)) (hp : HasFirstMoment p)
    {r : ℝ} {v : T → ℝ} (hr : 0 < r) (hv : ∀ t, 0 < v t) (s u : T) :
    ∑' c, spineMass p r v s (c,u) = ENNReal.ofReal (doob (offspringMean p) r v s u) := by
  let f := fun c : T → ℕ => (c u : ℝ) * v u / (r * v s)
  have hI : Integrable f (p s).toMeasure := ((hp s u).mul_const _).div_const _
  have h : ∫ c, f c ∂(p s).toMeasure = doob (offspringMean p) r v s u := by
    simp [f, integral_div, integral_mul_const, doob, offspringMean]
  rw [← h, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun c => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv u).le) (mul_pos hr (hv s)).le)),
    lintegral_countable']
  simp [spineMass, f, mul_comm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Joint law of the offspring vector and type of the next spine individual. -/
noncomputable def spineStepPMF (p : T → PMF (T → ℕ)) (r : ℝ) (v : T → ℝ)
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) (s : T) : PMF ((T → ℕ) × T) :=
  ⟨spineMass p r v s, CompleteLattice.summable.hasSum_iff.mpr (by
    classical
    have hrow := mem_rowStochastic_iff_sum.mp
      (doob_mem_rowStochastic (offspringMean_nonneg p) hr hv he)
    rw [tsum_prod', tsum_comm]
    simp only [tsum_spineMass p hp hr hv, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hrow.1 s u), hrow.2 s, ENNReal.ofReal_one])⟩

/-- The marked child's marginal is the Doob transform of the offspring mean. -/
theorem spineStepPMF_map_snd (p : T → PMF (T → ℕ)) (r : ℝ) (v : T → ℝ)
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) (s u : T) :
    ((spineStepPMF p r v hp hr hv he s).map Prod.snd) u =
      ENNReal.ofReal (doob (offspringMean p) r v s u) := by
  classical
  rw [PMF.map_apply, tsum_prod']
  simp only [tsum_fintype, sum_ite_eq, mem_univ, ite_true]
  exact tsum_spineMass p hp hr hv s u

/-- A marked child necessarily exists in the sampled litter. -/
theorem spineStepPMF_child_pos (p : T → PMF (T → ℕ)) {r : ℝ} {v : T → ℝ}
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) (s u : T) (c : T → ℕ)
    (h : spineStepPMF p r v hp hr hv he s (c,u) ≠ 0) : 0 < c u := by
  by_contra! hzero
  apply h
  change spineMass p r v s (c,u) = 0
  simp [spineMass, Nat.le_zero.mp hzero]

/-- Initial marked type, marked reproduction at each generation and type,
and an independent ordinary offspring array. -/
abbrev SpineSpc (T : Type*) := T × (ℕ → T → (T → ℕ) × T) × GWSpc T

/-- Successive types of the distinguished individual. -/
def spineType : ℕ → SpineSpc T → T
  | 0, ω => ω.1
  | n+1, ω => (ω.2.1 n (spineType n ω)).2

variable [DecidableEq T]

/-- Total population under the marked law. All unmarked parents use the ordinary array. -/
def spineZ (z : T → ℕ) : ℕ → SpineSpc T → T → ℕ
  | 0, _ => z
  | n+1, ω => fun t =>
    (∑ s, ∑ k ∈ range ((spineZ z n ω s - (Pi.single (spineType n ω) 1 : T → ℕ) s)),
      gwOffspring (n,s,k) ω.2.2 t) + (ω.2.1 n (spineType n ω)).1 t

/-- The population remaining when the distinguished individual is removed. -/
def nonSpineZ (z : T → ℕ) (n : ℕ) (ω : SpineSpc T) : T → ℕ :=
  spineZ z n ω - Pi.single (spineType n ω) 1

/-- Removing one parent's coordinate from a row and shifting the rest gives
an independent ordinary array for all unmarked parents. -/
private def omitParent (s : T) (k : ℕ) (ω : GWSpc T) : GWSpc T := fun i =>
  ω (i.1,i.2.1,if i.2.1 = s ∧ k ≤ i.2.2 then i.2.2+1 else i.2.2)

omit [Fintype T] in
private theorem law_omitParent (p : T → PMF (T → ℕ)) (s : T) (k : ℕ) :
    MeasurePreserving (fun ω : GWSpc T => (ω (0,s,k),omitParent s k ω))
      (gwMeasure p) ((p s).toMeasure.prod (gwMeasure p)) := by
  let i₀ : GWIdx T := (0,s,k)
  let e (i : GWIdx T) : GWIdx T := (i.1,i.2.1,if i.2.1 = s ∧ k ≤ i.2.2 then i.2.2+1 else i.2.2)
  have hinj : Function.Injective e := by
    rintro ⟨n,t,j⟩ ⟨m,u,l⟩ he
    simp only [e, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,h⟩ := he
    congr 2
    split_ifs at h <;> grind
  have hmiss (i) : e i ≠ i₀ := by
    rcases i with ⟨n,t,j⟩
    simp only [i₀, e, ne_eq, Prod.mk.injEq]
    rintro ⟨_,rfl,h⟩
    simp only [true_and] at h
    split_ifs at h <;> omega
  have hcut : MeasurePreserving (omitParent s k) (gwMeasure p) (gwMeasure p) :=
    ⟨by unfold omitParent; fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P :=
      fun i : GWIdx T => (p i.2.1).toMeasure) hinj⟩
  let S : Set (GWIdx T) := {i₀}
  let U : Set (GWIdx T) := Sᶜ
  have hi : IndepFun (gwOffspring i₀) (omitParent s k) (gwMeasure p) := ((iIndepFun_gwOffspring p).indepFun_set S U disjoint_compl_right
    measurable_gwOffspring).comp
    (φ := fun (f : S → T → ℕ) => f ⟨i₀,rfl⟩)
    (ψ := fun (f : U → T → ℕ) (i : GWIdx T) => f ⟨e i, hmiss i⟩)
    (measurable_pi_apply _) (by fun_prop)
  exact ⟨(measurable_gwOffspring i₀).prodMk hcut.measurable,
    (hi.map_prod_eq_prod_map_map (measurable_gwOffspring i₀).aemeasurable hcut.aemeasurable).trans
      (congrArg₂ Measure.prod (hasLaw_gwOffspring p 0 s k).map_eq hcut.map_eq)⟩

private theorem sum_skip_parent (f : ℕ → ℕ) {k m : ℕ} (hk : k < m) :
    (∑ j ∈ range (m-1), f (if k ≤ j then j+1 else j)) + f k = ∑ j ∈ range m, f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hk)
  induction d with
  | zero =>
    simp only [Nat.zero_add, Nat.succ_sub_one, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi))]
  | succ d ih =>
    have hk' : k < d + (k+1) := by omega
    have h₁ : d+1+(k+1)-1 = (d+(k+1)-1)+1 := by omega
    have h₂ : d+1+(k+1) = (d+(k+1))+1 := by omega
    rw [h₁, sum_range_succ, h₂, sum_range_succ, ite_eq_left (by omega)]
    have he : d+(k+1)-1+1 = d+(k+1) := by omega
    rw [he, add_right_comm _ _ (f k), ih hk']

private theorem next_omitParent (z : T → ℕ) {s : T} {k : ℕ} (hk : k < z s) (ω : GWSpc T) :
    gwZ (z - Pi.single s 1) 1 (omitParent s k ω) + ω (0,s,k) = gwZ z 1 ω := by
  funext u
  simp only [Pi.add_apply, gwZ_succ, gwZ_zero, Pi.sub_apply, gwOffspring, omitParent]
  rw [← sum_add_sum_compl {s} (fun t => ∑ j ∈ range (z t-(Pi.single s 1 : T → ℕ) t),
    ω (0,t,if t=s ∧ k ≤ j then j+1 else j) u),
    ← sum_add_sum_compl {s} (fun t => ∑ j ∈ range (z t), ω (0,t,j) u)]
  simp only [sum_singleton, Pi.single_eq_same, true_and]
  rw [add_right_comm, sum_skip_parent (fun j => ω (0,s,j) u) hk]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hts : t ≠ s := by simpa using ht
  simp [hts]

local notation "Pop" T:arg => (T → ℕ)

private noncomputable def valueWeight (v : T → ℝ) (z : Pop T) (s : T) : ℝ≥0∞ :=
  (z s : ℝ≥0∞) * ENNReal.ofReal (v s)

private theorem parent_integral (p : T → PMF (Pop T)) (z : Pop T) (s : T) (k : ℕ)
    (hk : k < z s) (F : Pop T → Pop T → ℝ≥0∞) :
    ∫⁻ ω, F (ω (0,s,k)) (gwZ z 1 ω) ∂(gwMeasure p) =
      ∫⁻ c, ∫⁻ ω, F c (gwZ (z-Pi.single s 1) 1 ω+c) ∂(gwMeasure p) ∂(p s).toMeasure := by
  let g := fun q : Pop T × GWSpc T => F q.1 (gwZ (z-Pi.single s 1) 1 q.2 + q.1)
  have hg : Measurable g := measurable_from_prod_countable_right fun c =>
    (Measurable.of_discrete : Measurable fun y : Pop T => F c (y+c)).comp (measurable_gwZ_pi _ 1)
  have he := (law_omitParent p s k).lintegral_comp hg
  rw [lintegral_prod _ hg.aemeasurable] at he
  simpa [g, next_omitParent z hk] using he

omit [DecidableEq T] in
private theorem lintegral_spineStep (p : T → PMF (Pop T)) {r : ℝ} {v : T → ℝ}
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) (s : T) (f : Pop T × T → ℝ≥0∞)
    [MeasurableSpace T] [MeasurableSingletonClass T] :
    ENNReal.ofReal (r*v s) * (∫⁻ a, f a ∂(spineStepPMF p r v hp hr hv he s).toMeasure) =
      ∫⁻ c, ∑ u, valueWeight v c u * f (c,u) ∂(p s).toMeasure := by
  classical
  rw [lintegral_countable', lintegral_countable', tsum_prod', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  rw [tsum_fintype, mul_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (r*v s) * (f (c,u) * spineMass p r v s (c,u)) = _
  rw [spineMass, ENNReal.ofReal_div_of_pos (mul_pos hr (hv s)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  unfold valueWeight
  have hpos := ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hr (hv s))
  rw [div_eq_mul_inv]
  calc _ = (ENNReal.ofReal (r*v s) * (ENNReal.ofReal (r*v s))⁻¹) *
      (((c u : ℝ≥0∞)*ENNReal.ofReal (v u))*f (c,u)*(p s c)) := by ring
       _ = _ := by rw [ENNReal.mul_inv_cancel hpos ENNReal.ofReal_ne_top, one_mul]

/-- Integrating over the marked parent and then forgetting its identity
weights each ordinary offspring population by its terminal reproductive value. -/
private theorem marked_generation_integral [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : T → PMF (Pop T)) {r : ℝ} {v : T → ℝ} (hp : HasFirstMoment p) (hr : 0 < r)
    (hv : ∀ t, 0 < v t) (he : offspringMean p *ᵥ v = r • v) (z : Pop T)
    (F : Pop T → T → ℝ≥0∞) :
    ENNReal.ofReal r * (∑ s, valueWeight v z s * ∫⁻ a, ∫⁻ ω,
        F (gwZ (z-Pi.single s 1) 1 ω+a.1) a.2 ∂(gwMeasure p)
          ∂(spineStepPMF p r v hp hr hv he s).toMeasure) =
      ∫⁻ ω, ∑ u, valueWeight v (gwZ z 1 ω) u * F (gwZ z 1 ω) u ∂(gwMeasure p) := by
  let P := gwMeasure p
  let G := fun (c y : Pop T) => ∑ u, valueWeight v c u * F y u
  let A := fun (s : T) (k : ℕ) (ω : GWSpc T) => G (ω (0,s,k)) (gwZ z 1 ω)
  have hA (s : T) (k : ℕ) : Measurable (A s k) := by
    have hg : Measurable (Function.uncurry G) := Measurable.of_discrete
    let X := fun ω : GWSpc T => (gwOffspring (0,s,k) ω,gwZ z 1 ω)
    have hX : Measurable X := (measurable_gwOffspring (0,s,k)).prodMk (measurable_gwZ_pi z 1)
    exact hg.comp (f := X) hX
  have hpoint (ω : GWSpc T) : (∑ s, ∑ k ∈ range (z s), A s k ω) =
      ∑ u, valueWeight v (gwZ z 1 ω) u * F (gwZ z 1 ω) u := by
    let B := fun u => ENNReal.ofReal (v u) * F (gwZ z 1 ω) u
    have he (u : T) : valueWeight v (gwZ z 1 ω) u * F (gwZ z 1 ω) u =
        ∑ s, ∑ k ∈ range (z s), (ω (0,s,k) u : ℝ≥0∞)*B u := by
      change ((gwZ z 1 ω u : ℝ≥0∞) * ENNReal.ofReal (v u)) * _ = _
      rw [mul_assoc]
      change (↑(∑ s, ∑ k ∈ range (z s), ω (0,s,k) u) : ℝ≥0∞) * B u = _
      simp only [Nat.cast_sum, sum_mul]
    simp only [he]
    change (∑ s, ∑ k ∈ range (z s), ∑ u, ((ω (0,s,k) u : ℝ≥0∞)*ENNReal.ofReal (v u)) * _) = _
    simp only [mul_assoc]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_comm
  have hrow (s) : (∑ k ∈ range (z s), ∫⁻ ω, A s k ω ∂P) =
      (z s : ℝ≥0∞) * ∫⁻ c, ∫⁻ ω, G c (gwZ (z-Pi.single s 1) 1 ω+c) ∂P ∂(p s).toMeasure := by
    rw [← nsmul_eq_mul, ← card_range (z s), ← sum_const (s := range (z s))]
    rw [card_range]
    apply sum_congr rfl
    intro k hk
    exact parent_integral p z s k (mem_range.mp hk) G
  refine Eq.trans ?_ (lintegral_congr hpoint)
  rw [lintegral_finsetSum _ (fun s _ => Finset.measurable_sum _ (fun k _ => hA s k)), mul_sum]
  apply sum_congr rfl
  intro s _
  rw [lintegral_finsetSum _ (fun k _ => hA s k), hrow]
  let f := fun a : Pop T × T => ∫⁻ ω, F (gwZ (z-Pi.single s 1) 1 ω+a.1) a.2 ∂P
  have hscale := lintegral_spineStep p hp hr hv he s f
  rw [ENNReal.ofReal_mul hr.le] at hscale
  change ENNReal.ofReal r * (((z s : ℝ≥0∞) * ENNReal.ofReal (v s)) * _) = _
  rw [show ∀ b : ℝ≥0∞, ENNReal.ofReal r * (((z s : ℝ≥0∞) * ENNReal.ofReal (v s)) * b) =
    (z s : ℝ≥0∞) * ((ENNReal.ofReal r * ENNReal.ofReal (v s))*b) by intro; ring, hscale]
  congr 1
  apply lintegral_congr
  intro c
  change _ = ∫⁻ ω, ∑ u, valueWeight v c u * F (gwZ (z-Pi.single s 1) 1 ω+c) u ∂P
  have hm (u) : Measurable (fun ω => F (gwZ (z-Pi.single s 1) 1 ω+c) u) :=
    (Measurable.of_discrete : Measurable fun y : Pop T => F (y+c) u).comp (measurable_gwZ_pi _ 1)
  rw [lintegral_finsetSum _ (f := fun u ω => valueWeight v c u * F (gwZ (z-Pi.single s 1) 1 ω+c) u) (fun u _ => measurable_const.mul (hm u))]
  exact sum_congr rfl fun u _ => (lintegral_const_mul _ (hm u)).symm

section RowEvolution

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] [Countable X]
  [MeasurableSingletonClass X]

private def rowRun (next : X → A → X) (x : X) : ℕ → (ℕ → A) → X
  | 0, _ => x
  | n+1, ω => next (rowRun next x n ω) (ω n)

omit [MeasurableSpace A] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private theorem rowRun_restart (next : X → A → X) (x : X) (n : ℕ) (ω : ℕ → A) :
    rowRun next x (n+1) ω = rowRun next (next x (ω 0)) n (fun j => ω (j+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => next y (ω (n+1))) ih

private theorem measurable_rowRun (next : X → A → X) (hn : ∀ x, Measurable (next x))
    (x : X) (n : ℕ) : Measurable (rowRun next x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_from_prod_countable_right (f := Function.uncurry next) hn).comp
      (ih.prodMk (measurable_pi_apply _))

private def rowHistory (next : X → A → X) (x : X) (n : ℕ) (ω : ℕ → A) (i : Fin (n+1)) : X :=
  rowRun next x i.val ω

omit [MeasurableSpace A] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private theorem rowHistory_succ (next : X → A → X) (x : X) (n : ℕ) (ω : ℕ → A) :
    rowHistory next x (n+1) ω =
      Fin.cons x (rowHistory next (next x (ω 0)) n (fun j => ω (j+1))) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact rowRun_restart next x j ω

private noncomputable def historyPay (next : X → A → X) (μ : Measure A) :
    (n : ℕ) → X → ((Fin (n+1) → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, x, F => F (fun _ => x)
  | n+1, x, F => ∫⁻ a, historyPay next μ n (next x a) (fun h => F (Fin.cons x h)) ∂μ

private theorem preserve_head_tail (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ω : ℕ → A => (ω 0, fun j => ω (j+1)))
      (Measure.infinitePi (fun _ : ℕ => μ)) (μ.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  let S : Set ℕ := {0}
  let U : Set ℕ := Sᶜ
  let L := Measure.infinitePi fun _ : ℕ => μ
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ a => a) (fun _ => measurable_id)
  have hind : IndepFun (fun ω : ℕ → A => ω 0) (fun ω j => ω (j+1)) L :=
    (hi.indepFun_set S U disjoint_compl_right (fun i => measurable_pi_apply i)).comp
      (φ := fun f : S → A => f ⟨0,rfl⟩)
      (ψ := fun (f : U → A) (j : ℕ) => f ⟨j+1,Nat.succ_ne_zero _⟩)
      (measurable_pi_apply _) (by fun_prop)
  have htail : MeasurePreserving (fun (ω : ℕ → A) j => ω (j+1)) L L :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) Nat.succ_injective⟩
  have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  exact ⟨h0.measurable.prodMk htail.measurable,
    (hind.map_prod_eq_prod_map_map h0.aemeasurable htail.aemeasurable).trans
      (congrArg₂ Measure.prod h0.map_eq htail.map_eq)⟩

private theorem history_integral (next : X → A → X) (hn : ∀ x, Measurable (next x))
    (μ : Measure A) [IsProbabilityMeasure μ] (n : ℕ) (x : X)
    (F : (Fin (n+1) → X) → ℝ≥0∞) :
    ∫⁻ ω, F (rowHistory next x n ω) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      historyPay next μ n x F := by
  induction n generalizing x with
  | zero =>
    have h (ω) : rowHistory next x 0 ω = fun _ => x := funext fun i => by
      simp [rowHistory, rowRun]
    simp [h, historyPay]
  | succ n ih =>
    let f := fun (q : A × (ℕ → A)) => F (Fin.cons x (rowHistory next (next x q.1) n q.2))
    have hm (y) : Measurable (fun ω => F (Fin.cons x (rowHistory next y n ω))) :=
      (Measurable.of_discrete : Measurable (fun h : Fin (n+1) → X => F (Fin.cons x h))).comp
        (measurable_pi_iff.mpr fun i => measurable_rowRun next hn y i)
    have hf : Measurable f := (measurable_from_prod_countable_right (f := fun q : X × (ℕ → A) => F (Fin.cons x (rowHistory next q.1 n q.2))) hm).comp
      (((hn x).comp measurable_fst).prodMk measurable_snd)
    simp_rw [rowHistory_succ]
    rw [show (fun (ω : ℕ → A) => F (Fin.cons x (rowHistory next (next x (ω 0)) n (fun j => ω (j+1))))) =
      (fun ω => f (ω 0, fun j => ω (j+1))) from rfl,
      (preserve_head_tail μ).lintegral_comp hf, lintegral_prod _ hf.aemeasurable]
    exact lintegral_congr fun a => ih (next x a) (fun h => F (Fin.cons x h))

end RowEvolution

private abbrev MarkRow (T : Type*) := (T → (T → ℕ) × T) × GWSpc T

private def forestStep (z : Pop T) (a : GWSpc T) := gwZ z 1 a

private def markedStep (q : Pop T × T) (a : MarkRow T) : Pop T × T :=
  (forestStep (q.1-Pi.single q.2 1) a.2 + (a.1 q.2).1, (a.1 q.2).2)

private noncomputable def markLaw [MeasurableSpace T] (p : T → PMF (Pop T)) {r : ℝ} {v : T → ℝ}
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t) (he : offspringMean p *ᵥ v = r • v) :
    Measure (MarkRow T) :=
  (Measure.pi fun s => (spineStepPMF p r v hp hr hv he s).toMeasure).prod (gwMeasure p)

private instance [MeasurableSpace T] (p : T → PMF (Pop T)) {r : ℝ} {v : T → ℝ}
    (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t) (he : offspringMean p *ᵥ v = r • v) :
    IsProbabilityMeasure (markLaw p hp hr hv he) := by unfold markLaw; infer_instance

private theorem measurable_markedStep [MeasurableSpace T] (q : Pop T × T) : Measurable (markedStep q) :=
  (((measurable_gwZ_pi _ 1).comp measurable_snd).add
    (measurable_fst.comp ((measurable_pi_apply q.2).comp measurable_fst))).prodMk
    (measurable_snd.comp ((measurable_pi_apply q.2).comp measurable_fst))

private theorem mark_expect [MeasurableSpace T] [MeasurableSingletonClass T] (p : T → PMF (Pop T))
    {r : ℝ} {v : T → ℝ} (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) (z : Pop T) (s : T) (F : Pop T × T → ℝ≥0∞) :
    ∫⁻ a, F (markedStep (z,s) a) ∂(markLaw p hp hr hv he) =
      ∫⁻ c, ∫⁻ ω, F (forestStep (z-Pi.single s 1) ω+c.1,c.2) ∂(gwMeasure p)
        ∂(spineStepPMF p r v hp hr hv he s).toMeasure := by
  let f := fun q : (Pop T × T) × GWSpc T => F (forestStep (z-Pi.single s 1) q.2+q.1.1,q.1.2)
  have hm : Measurable f := measurable_from_prod_countable_right fun c =>
    (Measurable.of_discrete : Measurable fun y : Pop T => F (y+c.1,c.2)).comp (measurable_gwZ_pi _ 1)
  have h := (measurePreserving_eval (fun s => (spineStepPMF p r v hp hr hv he s).toMeasure) s).prod
    (MeasurePreserving.id (gwMeasure p))
  exact (h.lintegral_comp hm).trans (lintegral_prod _ hm.aemeasurable)

private theorem marked_historyPay [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : T → PMF (Pop T)) {r : ℝ} {v : T → ℝ} (hp : HasFirstMoment p) (hr : 0 < r)
    (hv : ∀ t, 0 < v t) (he : offspringMean p *ᵥ v = r • v) (n : ℕ) (z : Pop T)
    (F : (Fin (n+1) → Pop T) → T → ℝ≥0∞) :
    ENNReal.ofReal r ^ n * (∑ s, valueWeight v z s *
      historyPay markedStep (markLaw p hp hr hv he) n (z,s)
        (fun h => F (fun i => (h i).1) (h (Fin.last n)).2)) =
      historyPay forestStep (gwMeasure p) n z
        (fun h => ∑ u, valueWeight v (h (Fin.last n)) u * F h u) := by
  induction n generalizing z with
  | zero => simp [historyPay]
  | succ n ih =>
    let μ := markLaw p hp hr hv he
    let R := ENNReal.ofReal r
    let H := fun (q : Pop T × T) => historyPay markedStep μ n q (fun h =>
      F (Fin.cons z (fun i => (h i).1)) (h (Fin.last n)).2)
    have hcons (s : T) (h : Fin (n+1) → Pop T × T) :
        (fun i => (Fin.cons (α := fun _ => Pop T × T) (z,s) h i).1) = Fin.cons z (fun i => (h i).1) := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    simp only [historyPay, hcons, ← Fin.succ_last, Fin.cons_succ]
    change R^(n+1) * (∑ s, valueWeight v z s * ∫⁻ a, H (markedStep (z,s) a) ∂μ) = _
    have scale (s) : R^n * ∫⁻ a, H (markedStep (z,s) a) ∂μ =
        ∫⁻ a, R^n * H (markedStep (z,s) a) ∂μ :=
      (lintegral_const_mul _ ((Measurable.of_discrete : Measurable H).comp (measurable_markedStep (z,s)))).symm
    rw [pow_succ', mul_assoc, mul_sum]
    have hterm (s) : R^n*(valueWeight v z s * ∫⁻ a, H (markedStep (z,s) a) ∂μ) =
        valueWeight v z s * ∫⁻ c, ∫⁻ ω, R^n*H (forestStep (z-Pi.single s 1) ω+c.1,c.2) ∂(gwMeasure p)
          ∂(spineStepPMF p r v hp hr hv he s).toMeasure := by
      rw [mul_left_comm, scale]
      exact congrArg _ (mark_expect p hp hr hv he z s (fun q => R^n*H q))
    simp only [hterm]
    refine (marked_generation_integral p hp hr hv he z (fun y u => R^n * H (y,u))).trans ?_
    apply lintegral_congr
    intro a
    simp_rw [← mul_left_comm (R^n), ← mul_sum]
    exact ih (forestStep z a) (fun h => F (Fin.cons z h))

private def flattenRows (a : ℕ → GWSpc T) : GWSpc T := fun i => a i.1 (0,i.2)

omit [Fintype T] [DecidableEq T] in
private theorem preserve_flattenRows (p : T → PMF (Pop T)) :
    MeasurePreserving flattenRows (Measure.infinitePi fun _ : ℕ => gwMeasure p) (gwMeasure p) := by
  let f := (MeasurableEquiv.curry ℕ (GWIdx T) (Pop T)).symm
  let e (i : GWIdx T) : ℕ × GWIdx T := (i.1,0,i.2)
  have he : Function.Injective e := by
    rintro ⟨n,i⟩ ⟨m,j⟩ h
    simpa [e] using h
  have h₁ : MeasurePreserving f (Measure.infinitePi fun _ : ℕ => gwMeasure p)
      (Measure.infinitePi fun j : ℕ × GWIdx T => (p j.2.2.1).toMeasure) :=
    ⟨f.measurable, Measure.infinitePi_map_curry_symm (fun (_ : ℕ) (i : GWIdx T) => (p i.2.1).toMeasure)⟩
  have h₂ : MeasurePreserving (fun (a : (ℕ × GWIdx T) → Pop T) i => a (e i))
      (Measure.infinitePi fun j : ℕ × GWIdx T => (p j.2.2.1).toMeasure) (gwMeasure p) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun j : ℕ × GWIdx T =>
      (p j.2.2.1).toMeasure) he⟩
  exact h₂.comp h₁

private def spineArrays (a : T × (ℕ → MarkRow T)) : SpineSpc T :=
  (a.1,fun n => (a.2 n).1,flattenRows fun n => (a.2 n).2)

omit [Fintype T] [DecidableEq T] in
private theorem measurable_spineArrays [MeasurableSpace T] : Measurable (spineArrays (T := T)) := by
  unfold spineArrays flattenRows
  fun_prop

omit [DecidableEq T] in
/-- Product law of an independent founding mark and independent generation
rows. Each row consists of the marked reproduction table and ordinary offspring. -/
noncomputable def spineMeasure [MeasurableSpace T] (p : T → PMF (Pop T)) (r : ℝ) (v : T → ℝ)
    (z : Pop T) (hz : z ≠ 0) (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) : Measure (SpineSpc T) :=
  ((initSpinePMF z v hz hv).toMeasure.prod
    (Measure.infinitePi fun _ : ℕ => markLaw p hp hr hv he)).map spineArrays

/-- The marked law for a Perron triple uses its root and right reproductive values. -/
noncomputable abbrev _root_.Matrix.IsPerronTriple.spineMeasure [MeasurableSpace T]
    {p : T → PMF (Pop T)} {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w)
    (hp : HasFirstMoment p) {z : Pop T} (hz : z ≠ 0) : Measure (SpineSpc T) :=
  SOA.Selection.spineMeasure p r v z hz hp htr.pos htr.right_pos htr.mulVec_eq

instance [MeasurableSpace T] (p : T → PMF (Pop T)) (r : ℝ) (v : T → ℝ)
    (z : Pop T) (hz : z ≠ 0) (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) :
    IsProbabilityMeasure (spineMeasure p r v z hz hp hr hv he) :=
  (Measure.isProbabilityMeasure_map_iff measurable_spineArrays.aemeasurable).mpr inferInstance

private theorem preserve_split_rows {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A B ℕ)
      (Measure.infinitePi fun _ : ℕ => μ.prod ν)
      ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ℕ
  apply MeasurePreserving.symm (e := e.symm)
  refine ⟨e.symm.measurable, ((Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => μ.prod ν)).unique ?_).symm⟩
  intro I
  rw [Measure.map_map (measurable_restrict I) e.symm.measurable]
  have h₁ : MeasurePreserving (I.restrict (π := fun _ => A)) _ _ :=
    ⟨measurable_restrict I, Measure.infinitePi_map_restrict (fun _ : ℕ => μ)⟩
  have h₂ : MeasurePreserving (I.restrict (π := fun _ => B)) _ _ :=
    ⟨measurable_restrict I, Measure.infinitePi_map_restrict (fun _ : ℕ => ν)⟩
  exact ((measurePreserving_arrowProdEquivProdArrow A B I (fun _ => μ) (fun _ => ν)).symm.comp
    (h₁.prod h₂)).map_eq

omit [DecidableEq T] in
/-- The founding mark, all marked reproduction tables, and the ordinary
offspring forest have the indicated independent product law. -/
theorem spineMeasure_eq_prod [MeasurableSpace T] (p : T → PMF (T → ℕ)) (r : ℝ) (v : T → ℝ)
    (z : T → ℕ) (hz : z ≠ 0) (hp : HasFirstMoment p) (hr : 0 < r) (hv : ∀ t, 0 < v t)
    (he : offspringMean p *ᵥ v = r • v) :
    spineMeasure p r v z hz hp hr hv he = (initSpinePMF z v hz hv).toMeasure.prod
      ((Measure.infinitePi fun _ : ℕ => Measure.pi fun s => (spineStepPMF p r v hp hr hv he s).toMeasure).prod
        (gwMeasure p)) := by
  let μ := Measure.pi fun s => (spineStepPMF p r v hp hr hv he s).toMeasure
  let I := (initSpinePMF z v hz hv).toMeasure
  exact ((MeasurePreserving.id I).prod (((MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => μ)).prod
    (preserve_flattenRows p)).comp (preserve_split_rows μ (gwMeasure p)))).map_eq

omit [DecidableEq T] in
private theorem rowRun_forest (z : Pop T) (n : ℕ) (a : ℕ → GWSpc T) :
    rowRun forestStep z n a = gwZ z n (flattenRows a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gwZ (rowRun forestStep z n a) 1 (a n) = _
    rw [ih]
    rfl

private theorem rowRun_marked (z : Pop T) (s : T) (n : ℕ) (a : ℕ → MarkRow T) :
    rowRun markedStep (z,s) n a =
      (spineZ z n (spineArrays (s,a)),spineType n (spineArrays (s,a))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change markedStep (rowRun markedStep (z,s) n a) (a n) = _
    rw [ih]
    rfl

private theorem measurable_spineZ [MeasurableSpace T] [MeasurableSingletonClass T]
    (z : Pop T) (n : ℕ) : Measurable (spineZ z n) := by
  let rows := fun (ω : SpineSpc T) (n : ℕ) => (ω.2.1 n, fun i : GWIdx T => ω.2.2 (n,i.2))
  have hm : Measurable rows := by dsimp [rows]; fun_prop
  have he (ω : SpineSpc T) : spineArrays (ω.1, rows ω) = ω := rfl
  have hrun : Measurable (fun ω : SpineSpc T => rowRun markedStep (z,ω.1) n (rows ω)) :=
    (measurable_from_prod_countable_right (f := fun q : T × (ℕ → MarkRow T) =>
      rowRun markedStep (z,q.1) n q.2) (fun s => measurable_rowRun _ measurable_markedStep (z,s) n)).comp
        (measurable_fst.prodMk hm)
  simpa only [Function.comp_def, rowRun_marked, he] using measurable_fst.comp hrun

/-- Almost surely the marked forest has one distinguished individual in
every generation and all the remaining individuals form the ordinary forest. -/
theorem ae_spineZ_eq_nonSpineZ_add_single [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (T → ℕ)} (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) {z : T → ℕ} (hz : z ≠ 0) :
    ∀ᵐ ω ∂(htr.spineMeasure hp hz), ∀ n,
      spineZ z n ω = nonSpineZ z n ω + Pi.single (spineType n ω) 1 := by
  classical
  let I := initSpinePMF z v hz htr.right_pos
  let S := spineStepPMF p r v hp htr.pos htr.right_pos htr.mulVec_eq
  let μ := markLaw p hp htr.pos htr.right_pos htr.mulVec_eq
  have hi : ∀ᵐ s ∂I.toMeasure, 0 < z s := by
    apply ae_iff_of_countable.mpr
    intro s h
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
    by_contra! he
    exact h (by simp [I,initSpinePMF,Nat.le_zero.mp he])
  have hs (s : T) : ∀ᵐ a ∂(S s).toMeasure, 0 < a.1 a.2 := by
    apply ae_iff_of_countable.mpr
    rintro ⟨c,u⟩ h
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
    exact spineStepPMF_child_pos p hp htr.pos htr.right_pos htr.mulVec_eq s u c h
  have ha : ∀ᵐ a ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ n s, 0 < ((a n).1 s).1 ((a n).1 s).2 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun s =>
      (((measurePreserving_eval (fun s => (S s).toMeasure) s).comp measurePreserving_fst).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n)).quasiMeasurePreserving.ae (hs s)
  have hmT (n : ℕ) : Measurable (spineType (T := T) n) := by
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      exact (Measurable.of_discrete (f := fun q : (T → Pop T × T) × T => (q.1 q.2).2)).comp
        (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk ih)
  apply (ae_map_iff measurable_spineArrays.aemeasurable ?_).mpr
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hi,
      measurePreserving_snd.quasiMeasurePreserving.ae ha] with q h₀ h₁ n
    let ω := spineArrays q
    have hpos : 0 < spineZ z n ω (spineType n ω) := by
      cases n with
      | zero => exact h₀
      | succ n => exact Nat.lt_of_lt_of_le (h₁ n (spineType n ω)) (Nat.le_add_left ..)
    funext t
    change spineZ z n ω t = (spineZ z n ω t - (Pi.single (spineType n ω) 1 : T → ℕ) t) + (Pi.single (spineType n ω) 1 : T → ℕ) t
    by_cases h : t = spineType n ω
    · subst t; simp only [Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne h]
  · rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    let mark := fun ω : SpineSpc T => (Pi.single (spineType n ω) 1 : T → ℕ)
    have hm : Measurable mark := (Measurable.of_discrete (f := fun s : T => (Pi.single s 1 : T → ℕ))).comp (hmT n)
    exact measurableSet_eq_fun (measurable_spineZ z n) (((measurable_spineZ z n).sub hm).add hm)

omit [DecidableEq T] in
private theorem seed_scale [MeasurableSpace T] [MeasurableSingletonClass T]
    (z : Pop T) (v : T → ℝ) (hz : z ≠ 0) (hv : ∀ t, 0 < v t) (f : T → ℝ≥0∞) :
    ENNReal.ofReal (∑ t, (z t : ℝ)*v t) * (∫⁻ t, f t ∂(initSpinePMF z v hz hv).toMeasure) =
      ∑ t, valueWeight v z t * f t := by
  rw [lintegral_countable', tsum_fintype, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [initSpinePMF, PMF.ofFintype_apply]
  rw [ENNReal.ofReal_div_of_pos (seedWeight_pos hz hv),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, valueWeight, div_eq_mul_inv]
  let a := ENNReal.ofReal (∑ t, (z t : ℝ)*v t)
  change a * (f t * (((z t : ℝ≥0∞) * ENNReal.ofReal (v t)) * a⁻¹)) = _
  rw [show ∀ b c : ℝ≥0∞, a*(b*(c*a⁻¹))=(a*a⁻¹)*(c*b) by intro b c; ring,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (seedWeight_pos hz hv)) ENNReal.ofReal_ne_top,
    one_mul]

/-- Finite-horizon size bias on the entire population history. -/
theorem lintegral_spineZ_history [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (Pop T)} (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) {z : Pop T} (hz : z ≠ 0)
    (n : ℕ) (F : (Fin (n+1) → Pop T) → ℝ≥0∞) :
    ∫⁻ ω, F (fun i => spineZ z i ω) ∂(htr.spineMeasure hp hz) =
      ∫⁻ ω, ENNReal.ofReal (perronMartingale (gwZ z) r v n ω / ∑ t, (z t : ℝ)*v t) *
        F (fun i => gwZ z i ω) ∂(gwMeasure p) := by
  let μ := markLaw p hp htr.pos htr.right_pos htr.mulVec_eq
  let P := gwMeasure p
  let Q := htr.spineMeasure hp hz
  let B := ∑ t, (z t : ℝ)*v t
  let b := ENNReal.ofReal B
  let R := ENNReal.ofReal r
  have hB := seedWeight_pos hz htr.right_pos
  have hQm : Measurable (fun ω => F (fun i : Fin (n+1) => spineZ z i ω)) :=
    Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i => measurable_spineZ z i)
  have hQ : ∫⁻ ω, F (fun i : Fin (n+1) => spineZ z i ω) ∂Q =
      ∫⁻ s, historyPay markedStep μ n (z,s) (fun h => F (fun i => (h i).1))
        ∂(initSpinePMF z v hz htr.right_pos).toMeasure := by
    dsimp only [Q, Matrix.IsPerronTriple.spineMeasure, spineMeasure]
    rw [lintegral_map hQm measurable_spineArrays]
    refine (lintegral_prod _ (hQm.comp measurable_spineArrays).aemeasurable).trans ?_
    apply lintegral_congr
    intro s
    change (∫⁻ y, F (fun i : Fin (n+1) => spineZ z i (spineArrays (s,y))) ∂Measure.infinitePi fun _ : ℕ => μ) = _
    simpa only [rowHistory, rowRun_marked] using history_integral markedStep measurable_markedStep μ n
      (z,s) (fun h => F (fun i => (h i).1))
  let f := fun h : Fin (n+1) → Pop T => ∑ t, valueWeight v (h (Fin.last n)) t * F h
  let hist := fun (ω : GWSpc T) (i : Fin (n+1)) => gwZ z i ω
  have hmHist : Measurable hist := measurable_pi_iff.mpr fun i =>
    measurable_gwZ_pi z i
  have hfm : Measurable (f ∘ hist) := (measurable_of_countable f).comp hmHist
  have hP : historyPay forestStep P n z f = ∫⁻ ω, f (fun i => gwZ z i ω) ∂P := by
    rw [← history_integral forestStep (fun z => measurable_gwZ_pi z 1) P n z f]
    have e (ω : ℕ → GWSpc T) : rowHistory forestStep z n ω = hist (flattenRows ω) :=
      funext fun i => rowRun_forest z i ω
    simp_rw [e]
    exact
      (preserve_flattenRows p).lintegral_comp hfm
  let den := R^n*b
  have hd₀ : den ≠ 0 := mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr htr.pos))
    (ENNReal.ofReal_ne_zero_iff.mpr hB)
  have hd₁ : den ≠ ⊤ := by dsimp [den,R,b]; finiteness
  have hs := marked_historyPay p hp htr.pos htr.right_pos htr.mulVec_eq n z (fun h _ => F h)
  change _ = historyPay forestStep P n z f at hs
  rw [hP] at hs
  rw [← seed_scale z v hz htr.right_pos] at hs
  rw [← hQ, ← mul_assoc] at hs
  have hw (ω) : ENNReal.ofReal (perronMartingale (gwZ z) r v n ω / B) =
      den⁻¹ * ∑ t, valueWeight v (gwZ z n ω) t := by
    rw [perronMartingale, ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_div_of_pos (pow_pos htr.pos _),
      ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (Nat.cast_nonneg _) (htr.right_pos t).le),
      ENNReal.ofReal_pow htr.pos.le]
    simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, valueWeight,
      den, R, b, div_eq_mul_inv]
    rw [ENNReal.mul_inv (a := ENNReal.ofReal r ^ n) (b := ENNReal.ofReal B) (by left; exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr htr.pos)) (by left; finiteness)]
    dsimp only [B]
    ring
  change _ = ∫⁻ ω, ENNReal.ofReal (perronMartingale (gwZ z) r v n ω / B) * _ ∂P
  simp_rw [hw, mul_assoc, sum_mul]
  change _ = ∫⁻ ω, den⁻¹ * f (fun i => gwZ z i ω) ∂P
  change den * _ = _ at hs
  rw [show (∫⁻ ω, den⁻¹ * f (fun i => gwZ z i ω) ∂P) = _ from lintegral_const_mul den⁻¹ hfm, ← hs, ← mul_assoc, ENNReal.inv_mul_cancel hd₀ hd₁, one_mul]

private theorem log_le_count_exceed {A β x : ℝ} (hA : 1 ≤ A) (hβ : 1 < β) :
    ENNReal.ofReal (Real.log (max 1 x)) ≤ ENNReal.ofReal (Real.log A) +
      (∑' m : ℕ, if A*β^m < x then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (Real.log β) := by
  classical
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans hβ
  have hex : ∃ m : ℕ, max 1 x ≤ A*β^m := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 x) hβ
    exact ⟨m,hm.le.trans (le_mul_of_one_le_left (pow_nonneg hb.le m) hA)⟩
  let N := Nat.find hex
  have hc : (N : ℝ≥0∞) ≤ ∑' m : ℕ, if A*β^m < x then (1 : ℝ≥0∞) else 0 := by
    calc (N : ℝ≥0∞) = ∑ m ∈ range N, (if A*β^m < x then (1 : ℝ≥0∞) else 0) := by
           rw [sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun m hm => ?_)]
           · simp
           · apply ite_eq_left
             have hh := lt_of_not_ge (Nat.find_min hex (mem_range.mp hm))
             exact (lt_max_iff.mp hh).resolve_left (not_lt.mpr (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hβ.le)))
         _ ≤ _ := sum_le_tsum _
  have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 x)) (Nat.find_spec hex)
  rw [Real.log_mul ha.ne' (pow_pos hb N).ne', Real.log_pow] at hl
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  rw [ENNReal.ofReal_add (Real.log_nonneg hA) (mul_nonneg (Nat.cast_nonneg N) (Real.log_pos hβ).le),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  exact add_le_add_right (mul_le_mul_left hc _) _

omit [DecidableEq T] in
private theorem lintegral_log_finite_of_tail [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure (Pop T × T)) [IsProbabilityMeasure μ] {A β : ℝ} (hA : 1 ≤ A) (hβ : 1 < β)
    (h : (∑' m : ℕ, μ {a | A*β^m < offspringSize a.1}) ≠ ⊤) :
    (∫⁻ a, ENNReal.ofReal (Real.log (max 1 (offspringSize a.1))) ∂μ) < ⊤ := by
  let E (m : ℕ) : Set (Pop T × T) := {a | A*β^m < offspringSize a.1}
  let f (m : ℕ) := (E m).indicator (fun _ => (1 : ℝ≥0∞))
  have hf (m) : Measurable (f m) := Measurable.of_discrete
  have hi (m) : ∫⁻ a, f m a ∂μ = μ (E m) := by
    rw [← setLIntegral_one, ← lintegral_indicator MeasurableSet.of_discrete]
  have hb := lintegral_mono (μ := μ) (fun a : Pop T × T => log_le_count_exceed (x := offspringSize a.1) hA hβ)
  change _ ≤ ∫⁻ a, ENNReal.ofReal (Real.log A) + (∑' m, f m a) * ENNReal.ofReal (Real.log β) ∂μ at hb
  apply hb.trans_lt
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_mul_const _ Measurable.of_discrete, lintegral_tsum (fun m => (hf m).aemeasurable)]
  simp_rw [hi]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top h.lt_top ENNReal.ofReal_lt_top⟩

omit [DecidableEq T] in
private theorem marked_tail_diverges [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (Pop T)} (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (s : T)
    (hs : ¬ Summable fun c => (p s c).toReal * offspringSize c * Real.log (max 1 (offspringSize c)))
    {A β : ℝ} (hA : 1 ≤ A) (hβ : 1 < β) :
    ∑' m : ℕ, (spineStepPMF p r v hp htr.pos htr.right_pos htr.mulVec_eq s).toMeasure
      {a | A*β^m < offspringSize a.1} = ⊤ := by
  classical
  by_contra h
  let : Nonempty T := ⟨s⟩
  let d := univ.inf' univ_nonempty v
  have hd : 0 < d := (lt_inf'_iff _).mpr fun t _ => htr.right_pos t
  have hle (t) : d ≤ v t := inf'_le _ (mem_univ t)
  let L := fun c : Pop T => Real.log (max 1 (offspringSize c))
  have hL c : 0 ≤ L c := Real.log_nonneg (le_max_left 1 _)
  have htail := lintegral_log_finite_of_tail _ hA hβ h
  have hi := lintegral_spineStep p hp htr.pos htr.right_pos htr.mulVec_eq s
    (fun a => ENNReal.ofReal (L a.1))
  have hfin := ENNReal.mul_lt_top (a := ENNReal.ofReal (r*v s)) ENNReal.ofReal_lt_top htail
  rw [hi] at hfin
  have hmono : (∫⁻ c, ENNReal.ofReal (d*(offspringSize c * L c)) ∂(p s).toMeasure) < ⊤ := by
    apply lt_of_le_of_lt (lintegral_mono fun c => ?_) hfin
    change _ ≤ ∑ u, valueWeight v c u * ENNReal.ofReal (L c)
    rw [← sum_mul, ENNReal.ofReal_mul hd.le, ENNReal.ofReal_mul (offspringSize_nonneg c), ← mul_assoc]
    apply mul_le_mul_left
    rw [offspringSize, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _), mul_sum]
    exact sum_le_sum fun t _ => by
      rw [valueWeight, ENNReal.ofReal_natCast, mul_comm]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hle t)) _
  have hint : Integrable (fun c => d*(offspringSize c*L c)) (p s).toMeasure :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun c =>
      mul_nonneg hd.le (mul_nonneg (offspringSize_nonneg c) (hL c)))).mpr hmono⟩
  have hi' : Integrable (fun c => offspringSize c*L c) (p s).toMeasure := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] using hint.const_mul d⁻¹
  exact hs (((pmf_integrable_nonneg_iff_summable (p s) (fun c =>
    mul_nonneg (offspringSize_nonneg c) (hL c))).mp hi').congr fun c => (mul_assoc _ _ _).symm)

/-- A positive matrix power gives a sequence of positive transitions that
brings every admissible starting type to a specified terminal type. -/
private theorem guide_to_type (D : Matrix T T ℝ) (hD : D ∈ rowStochastic ℝ T) (b : T) (k : ℕ) :
    ∃ g : Fin k → T → T, (∀ i s, 0 < D s (g i s)) ∧
      ∀ (ω : SpineSpc T) (n : ℕ), (∀ i : Fin k, ∀ s, (ω.2.1 (n+i) s).2 = g i s) →
        0 < (D^k) (spineType n ω) b → spineType (n+k) ω = b := by
  classical
  have hnn := (mem_rowStochastic_iff_sum.mp hD).1
  induction k with
  | zero =>
    refine ⟨Fin.elim0, (fun i => Fin.elim0 i), fun ω n _ hp => ?_⟩
    change spineType n ω = b
    by_contra h
    simp [h] at hp
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hn (s : T) : ∃ u, 0 < D s u ∧ (0 < (D^(k+1)) s b → 0 < (D^k) u b) := by
      by_cases h : 0 < (D^(k+1)) s b
      · rw [pow_succ', Matrix.mul_apply] at h
        obtain ⟨u,_,hu⟩ := (sum_pos_iff_of_nonneg (fun u _ => mul_nonneg (hnn s u)
          (Matrix.pow_apply_nonneg hnn k u b))).mp h
        exact ⟨u,(pos_of_mul_pos_left hu (Matrix.pow_apply_nonneg hnn k u b)),fun _ =>
          pos_of_mul_pos_right hu (hnn s u)⟩
      · have hr : 0 < ∑ u, D s u := by rw [(mem_rowStochastic_iff_sum.mp hD).2 s]; norm_num
        obtain ⟨u,_,hu⟩ := (sum_pos_iff_of_nonneg (fun u _ => hnn s u)).mp hr
        exact ⟨u,hu,fun hc => (h hc).elim⟩
    choose f hf hnext using hn
    refine ⟨Fin.cons f g, Fin.cases hf (fun i => hg i),fun ω n hw hp => ?_⟩
    have hfirst : spineType (n+1) ω = f (spineType n ω) := by simpa [spineType] using hw 0 (spineType n ω)
    have hrest (i : Fin k) (s : T) : (ω.2.1 (n+1+i) s).2 = g i s := by
      simpa [Fin.cons_succ, Nat.add_assoc, Nat.add_comm 1] using hw i.succ s
    simpa [Nat.add_assoc, Nat.add_comm 1] using he ω (n+1) hrest (hfirst ▸ hnext _ hp)

private def guideEvent (g : T → T) : Set (MarkRow T) := {a | ∀ s, (a.1 s).2 = g s}

omit [DecidableEq T] in
private theorem measure_guideEvent [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (Pop T)} (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (g : T → T) :
    (markLaw p hp htr.pos htr.right_pos htr.mulVec_eq) (guideEvent g) =
      ∏ s, ENNReal.ofReal (doob (offspringMean p) r v s (g s)) := by
  let P := fun s => spineStepPMF p r v hp htr.pos htr.right_pos htr.mulVec_eq s
  let E (s : T) : Set (Pop T × T) := Prod.snd ⁻¹' {g s}
  have he : guideEvent g = Prod.fst ⁻¹' (Set.univ.pi E) := by ext a; simp [guideEvent,E]
  rw [he, markLaw, measurePreserving_fst.measure_preimage (MeasurableSet.pi Set.countable_univ
    (fun s _ => MeasurableSet.of_discrete)).nullMeasurableSet, Measure.pi_pi]
  apply prod_congr rfl
  intro s _
  change (P s).toMeasure (Prod.snd ⁻¹' {g s}) = _
  rw [← Measure.map_apply measurable_snd (measurableSet_singleton _), PMF.toMeasure_map _ _ measurable_snd,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact spineStepPMF_map_snd ..

private def consecutiveBlocks {A : Type*} (L : ℕ) (a : ℕ → A) (m : ℕ) (i : Fin L) : A := a (m*L+i)

private theorem preserve_consecutiveBlocks {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 0 < L) :
    MeasurePreserving (consecutiveBlocks (A := A) L) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin L => μ) := by
  let e (q : ℕ × Fin L) := q.1*L+q.2.val
  have inj : Function.Injective e := by
    rintro ⟨m,i⟩ ⟨n,j⟩ he
    change m*L+i.val = n*L+j.val at he
    have hm := congrArg (· / L) he
    change (m*L+i.val)/L = (n*L+j.val)/L at hm
    simp [Nat.add_comm (_*L), Nat.add_mul_div_right, hL, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt] at hm
    subst n
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel he))
  have h₁ : MeasurePreserving (fun a : ℕ → A => a ∘ e) _ _ :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) inj⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.curry ℕ (Fin L) A) _ _ :=
    ⟨(MeasurableEquiv.curry ..).measurable, Measure.infinitePi_map_curry (fun _ _ => μ)⟩
  rw [← Measure.infinitePi_eq_pi (fun _ : Fin L => μ)]
  exact h₂.comp h₁

/-- Independent blocks avoid all marked events with probability at most the
exponential of minus the sum of their probabilities. -/
private theorem block_avoidance_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (E : ℕ → Set A) (hm : ∀ n, MeasurableSet (E n)) (N : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).real ((range N : Set ℕ).pi fun n => (E n)ᶜ) ≤
      Real.exp (-(∑ n ∈ range N, μ.real (E n))) := by
  rw [measureReal_def, Measure.infinitePi_pi _ (fun n _ => (hm n).compl), ENNReal.toReal_prod,
    ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro n _
  change μ.real (E n)ᶜ ≤ _
  rw [measureReal_compl (hm n), probReal_univ]
  linarith [Real.add_one_le_exp (-(μ.real (E n)))]

private theorem ae_hits_block {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (E : ℕ → Set A) (hm : ∀ n, MeasurableSet (E n)) (h : (∑' n, μ (E n)) = ⊤) :
    ∀ᵐ a ∂(Measure.infinitePi fun _ : ℕ => μ), ∃ n, a n ∈ E n := by
  let P := Measure.infinitePi fun _ : ℕ => μ
  have hns : ¬ Summable fun n => μ.real (E n) := by
    intro hs
    have he := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := μ) (s := E n)) hs
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _), h] at he
    exact ENNReal.ofReal_ne_top he
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => measureReal_nonneg (μ := μ) (s := E n))).mp hns
  let bad : Set (ℕ → A) := {a | ¬ ∃ n, a n ∈ E n}
  have hle (N : ℕ) : P.real bad ≤ Real.exp (-(∑ n ∈ range N, μ.real (E n))) :=
    (measureReal_mono (μ := P) (s₁ := bad) (s₂ := (range N : Set ℕ).pi fun n => (E n)ᶜ) (by intro a ha n _ hn; exact ha ⟨n,hn⟩)).trans (block_avoidance_bound μ E hm N)
  exact (ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top P bad)).mp
    (le_antisymm (ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)) (Eventually.of_forall hle)) measureReal_nonneg)))

private theorem measurable_markedW [MeasurableSpace T] [MeasurableSingletonClass T]
    (z : Pop T) (r : ℝ) (v : T → ℝ) (n : ℕ) :
    Measurable (perronMartingale (spineZ z) r v n) :=
  (Measurable.of_discrete (f := fun c : Pop T => (∑ t, (c t : ℝ)*v t)/r^n)).comp (measurable_spineZ z n)

/-- Under failure of the offspring log moment the marked population exceeds
every fixed normalized reproductive value almost surely. -/
theorem spineMeasure_exists_perronMartingale_gt [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (T → ℕ)} (hp : HasFirstMoment p) (hM : (offspringMean p).IsPrimitive)
    {r : ℝ} {v w : T → ℝ} (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r)
    (hL : ¬ HasLLogLMoment p) {z : T → ℕ} (hz : z ≠ 0) (K : ℝ) :
    htr.spineMeasure hp hz
      {ω | ∃ n, K < perronMartingale (spineZ z) r v n ω} = 1 := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : T, ¬ Summable (fun c => (p b c).toReal * offspringSize c *
      Real.log (max 1 (offspringSize c))) := by by_contra! h; exact hL ⟨hp,h⟩
  let : Nonempty T := ⟨b⟩
  let D := doob (offspringMean p) r v
  obtain ⟨k,_,hk⟩ := hM.exists_pos_pow
  have hD (s : T) : 0 < (D^k) s b := by
    rw [doob_pow_apply htr.pos.ne' (fun t => (htr.right_pos t).ne')]
    exact div_pos (mul_pos (hk s b) (htr.right_pos b)) (mul_pos (pow_pos htr.pos _) (htr.right_pos s))
  obtain ⟨g,hg,hpath⟩ := guide_to_type D (doob_mem_rowStochastic hM.nonneg htr.pos htr.right_pos htr.mulVec_eq) b k
  let μ := markLaw p hp htr.pos htr.right_pos htr.mulVec_eq
  let ν := (spineStepPMF p r v hp htr.pos htr.right_pos htr.mulVec_eq b).toMeasure
  let d := univ.inf' univ_nonempty v
  have hd : 0 < d := (lt_inf'_iff _).mpr fun t _ => htr.right_pos t
  let A := max 1 (K*r^(k+1)/d)
  let β := r^(k+1)
  let H (m : ℕ) : Set (Pop T × T) := {a | A*β^m < offspringSize a.1}
  let B (m : ℕ) : Set (MarkRow T) := (fun a => a.1 b) ⁻¹' H m
  have hmB (m) : MeasurableSet (B m) := ((measurable_pi_apply b).comp measurable_fst) MeasurableSet.of_discrete
  have hB (m) : μ (B m) = ν (H m) :=
    ((measurePreserving_eval (fun s => (spineStepPMF p r v hp htr.pos htr.right_pos htr.mulVec_eq s).toMeasure) b).comp
      measurePreserving_fst).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet
  let C (m : ℕ) : Fin (k+1) → Set (MarkRow T) := Fin.snoc (fun i => guideEvent (g i)) (B m)
  let E (m : ℕ) := Set.univ.pi (C m)
  let blockLaw := Measure.pi (fun _ : Fin (k+1) => μ)
  have hmE (m) : MeasurableSet (E m) := by
    apply MeasurableSet.pi Set.countable_univ
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [C, Fin.snoc_last] using hmB m
    · simp only [C, Fin.snoc_castSucc]
      exact measurable_fst (MeasurableSet.of_discrete (s := {a : T → Pop T × T | ∀ s, (a s).2 = g j s}))
  let δ := ∏ i, μ (guideEvent (g i))
  have hδ : δ ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    rw [show μ (guideEvent (g i)) = _ from measure_guideEvent hp htr _]
    exact prod_ne_zero_iff.mpr fun s _ => ENNReal.ofReal_ne_zero_iff.mpr (hg i s)
  have hE (m) : blockLaw (E m) = δ * ν (H m) := by
    rw [show blockLaw (E m) = _ from Measure.pi_pi _ _, Fin.prod_univ_castSucc]
    simp only [C, Fin.snoc_castSucc, Fin.snoc_last, hB, δ]
  have htail : ∑' m, ν (H m) = ⊤ := marked_tail_diverges hp htr b hb (le_max_left ..)
    (one_lt_pow₀ hr (Nat.succ_ne_zero k))
  have hhit := ae_hits_block blockLaw E hmE (by simp_rw [hE]; rw [ENNReal.tsum_mul_left, htail, ENNReal.mul_top hδ])
  have hraw := (preserve_consecutiveBlocks μ (Nat.succ_pos k)).quasiMeasurePreserving.ae hhit
  have hm : MeasurableSet {ω | ∃ n, K < perronMartingale (spineZ z) r v n ω} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_markedW z r v n)
  apply (mem_ae_iff_prob_eq_one hm).mp
  apply (ae_map_iff measurable_spineArrays.aemeasurable hm).mpr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hraw] with q hq
  obtain ⟨m,hm⟩ := hq
  let n := m*(k+1)
  let ω := spineArrays q
  have hguide (i : Fin k) (s : T) : (ω.2.1 (n+i) s).2 = g i s := by
    have hh := hm i.castSucc (Set.mem_univ _)
    change consecutiveBlocks (k+1) q.2 m i.castSucc ∈ C m i.castSucc at hh
    simp only [C, Fin.snoc_castSucc] at hh
    exact hh s
  have htype := hpath ω n hguide (hD _)
  have hh := hm (Fin.last k) (Set.mem_univ _)
  change consecutiveBlocks (k+1) q.2 m (Fin.last k) ∈ C m (Fin.last k) at hh
  simp only [C, Fin.snoc_last] at hh
  let c := (ω.2.1 (n+k) b).1
  change A*β^m < offspringSize c at hh
  have hw : offspringSize c*d ≤ ∑ t, (spineZ z (n+k+1) ω t : ℝ)*v t := by
    rw [offspringSize, sum_mul]
    apply sum_le_sum
    intro t _
    have hc : c t ≤ spineZ z (n+k+1) ω t := by
      simp only [spineZ, htype, c]
      omega
    exact mul_le_mul (by exact_mod_cast hc) (inf'_le v (mem_univ t)) hd.le (Nat.cast_nonneg _)
  refine ⟨n+k+1,(lt_div_iff₀ (pow_pos htr.pos _)).mpr (lt_of_lt_of_le ?_ hw)⟩
  have he : r^(n+k+1) = r^(k+1)*β^m := by
    rw [show n+k+1 = (k+1)+(k+1)*m by dsimp [n]; rw [Nat.mul_comm m]; omega, pow_add, pow_mul]
  rw [he, ← mul_assoc]
  have hKA : K*r^(k+1) ≤ A*d := (div_le_iff₀ hd).mp (le_max_right ..)
  calc _ ≤ (A*d)*β^m := mul_le_mul_of_nonneg_right hKA (pow_nonneg (pow_pos htr.pos _).le _)
       _ = (A*β^m)*d := by ring
       _ < _ := mul_lt_mul_of_pos_right hh hd

private def belowThrough {Ω : Type*} (X : ℕ → Ω → ℝ) (K : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (n+1), X i ω ≤ K}

private theorem measurableSet_belowThrough {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (K : ℝ) (n : ℕ) : MeasurableSet (belowThrough X K n) := by
  unfold belowThrough
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (hm i) measurable_const

private theorem capped_change_of_measure [MeasurableSpace T] [MeasurableSingletonClass T]
    {p : T → PMF (Pop T)} (hp : HasFirstMoment p) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) {z : Pop T} (hz : z ≠ 0) (K : ℝ) (n : ℕ) :
    (htr.spineMeasure hp hz)
      (belowThrough (perronMartingale (spineZ z) r v) K n) =
    ∫⁻ ω in belowThrough (perronMartingale (gwZ z) r v) K n,
      ENNReal.ofReal (perronMartingale (gwZ z) r v n ω / ∑ t, (z t : ℝ)*v t) ∂(gwMeasure p) := by
  classical
  let S : Set (Fin (n+1) → Pop T) := {h | ∀ i, (∑ t, (h i t : ℝ)*v t)/r^(i.val) ≤ K}
  let W := perronMartingale (gwZ z) r v
  have hW := measurable_perronMartingale_gwZ z r v
  let f := fun ω => ENNReal.ofReal (W n ω / ∑ t, (z t : ℝ)*v t)
  have he := lintegral_spineZ_history hp htr hz n (S.indicator 1)
  rw [← lintegral_indicator_one (measurableSet_belowThrough (measurable_markedW z r v) K n),
    ← lintegral_indicator (measurableSet_belowThrough hW K n)]
  refine (lintegral_congr (fun ω => ?_)).trans (he.trans (lintegral_congr (fun ω => ?_)))
  · rfl
  · change f ω * S.indicator 1 (fun i => gwZ z i ω) = (belowThrough W K n).indicator f ω
    by_cases h : ω ∈ belowThrough W K n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (fun i : Fin (n+1) => gwZ z i ω) ∈ S from h)]
      exact mul_one _
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (fun i : Fin (n+1) => gwZ z i ω) ∉ S from h), mul_zero]

private theorem stopping_fatou {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℕ → Ω → ℝ} {V : ℕ → Ξ → ℝ} {Y : Ω → ℝ} {B : ℝ}
    (hW : ∀ n, Measurable (W n)) (hV : ∀ n, Measurable (V n))
    (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hB : 0 < B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (Y ω)))
    (hcap : ∀ (K : ℝ) n, Q (belowThrough V K n) =
      ∫⁻ ω in belowThrough W K n, ENNReal.ofReal (W n ω/B) ∂P)
    (hup : ∀ K : ℝ, Q {ω | ∃ n, K < V n ω} = 1) : Y =ᵐ[P] 0 := by
  let A (K : ℕ) : Set Ω := {ω | ∀ n, W n ω ≤ K}
  have hmA (K) : MeasurableSet (A K) := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (hW n) measurable_const
  have hz (K : ℕ) : ∀ᵐ ω ∂P, ω ∈ A K → ENNReal.ofReal (Y ω/B) = 0 := by
    let C := belowThrough V K
    have hmC := measurableSet_belowThrough hV (K : ℝ)
    have hant : Antitone C := fun m n h ω hω i => hω ⟨i,by omega⟩
    have hall : (⋂ n, C n) = {ω | ∃ n, (K : ℝ) < V n ω}ᶜ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt]
      exact ⟨fun h n => h n (Fin.last n),fun h _ i => h i⟩
    have hzero : Q (⋂ n, C n) = 0 := by
      rw [hall, measure_compl _ (measure_ne_top _ _), measure_univ, hup, tsub_self]
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hV n)
    have ht := tendsto_measure_iInter_atTop (fun n => (hmC n).nullMeasurableSet) hant ⟨0,measure_ne_top Q _⟩
    rw [hzero] at ht
    let f n ω := ENNReal.ofReal (W n ω/B)
    have hle n : (∫⁻ ω in A K, f n ω ∂P) ≤ Q (C n) := by
      rw [hcap]
      exact lintegral_mono_set (fun ω h i => h i)
    have hlim0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hle
    have hf := lintegral_liminf_le' (u := atTop (α := ℕ)) (μ := P.restrict (A K)) (f := f) (fun n =>
      (ENNReal.measurable_ofReal.comp ((hW n).div_const B)).aemeasurable)
    rw [hlim0.liminf_eq] at hf
    have he : (∫⁻ ω in A K, ENNReal.ofReal (Y ω/B) ∂P) = 0 := by
      refine le_antisymm (le_trans (le_of_eq (lintegral_congr_ae ?_)) hf) bot_le
      filter_upwards [ae_restrict_of_ae hlim] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.div_const B)).liminf_eq.symm
    exact (ae_restrict_iff' (hmA K)).mp ((lintegral_eq_zero_iff'
      (ENNReal.measurable_ofReal.comp_aemeasurable (hY.restrict.div_const B))).mp he)
  filter_upwards [ae_all_iff.mpr hz,hlim,hpos] with ω h hc hp
  obtain ⟨b,hb⟩ := hc.bddAbove_range
  obtain ⟨K,hK⟩ := exists_nat_ge b
  have he := h K (fun n => (hb (Set.mem_range_self n)).trans hK)
  exact le_antisymm (by simpa using (div_le_iff₀ hB).mp (ENNReal.ofReal_eq_zero.mp he)) hp

/-- Without the offspring log moment the Perron martingale limit vanishes
almost surely, for every deterministic initial population. -/
theorem perronLimit_ae_eq_zero_of_not_hasLLogLMoment {p : T → PMF (T → ℕ)} (hp : HasFirstMoment p)
    (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) (hL : ¬ HasLLogLMoment p)
    (z : T → ℕ) : perronLimit (gwZ z) (gwFiltration T) (gwMeasure p) r v =ᵐ[gwMeasure p] 0 := by
  have hgw := canonical_multitypeGW hp z
  have ht := hgw.ae_tendsto_perronMartingale htr
  by_cases hz : z = 0
  · filter_upwards [ht] with ω hω
    have hzero (n : ℕ) : gwZ z n ω = 0 := hgw.zero_absorbing_le (Nat.zero_le n) hz
    apply tendsto_nhds_unique hω
    simp [perronMartingale,hzero]
  · let : MeasurableSpace T := ⊤
    exact stopping_fatou (measurable_perronMartingale_gwZ z r v) (measurable_markedW z r v) (hgw.integrable_perronLimit htr).aemeasurable
      (hgw.ae_nonneg_perronLimit htr) (seedWeight_pos hz htr.right_pos) ht
      (capped_change_of_measure hp htr hz) (spineMeasure_exists_perronMartingale_gt hp hM htr hr hL hz)

/-- For a primitive supercritical process with a nonzero initial population,
the log moment, nondegeneracy, preservation of mean reproductive value, and
identification of the zero-limit mass with extinction are equivalent. -/
theorem kesten_stigum_multitype_iff {p : T → PMF (T → ℕ)} (hp : HasFirstMoment p)
    (hM : (offspringMean p).IsPrimitive) {r : ℝ} {v w : T → ℝ}
    (htr : (offspringMean p).IsPerronTriple r v w) (hr : 1 < r) {z : T → ℕ} (hz : z ≠ 0) :
    let P := gwMeasure p
    let W := perronLimit (gwZ z) (gwFiltration T) P r v
    List.TFAE [HasLLogLMoment p, ¬ W =ᵐ[P] 0,
      (∫ ω, W ω ∂P) = ∑ t, (z t : ℝ)*v t,
      P.real {ω | W ω = 0} = ∏ t, extinctProb p t ^ z t] := by
  classical
  intro P W
  obtain ⟨s,hs⟩ : ∃ s, z s ≠ 0 := by by_contra! h; exact hz (funext h)
  let : Nonempty T := ⟨s⟩
  have hB := seedWeight_pos hz htr.right_pos
  have hext : (∏ t, extinctProb p t ^ z t) < 1 := by
    let f := fun t => extinctProb p t ^ z t
    have h₀ t : 0 ≤ f t := pow_nonneg ((extinctProb_mem_unitCube p).1 t) _
    have h₁ t : f t ≤ 1 := pow_le_one₀ ((extinctProb_mem_unitCube p).1 t) ((extinctProb_mem_unitCube p).2 t)
    have hle : ∏ t, f t ≤ f s := prod_le_factor (fun i _ => h₀ i) (fun i _ => h₁ i) (mem_univ s)
    exact hle.trans_lt (pow_lt_one₀ ((extinctProb_mem_unitCube p).1 s)
      (extinctProb_lt_one_of_supercritical_firstMoment hp htr hr s) hs)
  tfae_have 1 → 3 := fun h => integral_perronLimit_eq_llogL h htr hr z
  tfae_have 3 → 2 := by
    intro h he
    have hi : (∫ ω, W ω ∂P) = 0 := (integral_congr_ae he).trans (by simp)
    exact hB.ne (hi.symm.trans h)
  tfae_have 2 → 1 := by
    intro h
    by_contra hL
    exact h (perronLimit_ae_eq_zero_of_not_hasLLogLMoment hp hM htr hr hL z)
  tfae_have 1 → 4 := fun h => measureReal_perronLimit_eq_zero h hM htr hr z
  tfae_have 4 → 2 := by
    intro h he
    have ha : {ω | W ω = 0} =ᵐ[P] Set.univ := he.mono fun ω hω => by simp [hω]
    rw [measureReal_congr ha, probReal_univ] at h
    exact hext.ne h.symm
  tfae_finish

namespace GaltonWatsonExample

/-- At index `m`, a parent produces the same number of children of both types.
The extra factor `m + 1` puts the log moment at the harmonic-series threshold. -/
def collapseLitter (m : ℕ) (_ : Fin 2) : ℕ := heavyCount m * (m + 1)

/-- A two-type offspring law obtained by sampling a litter from `heavyIndexPMF`. -/
noncomputable def collapseLaw (_ : Fin 2) : PMF (Fin 2 → ℕ) := heavyIndexPMF.map collapseLitter

private theorem weighted_litter (m : ℕ) (s : Fin 2) :
    (heavyIndexPMF m).toReal * (collapseLitter m s : ℝ) =
      heavyNorm⁻¹ * (1 / ((m : ℝ) + 1)^2) := by
  rw [heavyIndexPMF_toReal, collapseLitter, Nat.cast_mul, Nat.cast_add_one,
    div_mul_eq_mul_div, ← mul_assoc, heavyWeight_mul_heavyCount]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm, heavyNorm_pos.ne']

private theorem integrable_collapseLitter (s : Fin 2) :
    Integrable (fun m => (collapseLitter m s : ℝ)) heavyIndexPMF.toMeasure := by
  rw [pmf_integrable_nonneg_iff_summable _ (fun _ => Nat.cast_nonneg _)]
  simp_rw [weighted_litter]
  apply Summable.mul_left
  simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))

private theorem measure_collapseLaw (s : Fin 2) :
    (collapseLaw s).toMeasure = heavyIndexPMF.toMeasure.map collapseLitter :=
  (PMF.toMeasure_map _ _ Measurable.of_discrete).symm

private theorem firstMoment_collapseLaw : HasFirstMoment collapseLaw := by
  intro s t
  rw [measure_collapseLaw, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (Measurable.of_discrete (f := collapseLitter)).aemeasurable]
  exact integrable_collapseLitter t

private theorem not_llogL_collapseLaw : ¬ HasLLogLMoment collapseLaw := by
  intro h
  let g := fun c : Fin 2 → ℕ => offspringSize c * Real.log (max 1 (offspringSize c))
  have hg c : 0 ≤ g c := mul_nonneg (offspringSize_nonneg c) (Real.log_nonneg (le_max_left 1 _))
  have hi := (pmf_integrable_nonneg_iff_summable (collapseLaw 0) hg).mpr
    ((h.2 0).congr (fun c => mul_assoc _ _ _))
  rw [measure_collapseLaw, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (Measurable.of_discrete (f := collapseLitter)).aemeasurable,
    pmf_integrable_nonneg_iff_summable heavyIndexPMF (f := g ∘ collapseLitter) (fun m => hg (collapseLitter m))] at hi
  let A := 2 * Real.log 2 / heavyNorm
  have hA : 0 < A := div_pos (mul_pos two_pos (Real.log_pos (by norm_num))) heavyNorm_pos
  have hsize (m) : offspringSize (collapseLitter m) = 2 * (collapseLitter m 0 : ℝ) := by
    simp only [offspringSize, Fin.sum_univ_two, collapseLitter, two_mul]
  have hlog (m : ℕ) : ((m : ℝ)+1) * Real.log 2 ≤ Real.log (max 1 (offspringSize (collapseLitter m))) := by
    have hpow : 2^(m+1) ≤ collapseLitter m 0 := by
      unfold collapseLitter heavyCount
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpow' : (2 : ℝ)^(m+1) ≤ (collapseLitter m 0 : ℝ) := by exact_mod_cast hpow
    have hbig := hpow'.trans (coord_le_offspringSize (collapseLitter m) 0)
    have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(m+1)) (hbig.trans (le_max_right 1 _))
    simpa only [Real.log_pow, Nat.cast_add_one] using hl
  have hs : Summable fun m : ℕ => A * (1 / ((m+1 : ℕ) : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg hA.le (by positivity)) _ hi
    intro m
    change _ ≤ (heavyIndexPMF m).toReal * (offspringSize (collapseLitter m) *
      Real.log (max 1 (offspringSize (collapseLitter m))))
    calc _ = 2 * (heavyNorm⁻¹ * (1 / ((m : ℝ) + 1)^2)) * (((m : ℝ)+1)*Real.log 2) := by
           dsimp [A]
           rw [Nat.cast_add_one]
           field_simp [heavyNorm_pos.ne', show (m : ℝ)+1 ≠ 0 by positivity]
         _ ≤ 2 * ((heavyIndexPMF m).toReal * (collapseLitter m 0 : ℝ)) *
             Real.log (max 1 (offspringSize (collapseLitter m))) := by
           rw [weighted_litter]
           exact mul_le_mul_of_nonneg_left (hlog m)
             (mul_nonneg two_pos.le (mul_nonneg (inv_nonneg.mpr heavyNorm_pos.le) (by positivity)))
         _ = _ := by rw [hsize]; ring
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp ((summable_mul_left_iff hA.ne').mp hs))

/-- For the symmetric two-type law the Perron root is twice the mean count of either type. -/
noncomputable def collapsePerronRoot : ℝ := 2 * ∫ m, (collapseLitter m 0 : ℝ) ∂heavyIndexPMF.toMeasure

/-- A primitive supercritical two-type law has a positive chance of survival from each type
despite almost-sure collapse of normalized reproductive value from every initial population. -/
theorem not_llogL_collapse_witness :
    HasFirstMoment collapseLaw ∧ ¬ HasLLogLMoment collapseLaw ∧
    (offspringMean collapseLaw).IsPrimitive ∧
    (offspringMean collapseLaw).IsPerronTriple collapsePerronRoot 1 (fun _ => 1/2) ∧
    1 < collapsePerronRoot ∧ (∀ s, extinctProb collapseLaw s < 1) ∧
    ∀ z : Fin 2 → ℕ, perronLimit (gwZ z) (gwFiltration (Fin 2))
      (gwMeasure collapseLaw) collapsePerronRoot 1 =ᵐ[gwMeasure collapseLaw] 0 := by
  let μ := ∫ m, (collapseLitter m 0 : ℝ) ∂heavyIndexPMF.toMeasure
  have hμ : (2 : ℝ) ≤ μ := by
    calc (2 : ℝ) = ∫ _ : ℕ, (2 : ℝ) ∂heavyIndexPMF.toMeasure := by simp
         _ ≤ _ := integral_mono (integrable_const _) (integrable_collapseLitter 0) fun m => by
           exact_mod_cast (two_le_heavyCount m).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  have hM (s t) : offspringMean collapseLaw s t = μ := by
    change (∫ c, (c t : ℝ) ∂(collapseLaw s).toMeasure) = μ
    rw [measure_collapseLaw, integral_map (Measurable.of_discrete (f := collapseLitter)).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have hpos (s t) : 0 < offspringMean collapseLaw s t := by rw [hM]; linarith
  have hp : (offspringMean collapseLaw).IsPrimitive :=
    ⟨fun s t => (hpos s t).le, 1, one_pos, by simpa only [pow_one] using hpos⟩
  have hr : 1 < collapsePerronRoot := by change 1 < 2*μ; linarith
  have htr : (offspringMean collapseLaw).IsPerronTriple collapsePerronRoot 1 (fun _ => 1/2) := by
    refine ⟨zero_lt_one.trans hr, fun _ => zero_lt_one, fun _ => by norm_num, ?_, ?_, ?_⟩
    · ext i; simp [mulVec, dotProduct, hM, collapsePerronRoot, μ, two_mul]
    · ext i; simp [vecMul, dotProduct, hM, collapsePerronRoot, μ]; ring
    · norm_num [dotProduct, Fin.sum_univ_two]
  exact ⟨firstMoment_collapseLaw, not_llogL_collapseLaw, hp, htr, hr,
    extinctProb_lt_one_of_supercritical_firstMoment firstMoment_collapseLaw htr hr,
    perronLimit_ae_eq_zero_of_not_hasLLogLMoment firstMoment_collapseLaw hp htr hr not_llogL_collapseLaw⟩

end GaltonWatsonExample

end SOA.Selection
