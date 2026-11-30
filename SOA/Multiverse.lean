import SOA.General

/-!
# Single universe, multiverse, copied-parallel worlds (Armstrong, SOA post §3.1)

The post compares three world models built from the same family of universes `V`
(`Ω = |V|` equiprobable initial conditions):

* **single universe** `φ_I`: one world, drawn from `V` with law `μ`;
* **multiverse** `φ_M`: one deterministic world containing every region `v : V`. Its observers
  are pairs `(v, o)`;
* **copied-parallel** `φ_C`: one world drawn from `V`, copied `n` times. Its observers are pairs
  `(i, o)` with `i : Fin n`.

Footnote 4xo6p3x6kky: "the cost of finding you is the same as the probability cost of
existence". In the language of `SOA.General` this is a statement about bridges. A bridge that
pays for the address of a region with the region's probability (a code of length
`-log₂ μ{v}`, i.e. `log₂ Ω` bits when `μ` is uniform), and pays `log₂ n` bits for a copy index,
turns all three models into the *same* `P_L`-weight for every history and every event. Other
bridges do not.

## Main results

* `joint_multiverseBridge`: `P_L`-weight of `h` and "my region is in `S`" under the multiverse with
  the
  region-address bridge equals the single-universe weight of `h` and "the world is in `S`",
  for every bridge `b`, measure `μ`, kernel `K`.
* `joint_copiedBridge`: the copied-parallel model with the copy-address bridge equals the single
  universe, for every event.
* `joint_freeMultiverseBridge`, `joint_freeCopiedBridge`: a bridge that does *not* pay for the
  address
  gives the multiverse (copied worlds) exactly `Ω` (`n`) times the single-universe weight.
  This is SIA's factor `Ω` from §3.1.1.
* `joint_globalCensus_of_card_eq`: a census over the whole multiverse agrees with the
  per-universe census (SSA) when every reference class has the same size;
  `joint_globalCensus_ne_example` shows that it differs otherwise (§3.1.2).
* `copiedCensus_eq`, `joint_copiedCensus`: a census over all copies of a copied-parallel world
  is the copy-address bridge applied to the per-world census, so it agrees with the single
  universe for every reference class.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Multiverse

open SOA.General

variable {V O H : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype O]

/-! ### Multiverse -/

/-- The region-address bridge: to output observer `o` of region `v` of the multiverse, name
`v` with a code of weight `μ {v}`, then run the single-universe bridge `b` in that region. -/
noncomputable def multiverseBridge (μ : Measure V) (b : Bridge V O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => μ {vo.1} * b.sel vo.1 vo.2⟩

/-- The multiverse life kernel for the history `h` followed by the observation "my region is
in `S`": the observer `(v, o)` has `o`'s life if `v ∈ S`. -/
noncomputable def regionKernel (K : O → H → ℝ≥0∞) (S : Set V) : V × O → H → ℝ≥0∞ :=
  fun vo h => S.indicator (fun _ => K vo.2 h) vo.1

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem joint_dirac_unit (b : Bridge Unit (V × O)) (K' : V × O → H → ℝ≥0∞) (h : H) :
    joint (Measure.dirac ()) b K' h Set.univ = ∑ v, ∑ o, b.sel () (v, o) * K' (v, o) h := by
  rw [joint, Measure.restrict_univ, lintegral_dirac, Fintype.sum_prod_type]

/-- **Footnote 4xo6p3x6kky.** The multiverse with the region-address bridge gives every history
and every region event exactly the single-universe weight. -/
theorem joint_multiverseBridge (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K S) h Set.univ =
      joint μ b K h S := by
  rw [joint_dirac_unit, joint, lintegral_restrict_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp only [multiverseBridge, regionKernel, Set.indicator_of_mem hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  · simp [regionKernel, Set.indicator_of_notMem hv]

/-- Hence the posterior on regions is the single-universe posterior on worlds. -/
theorem post_multiverseBridge (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K S) h Set.univ /
        joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K Set.univ) h Set.univ =
      post μ b K h S := by
  rw [joint_multiverseBridge, joint_multiverseBridge, post]

/-- A bridge that names observers of the multiverse without paying for the region address. -/
def freeMultiverseBridge (b : Bridge V O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => b.sel vo.1 vo.2⟩

/-- **SIA's factor `Ω`.** Without paying for the address, the multiverse gets `Ω` times the
single-universe weight. -/
theorem joint_freeMultiverseBridge [Nonempty V] (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (freeMultiverseBridge b) (regionKernel K S) h Set.univ =
      Fintype.card V * joint (uniform V) b K h S := by
  rw [← joint_multiverseBridge (uniform V) b K h S, joint_dirac_unit, joint_dirac_unit,
    Finset.mul_sum]
  have hc : (Fintype.card V : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) (by simp)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [freeMultiverseBridge, multiverseBridge, uniform_singleton]
  rw [← mul_assoc, ← mul_assoc, hc, one_mul]

/-! ### Copied-parallel worlds -/

/-- The copy-address bridge: name one of the `n` copies (weight `1/n`), then run `b`. -/
noncomputable def copiedBridge (n : ℕ) (b : Bridge V O) : Bridge V (Fin n × O) :=
  ⟨fun v io => (n : ℝ≥0∞)⁻¹ * b.sel v io.2⟩

/-- Every copy of `o` lives `o`'s life. -/
def copyKernel (n : ℕ) (K : O → H → ℝ≥0∞) : Fin n × O → H → ℝ≥0∞ := fun io h => K io.2 h

omit [Fintype V] [MeasurableSingletonClass V] in
/-- The copied-parallel model with the copy-address bridge is the single universe, for every
event. -/
theorem joint_copiedBridge (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (b : Bridge V O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set V) :
    joint μ (copiedBridge n b) (copyKernel n K) h E = joint μ b K h E := by
  unfold joint
  congr 1
  funext v
  rw [Fintype.sum_prod_type]
  simp only [copiedBridge, copyKernel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn) (by simp), one_mul]

/-- Copies named for free. -/
def freeCopiedBridge (n : ℕ) (b : Bridge V O) : Bridge V (Fin n × O) :=
  ⟨fun v io => b.sel v io.2⟩

omit [Fintype V] [MeasurableSingletonClass V] in
/-- **SIA's factor for copies.** -/
theorem joint_freeCopiedBridge (μ : Measure V) (n : ℕ) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set V) :
    joint μ (freeCopiedBridge n b) (copyKernel n K) h E = n * joint μ b K h E := by
  unfold joint
  rw [← lintegral_const_mul' _ _ (by simp)]
  congr 1
  funext v
  rw [Fintype.sum_prod_type]
  simp only [freeCopiedBridge, copyKernel, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### Censuses -/

variable [DecidableEq O]

/-- Census over the whole multiverse: list every reference-class member of every region and
pick one uniformly. -/
noncomputable def globalCensus (R : V → Finset O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => if vo.2 ∈ R vo.1 then ((∑ v, (R v).card : ℕ) : ℝ≥0∞)⁻¹ else 0⟩

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype O] [DecidableEq O] in
theorem sum_card_of_card_eq (R : V → Finset O) {r : ℕ} (hR : ∀ v, (R v).card = r) :
    (∑ v, (R v).card : ℕ) = Fintype.card V * r := by
  simp [hR, Finset.card_univ]

/-- **§3.1.2, constant reference classes.** If every region's reference class has the same
number `r` of members, the global census of the multiverse is the single-universe census
(SSA) with uniform prior. -/
theorem joint_globalCensus_of_card_eq [Nonempty V] (R : V → Finset O) {r : ℕ}
    (hR : ∀ v, (R v).card = r) (K : O → H → ℝ≥0∞) (h : H) (S : Set V) :
    joint (Measure.dirac ()) (globalCensus R) (regionKernel K S) h Set.univ =
      joint (uniform V) (censusBridge R) K h S := by
  rw [← joint_multiverseBridge (uniform V) (censusBridge R) K h S, joint_dirac_unit,
      joint_dirac_unit]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun o _ => ?_
  simp only [globalCensus, multiverseBridge, censusBridge, uniform_singleton]
  rw [sum_card_of_card_eq R hR, hR]
  split_ifs
  · rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  · rw [mul_zero]

/-- **§3.1.2, varying reference classes: the global census differs.** Two regions; observer
`false` is in both reference classes, observer `true` only in region `true`'s. For the history
that only `false` can have, the per-universe census gives weight `3/4`, the global census
`2/3`. -/
theorem joint_globalCensus_ne_example :
    let R : Bool → Finset Bool := fun v => if v then {false, true} else {false}
    let K : Bool → Unit → ℝ≥0∞ := fun o _ => if o then 0 else 1
    joint (Measure.dirac ()) (globalCensus R) (regionKernel K Set.univ) () Set.univ ≠
      joint (uniform Bool) (censusBridge R) K () Set.univ := by
  intro R K
  rw [← joint_multiverseBridge (uniform Bool) (censusBridge R) K () Set.univ, joint_dirac_unit,
    joint_dirac_unit]
  suffices hne : (3⁻¹ + 3⁻¹ : ℝ≥0∞) ≠ 2⁻¹ * 2⁻¹ + 2⁻¹ by
    simpa [R, K, globalCensus, multiverseBridge, censusBridge, uniform_singleton, regionKernel]
      using hne
  intro heq
  have := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
    ENNReal.toReal_mul] at this
  norm_num [ENNReal.toReal_inv] at this

/-- A census over all `n` copies of a copied-parallel world (reference class `Fin n × R v`). -/
noncomputable def copiedCensus (n : ℕ) (R : V → Finset O) : Bridge V (Fin n × O) :=
  censusBridge fun v => (Finset.univ : Finset (Fin n)) ×ˢ R v

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype O] in
/-- A census over all copies *is* the copy-address bridge applied to the per-world census. -/
theorem copiedCensus_eq (n : ℕ) (R : V → Finset O) :
    copiedCensus n R = copiedBridge n (censusBridge R) := by
  simp only [copiedCensus, copiedBridge, censusBridge, Bridge.mk.injEq]
  funext v io
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  split_ifs
  · rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  · rw [mul_zero]

omit [Fintype V] [MeasurableSingletonClass V] in
/-- So the copied-parallel census agrees with the single universe for every reference class:
copying multiplies every reference class by `n` and divides by `n` again. -/
theorem joint_copiedCensus (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (R : V → Finset O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set V) :
    joint μ (copiedCensus n R) (copyKernel n K) h E = joint μ (censusBridge R) K h E := by
  rw [copiedCensus_eq, joint_copiedBridge μ hn]


/-! ### Deprecated names -/

@[deprecated joint_multiverseBridge (since := "2026-11-30")]
alias joint_multiverse := joint_multiverseBridge
@[deprecated post_multiverseBridge (since := "2026-11-30")]
alias post_multiverse := post_multiverseBridge
@[deprecated joint_freeMultiverseBridge (since := "2026-11-30")]
alias joint_multiverse_free := joint_freeMultiverseBridge
@[deprecated joint_copiedBridge (since := "2026-11-30")]
alias joint_copied := joint_copiedBridge
@[deprecated joint_freeCopiedBridge (since := "2026-11-30")]
alias joint_copied_free := joint_freeCopiedBridge
@[deprecated joint_copiedCensus (since := "2026-11-30")]
alias joint_copied_census := joint_copiedCensus
@[deprecated joint_globalCensus_ne_example (since := "2026-11-30")]
alias globalCensus_ne_example := joint_globalCensus_ne_example

end SOA.Multiverse
