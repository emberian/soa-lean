import SOA.Solomonoff.Decomposition
import SOA.Multiverse
open SOA.Solomonoff SOA.Solomonoff.Incubator MeasureTheory
open scoped ENNReal

namespace Audit

/-- In the composite realisation of the incubator, the observer type is (room, coin), and both
room-A observers have the history `[wake, labelA]`. -/
theorem K_A (c : Bool) : lifeKernel (incLife lateReveal) (true, c) [wake, labelA] = 1 := by
  have : Produces ((incLife lateReveal).toMono (true, c)) [wake, labelA] = Set.univ := by
    ext ω
    simp [Produces, ParamMachine.toMono, incLife, lateReveal, label]
  rw [lifeKernel, M, this, measure_univ]

/-- So `General.Exclusive` (the hypothesis of every "life history cancels" theorem) holds for
no observer at the post-label history of the real incubator machine. -/
theorem no_exclusive (o : Bool × Bool) :
    ¬ SOA.General.Exclusive (lifeKernel (incLife lateReveal)) o [wake, labelA] := by
  rintro ⟨h, -, -⟩
  by_cases ho : o = (true, true)
  · have := h (true, false) (by simp [ho])
    rw [K_A] at this
    exact one_ne_zero this
  · have := h (true, true) (Ne.symm ho)
    rw [K_A] at this
    exact one_ne_zero this

/-- The incubator machine never outputs more than three symbols, so `M` vanishes on every
history of length > 3; `universal_cond_unconstrained` needs `M D h ≠ 0`. -/
theorem M_incubator_long (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) (h : List Obs) (hl : 3 < h.length) :
    M (incubator j m k) h = 0 := by
  rw [incubator, M_eq_sum _ j m k hmk (by rintro rfl; simp at hl)]
  have hs : ∀ c s i, ¬ h <+: slotOut lateReveal c s i := by
    intro c s i hp
    have := hp.length_le
    unfold slotOut lateReveal at this
    split_ifs at this <;> (simp only [List.length_cons, List.length_nil] at this; omega)
  have hc : ∀ c s i, ¬ h <+: censusOut lateReveal c s i := by
    intro c s i hp
    have := hp.length_le
    unfold censusOut lateReveal at this
    split_ifs at this <;> (simp only [List.length_cons, List.length_nil] at this; omega)
  simp [hs, hc]

open SOA.General SOA.Multiverse in
/-- The "free" multiverse bridge is pointwise `Ω` times the address-paying one (uniform prior):
inside the multiverse they give identical conditional predictions. -/
theorem free_eq_card_mul {V O : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] (b : Bridge V O) (vo : V × O) :
    (freeMultiverseBridge b).sel () vo =
      Fintype.card V * (multiverseBridge (uniform V) b).sel () vo := by
  simp only [freeMultiverseBridge, multiverseBridge, uniform_singleton]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

open SOA.General SOA.Multiverse in
/-- And its total weight exceeds 1 (Kraft) as soon as the per-universe bridge is a full
census: two universes, one observer each, weight 1 each. -/
theorem free_total :
    ∑ vo : Bool × Unit, (freeMultiverseBridge (⟨fun _ _ => 1⟩ : Bridge Bool Unit)).sel () vo = 2 := by
  simp [freeMultiverseBridge, Fintype.sum_prod_type, one_add_one_eq_two]

end Audit
#print axioms Audit.no_exclusive
#print axioms Audit.M_incubator_long
#print axioms Audit.free_eq_card_mul
#print axioms Audit.free_total
