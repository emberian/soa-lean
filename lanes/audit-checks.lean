import SOA.ContentAddressed
import SOA.InfoCriterion
import SOA.Solomonoff.Incubator

open MeasureTheory
open scoped ENNReal

/-! C1. The "untold Sailor's child" population IS early-label Beauty (`earlyLife`), so the
label-blind pair test that rescues §1.8 applies verbatim to the untold Sailor's child. -/
namespace C1
open SOA.ContentAddressed
-- pair test alone: halfer for the untold Sailor's child
example (n : ℕ) :
    post prior (population n earlyLife) (earlyTargets n 1 0 0) (earlyLife true) headsEv = 2⁻¹ := by
  rw [earlyBeauty_mix]; simp
-- pair test as cheap as the single test: 2/5, same as told_mix at a = c
example (n : ℕ) :
    post prior (population n earlyLife) (earlyTargets n 1 1 0) (earlyLife true) headsEv = 2 / 5 := by
  rw [earlyBeauty_mix]; norm_num
-- told child with equal weights is 2/5, not 1/2
example (n : ℕ) :
    post prior (population n toldLife)
      (censusMix ![1, 1] ![select (population n toldLife) (startsWith [Signal.room true]),
        select (population n toldLife) toldPred]) (toldLife true) headsEv = 2 / 5 := by
  rw [told_mix]; norm_num
-- Literal "observers sharing my history so far" after the label: thirder for Beauty
example (n : ℕ) :
    post prior (population n lateLife) (censusTarget (population n lateLife) (lateLife true))
      (lateLife true) headsEv = 3⁻¹ := lateBeauty_full n
end C1

/-! C2. `universal_thirder_and_halfer` is the generic L-dependence theorem: universal machines
can be made to predict heads with probability tending to 1 (or anything). -/
namespace C2
open SOA.Solomonoff SOA.Solomonoff.Incubator

def certainHeads : MonoMachine Obs :=
  ⟨fun _ => [wake, labelA, heads], fun _ _ _ => List.prefix_refl _, Computable.const _⟩

theorem M_certain (h : List Obs) (hh : h <+: [wake, labelA, heads]) : M certainHeads h = 1 := by
  have : Produces certainHeads h = Set.univ := by
    ext ω; simp only [Produces, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨0, hh⟩
  rw [M, this, measure_univ]

example {U : MonoMachine Obs} (hU : Universal U) :
    (∀ n, Universal (switch n U certainHeads)) ∧
      Filter.Tendsto (fun n => cond (switch n U certainHeads) [wake, labelA] [heads])
        Filter.atTop (nhds 1) := by
  have h1 : M certainHeads [wake, labelA] = 1 := M_certain _ ⟨[heads], rfl⟩
  have h2 : cond certainHeads [wake, labelA] [heads] = 1 := by
    rw [SOA.Solomonoff.cond, h1, show [wake, labelA] ++ [heads] = [wake, labelA, heads] from rfl,
      M_certain _ (List.prefix_refl _), div_one]
  obtain ⟨a, b⟩ := universal_cond_unconstrained hU certainHeads [wake, labelA] [heads]
    (by rw [h1]; exact one_ne_zero)
  rw [h2] at b
  exact ⟨a, b⟩
end C2

/-! C3. Per-problem reading of Stuart's criterion: in Beauty "A/B given T" is the location,
which `tracking` identifies with G; it is relevant and the answer is 1/2. In the Sailor's
Child A/B is G, irrelevant under `slot`, answer 1/3. Consistent with Stuart on these bridges. -/
namespace C3
open SOA SOA.InfoCriterion
example : ¬ GIrrelevant tracking divergentLife .T ∧ labelPost tracking = 1 / 2 ∧
    GIrrelevant slot divergentLife .T ∧ labelPost slot = 1 / 3 := by
  refine ⟨tracking_not_gIrrelevant_tails _ (fun x s => by unfold divergentLife; split_ifs <;> norm_num)
    ?_ (s := true) (s' := false) (by simp [divergentLife]) (by simp [divergentLife]),
    tracking_post, slot_gIrrelevant_tails _ (fun x s => by unfold divergentLife; split_ifs <;> norm_num)
    (by rw [sum_divergentLife]; norm_num), slot_post⟩
  simp only [Fintype.sum_prod_type, mass_tails, tracking, Side.sum_eq, divergentLife]
  norm_num
end C3

#print axioms SOA.post_of_A_history
#print axioms SOA.bridge_evidence_bounded
#print axioms SOA.mix_slot_census_post
#print axioms SOA.General.mixture_exclusive
#print axioms SOA.General.diluted_tendsto_sia
#print axioms SOA.ContentAddressed.late_eq_early
#print axioms SOA.ContentAddressed.told_mix
#print axioms SOA.InfoCriterion.cond_law_slot_eq_census
#print axioms SOA.Solomonoff.Incubator.universal_thirder_and_halfer
