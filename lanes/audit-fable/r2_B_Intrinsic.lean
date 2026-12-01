import SOA.Problems.BeautySailor
import SOA.Problems.ElgaLewis

/-!
Audit check B. `BeautySailor.cred_intrinsic` ("one rule produces the split") is the census
bridge for Beauty and the location census for the Sailor: two existing rows of R2's own table,
under one English name. And "Elga = body lineage + counting" is SIA over stages.
-/

open Finset SOA SOA.Problems SOA.Problems.BeautySailor

namespace Audit

/-- The Sailor's "physical make-up" is, definitionally, the location description. -/
example : sailorIntrinsic = (location : World → Stage → Side) := rfl

/-- Beauty's "physical make-up" census is, definitionally up to `descriptionCensus_unit`, the
plain census. -/
example (o : Stage → Obs) :
    descriptionCensus (beauty o) (beauty o).memory beautyIntrinsic () =
      census (beauty o) (beauty o).memory := descriptionCensus_unit _ _

/-- `cred_intrinsic` is rows of `cred_census` and `cred_location`. -/
example :
    cred beautyLate beautyLate.memory
        (descriptionCensus beautyLate beautyLate.memory beautyIntrinsic ()) bHeads hLate = 1 / 2 ∧
      cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory beautyIntrinsic ()) bHeads hEarly
        = 1 / 2 ∧
      cred sailor sailor.memory (descriptionCensus sailor sailor.memory sailorIntrinsic .A)
        sHeads hEarly = 1 / 3 := by
  refine ⟨?_, ?_, cred_location.2.2⟩
  · rw [show descriptionCensus beautyLate beautyLate.memory beautyIntrinsic () =
      census beautyLate beautyLate.memory from descriptionCensus_unit _ _]
    exact cred_census.1
  · rw [show descriptionCensus beautyEarly beautyEarly.memory beautyIntrinsic () =
      census beautyEarly beautyEarly.memory from descriptionCensus_unit _ _]
    exact cred_census.2.1

/-- The Sailor experiment is early-label Beauty with the tails world listed twice: same threads,
same streams (both `rfl`/`decide` in R2's file). The children's streams are `[place r, setup]`
with the *same* `setup` symbol, i.e. Armstrong's "carefully symmetric histories", not his
Sailor's children. -/
example (w : World) (t : Stage) :
    stream sailor sailor.memory w t = stream beautyEarly beautyEarly.memory (collapseWorld w) t ∧
      threads sailor sailor.memory w = threads beautyEarly beautyEarly.memory (collapseWorld w) :=
  ⟨rfl, threads_sailor w⟩

/-- The opposite assignment of "make-up" is equally available and gives the opposite split:
Beauty `1/3`, Sailor `1/2`. -/
example :
    cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory location .A) bHeads hEarly = 1 / 3 ∧
      cred sailor sailor.memory (census sailor sailor.memory) sHeads hEarly = 1 / 2 :=
  ⟨cred_location.2.1, cred_census.2.2⟩

end Audit

namespace Audit.Count
open SOA.Problems.ElgaLewis

/-- R2's Elga rule (`credC … body .count address`) is SIA over stages (`Temporal.sia`) at the
three histories: the body lineage only serves to put all of a world's stages on one thread. -/
theorem countRule_eq_sia (θ : ℚ) (h1 : θ < 1) :
    countRule θ {.H} hSun = sia (lewisExp θ) {.H} hSun ∧
      countRule θ {.H} hWake = sia (lewisExp θ) {.H} hWake ∧
      countRule θ {.H} hTold = sia (lewisExp θ) {.H} hTold := by
  obtain ⟨v1, v2, v3⟩ := countRule_values θ h1
  have e : ∀ c h, stageCount (lewisExp θ) c h = stageCount (lewisExp 0) c h := fun _ _ => rfl
  have c1 : stageCount (lewisExp 0) .H hSun = 1 := by decide
  have c2 : stageCount (lewisExp 0) .T hSun = 1 := by decide
  have c3 : stageCount (lewisExp 0) .H hWake = 1 := by decide
  have c4 : stageCount (lewisExp 0) .T hWake = 2 := by decide
  have c5 : stageCount (lewisExp 0) .H hTold = 1 := by decide
  have c6 : stageCount (lewisExp 0) .T hTold = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [v1]; simp [sia, Coin.sum_eq, e, c1, c2]
  · rw [v2]; simp only [sia, Coin.sum_eq, e, c3, c4, sum_singleton, prior_heads, prior_tails]
    push_cast; congr 1 <;> ring
  · rw [v3]; simp [sia, Coin.sum_eq, e, c5, c6]

/-- R2's `L1` also has instances at histories nobody has: it requires `R E [sunday] = R E []`. -/
example (θ : ℚ) : Certain (lewisExp θ) (lewisExp θ).memory [] Obs.sunday := by
  intro c t ht _
  cases c
  · rw [threads_memory, mem_singleton] at ht; subst ht
    rw [(stream_memory θ _).1]; decide
  · rw [threads_memory, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [(stream_memory θ _).1]; decide
    · rw [(stream_memory θ _).2]; decide

end Audit.Count

#print axioms Audit.Count.countRule_eq_sia
