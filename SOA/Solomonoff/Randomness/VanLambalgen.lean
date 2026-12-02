import SOA.Solomonoff.Randomness.Test
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-!
# Van Lambalgen's theorem for fair-coin tapes

## Main definitions

* `RelMLTest α` enumerates rectangles specified by finite words on both tapes. Its measure
  bound applies to `sectionSet` at oracle `α`.
* `IsMLRandomRel α β` means that `β` passes every Martin-Löf test relative to `α`.
* `interleave` places the first tape's bits at even positions and the second tape's at odd positions.

## Main results

* `RelMLTest.trim` preserves the open sets at the designated oracle and bounds every oracle
  section. Along each branch, accepted words persist through every subsequent stage.
* `isMLRandom_interleave_iff` characterizes joint randomness by randomness of the first tape
  and relative randomness of the second. Under `interleave`, the mass of a joint test level is
  the integral of its section masses. At level `2j + k + 1`, the oracles whose section has mass
  exceeding `2⁻ʲ` have measure at most `2⁻⁽ᵏ⁺ʲ⁺¹⁾`. Summing over `j` gives the oracle test.

## References

* M. van Lambalgen, *Random sequences*, Universiteit van Amsterdam (1987).
* A. Nies, *Computability and Randomness*, Oxford University Press (2009).
-/

namespace SOA.Solomonoff

open MeasureTheory Set
open scoped ENNReal

abbrev OracleRelation := ℕ × List Bool × List Bool → Prop

/-- Target words enumerated using a prefix of the oracle. -/
def sectionSet (R : OracleRelation) (α : Tape) (n : ℕ) : Set (List Bool) :=
  {σ | ∃ τ, α.take τ.length = τ ∧ R (n, τ, σ)}

private theorem section_iff {R : OracleRelation} {α : Tape} {n : ℕ} {σ : List Bool} :
    σ ∈ sectionSet R α n ↔ ∃ j, R (n, α.take j, σ) :=
  ⟨fun ⟨τ, h, hr⟩ => ⟨τ.length, by rw [h]; exact hr⟩, fun ⟨j, h⟩ => ⟨_, by simp, h⟩⟩

/-- A uniformly enumerable family of rectangles with a measure bound at oracle `α`. -/
structure RelMLTest (α : Tape) where
  R : OracleRelation
  re : REPred R
  measure_le : ∀ n, tapeMeasure (cover (sectionSet R α n)) ≤ 2⁻¹ ^ n

/-- No Martin-Löf test relative to `α` captures `β` at all levels. -/
def IsMLRandomRel (α β : Tape) : Prop :=
  ∀ T : RelMLTest α, ¬ ∀ n, β ∈ cover (sectionSet T.R α n)

private theorem re_of_test {A : Type} [Primcodable A] {p : A → Bool} (hp : Computable p) :
    REPred fun a => p a = true :=
  (rePred_exists_nat (f := fun a _ => p a) (hp.comp Computable.fst).to₂).of_eq fun _ => by simp

private def ignoreOracle (T : MLTest tapeMeasure) (α : Tape) : RelMLTest α where
  R a := a.2.2 ∈ T.S a.1
  re := by
    have h := primrec_reStage T.re
    exact (rePred_exists_nat (f := fun (a : ℕ × List Bool × List Bool) j =>
      reStage T.re j (a.1, a.2.2)) (by computable_tac)).of_eq fun _ => exists_reStage_iff
  measure_le n := by
    have he : sectionSet (fun a => a.2.2 ∈ T.S a.1) α n = T.S n := by ext; simp [section_iff]
    rw [he]; exact T.measure_le n

/-- A tape that is Martin-Löf random relative to an oracle is fair-coin Martin-Löf random. -/
theorem IsMLRandomRel.random {α β : Tape} (h : IsMLRandomRel α β) : IsMLRandom tapeMeasure β := by
  intro T hf
  apply h (ignoreOracle T α)
  intro n
  exact cover_mono (fun σ hσ => section_iff.mpr ⟨0, hσ⟩) (T.mem_failSet.mp hf n)

/-- For a computable oracle, relative Martin-Löf randomness coincides with fair-coin randomness. -/
theorem isMLRandomRel_iff_of_computable {α : Tape} (hα : Computable α) (β : Tape) :
    IsMLRandomRel α β ↔ IsMLRandom tapeMeasure β := by
  refine ⟨IsMLRandomRel.random, fun h T => h ⟨sectionSet T.R α, ?_, T.measure_le⟩ ∘
    (fun hf => mem_iInter.mpr hf)⟩
  have ht := Tape.computable_take hα
  have hr := primrec_reStage T.re
  apply (rePred_exists_nat (f := fun (a : ℕ × List Bool) j =>
    reStage T.re j.unpair.1 (a.1, α.take j.unpair.2, a.2)) (by computable_tac)).of_eq
  intro a
  rw [section_iff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨_, of_reStage hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨s, hs⟩ := exists_reStage (hp := T.re) hj
    exact ⟨Nat.pair s j, by simpa using hs⟩

/-- The test formed from an oracle’s own prefixes captures that oracle at every level. -/
theorem not_isMLRandomRel_self (α : Tape) : ¬ IsMLRandomRel α α := by
  let R : OracleRelation := fun a => a.2.1.length = a.1 ∧ a.2.2 = a.2.1
  have he (n : ℕ) : sectionSet R α n = {α.take n} := by
    ext σ
    simp [section_iff, R]
  let T : RelMLTest α := ⟨R, (re_of_test (p := fun a => decide (R a)) (by computable_tac [R])).of_eq
    (fun _ => by simp), fun n => by simp [he, cover, tapeMeasure_cyl]⟩
  exact fun h => h T (fun n => by
    change α ∈ cover (sectionSet R α n)
    simpa [he, cover] using α.mem_cyl_take n)

/-- Interleaving reads the first tape at even indices and the second tape at odd indices. -/
def interleave : Tape × Tape ≃ Tape where
  toFun p i := if i % 2 = 0 then p.1 (i / 2) else p.2 (i / 2)
  invFun ω := (fun i => ω (2 * i), fun i => ω (2 * i + 1))
  left_inv := by rintro ⟨a, b⟩; ext i <;> simp; congr 1; omega
  right_inv := by intro ω; funext i; dsimp only; split <;> congr 1 <;> omega

@[simp] theorem interleave_even (p : Tape × Tape) (j : ℕ) : interleave p (2 * j) = p.1 j := by
  simp [interleave]

@[simp] theorem interleave_odd (p : Tape × Tape) (j : ℕ) : interleave p (2 * j + 1) = p.2 j := by
  simp [interleave, show (2 * j + 1)/2 = j by omega]

private def halfWord (b : ℕ) (w : List Bool) : List Bool :=
  (List.range ((w.length + 1 - b) / 2)).map fun j => w.getD (2 * j + b) false

private theorem halfWord_take (p : Tape × Tape) (m : ℕ) (b : ℕ) (hb : b ≤ 1) :
    halfWord b ((interleave p).take m) = (if b = 0 then p.1 else p.2).take ((m + 1 - b)/2) := by
  apply List.ext_getElem (by simp [halfWord])
  intro j hj _
  have hi : 2 * j + b < m := by simp [halfWord] at hj; omega
  interval_cases b <;> simp_all [halfWord, List.getD_eq_getElem?_getD]

private theorem preimage_cyl_interleave (w : List Bool) :
    interleave ⁻¹' cyl w = cyl (halfWord 0 w) ×ˢ cyl (halfWord 1 w) := by
  ext p
  change (interleave p).take w.length = w ↔
    p.1.take (halfWord 0 w).length = _ ∧ p.2.take (halfWord 1 w).length = _
  constructor
  · intro h
    constructor
    · have he := halfWord_take p w.length 0 (by decide)
      rw [h] at he
      simpa [halfWord] using he.symm
    · have he := halfWord_take p w.length 1 (by decide)
      rw [h] at he
      simpa [halfWord] using he.symm
  · rintro ⟨h₀, h₁⟩
    apply Tape.take_eq_iff.mpr ⟨rfl, ?_⟩
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hj : i/2 < (halfWord 0 w).length := by simp [halfWord]; omega
      have he := (Tape.take_eq_iff.mp h₀).2 _ hj
      simp only [interleave, Equiv.coe_fn_mk, h, ite_true]
      simpa [halfWord, List.getD_eq_getElem?_getD, show 2 * (i/2) = i by omega, hi] using he
    · have hj : i/2 < (halfWord 1 w).length := by simp [halfWord]; omega
      have he := (Tape.take_eq_iff.mp h₁).2 _ hj
      simp only [interleave, Equiv.coe_fn_mk, h, one_ne_zero, ite_false]
      simpa [halfWord, List.getD_eq_getElem?_getD, show 2 * (i/2) + 1 = i by omega, hi] using he

/-- Interleaving two independent fair-coin tapes gives a fair-coin tape. -/
theorem measurePreserving_interleave :
    MeasurePreserving interleave (tapeMeasure.prod tapeMeasure) tapeMeasure := by
  have hm : Measurable interleave := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : Tape × Tape => if i % 2 = 0 then p.1 (i/2) else p.2 (i/2))
    split <;> fun_prop
  refine ⟨hm, measure_ext_of_cyl fun w => ?_⟩
  rw [Measure.map_apply hm (isOpen_cyl _).measurableSet, preimage_cyl_interleave,
    Measure.prod_prod, tapeMeasure_cyl, tapeMeasure_cyl, tapeMeasure_cyl, ← pow_add]
  congr 1
  simp [halfWord]
  omega

namespace RelMLTest

private abbrev Words := List (List Bool)
private abbrev wordSet (L : Words) : Set (List Bool) := {w | w ∈ L}

private def maxLen (L : Words) := L.foldr (fun w m => max w.length m) 0

private theorem length_le_maxLen {w : List Bool} {L : Words} (hw : w ∈ L) : w.length ≤ maxLen L := by
  induction L with
  | nil => simp at hw
  | cons a l ih =>
    change _ ≤ max _ (maxLen l)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_max_left ..
    · exact (ih hw).trans (le_max_right ..)

/-- Enumerating at one common length counts shared extensions only once. -/
private def padded (L : Words) : Words :=
  (bitWords (maxLen L)).filter fun x => L.any fun w => decide (x.take w.length = w)

private theorem measure_finiteCover (L : Words) :
    tapeMeasure (cover (wordSet L)) = (padded L).length * (2 : ℝ≥0∞)⁻¹ ^ maxLen L := by
  let P : Set (List Bool) := {x | (L.any fun w => decide (x.take w.length = w)) = true}
  have he : cover (wordSet L) = {ω : Tape | ω.take (maxLen L) ∈ P} := by
    ext ω
    simp only [mem_cover, P, mem_ofPred_eq, List.any_eq_true, decide_eq_true_eq, wordSet]
    exact exists_congr fun w => and_congr_right fun hw => by rw [Tape.take_take ω (length_le_maxLen hw)]
  rw [he, tapeMeasure_take_mem, List.countP_eq_length_filter]
  simp only [P, mem_ofPred_eq, Bool.decide_eq_true, padded]

private def fits (n : ℕ) (L : Words) : Bool :=
  decide ((padded L).length * 2 ^ n ≤ 2 ^ maxLen L)

private theorem primrec_fits : Primrec₂ fits := by
  primrec_tac [fits, padded, maxLen, primrec_bitWords]

private theorem fits_iff (n : ℕ) (L : Words) :
    fits n L = true ↔ tapeMeasure (cover (wordSet L)) ≤ 2⁻¹ ^ n := by
  rw [measure_finiteCover, fits, decide_eq_true_eq]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, inv_pow]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Iff.rfl

private noncomputable def raw {R : OracleRelation} (hR : REPred R) (n : ℕ) (τ : List Bool) : Words :=
  ((List.range (τ.length + 1)).flatMap bitWords).filter fun σ =>
    (List.range (τ.length + 1)).any fun j => reStage hR τ.length (n, τ.take j, σ)

private theorem raw_take {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) (s : ℕ) (w : List Bool) :
    w ∈ raw hr n (γ.take s) ↔ w.length ≤ s ∧ ∃ j ≤ s, reStage hr s (n, γ.take j, w) := by
  simp [raw]
  intro _
  exact exists_congr fun j => and_congr_right fun hj => by rw [Tape.take_take γ hj]

private theorem raw_mono {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) :
    Monotone fun s => wordSet (raw hr n (γ.take s)) := by
  intro s t h w hw
  obtain ⟨hl, j, hj, he⟩ := (raw_take ..).mp hw
  exact (raw_take ..).mpr ⟨hl.trans h, j, hj.trans h, reStage_mono h he⟩

private theorem section_raw {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) (w : List Bool) :
    w ∈ sectionSet R γ n ↔ ∃ s, w ∈ raw hr n (γ.take s) := by
  rw [section_iff]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨t, ht⟩ := exists_reStage (hp := hr) hj
    exact ⟨max w.length (max j t), (raw_take ..).mpr ⟨by omega, j, by omega, reStage_mono (by omega) ht⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨_, j, _, hj⟩ := (raw_take ..).mp hs
    exact ⟨j, of_reStage hj⟩

private theorem measure_section_sup {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) :
    tapeMeasure (cover (sectionSet R γ n)) =
      ⨆ s, tapeMeasure (cover (wordSet (raw hr n (γ.take s)))) := by
  have he : cover (sectionSet R γ n) = ⋃ s, cover (wordSet (raw hr n (γ.take s))) := by
    ext ω
    simp only [mem_cover, section_raw hr, mem_iUnion, wordSet, mem_ofPred_eq]
    aesop
  rw [he]
  exact (show Monotone (fun s => cover (wordSet (raw hr n (γ.take s)))) from
    fun s t h => cover_mono (raw_mono hr n γ h)).measure_iUnion

private def greedy (n : ℕ) (A W : Words) : Words :=
  W.foldl (fun L w => if fits n (L ++ [w]) then L ++ [w] else L) A

private theorem greedy_bounds (n : ℕ) (A W : Words) :
    A ⊆ greedy n A W ∧ greedy n A W ⊆ A ++ W ∧
      (fits n A → fits n (greedy n A W)) := by
  induction W generalizing A with
  | nil => simp [greedy]
  | cons w W ih =>
    change _ ⊆ greedy n _ W ∧ greedy n _ W ⊆ _ ∧ (_ → fits n (greedy n _ W))
    dsimp only
    split
    · rename_i h
      obtain ⟨ha, hb, hc⟩ := ih (A ++ [w])
      exact ⟨fun _ hx => ha (List.mem_append_left _ hx), fun x hx => by
        have := hb hx; simp only [List.mem_append, List.mem_cons] at *; tauto,
        fun _ => hc h⟩
    · obtain ⟨ha, hb, hc⟩ := ih A
      exact ⟨ha, fun x hx => by have := hb hx; simp only [List.mem_append, List.mem_cons] at *; tauto, hc⟩

private theorem greedy_accepts (n : ℕ) (S : Set (List Bool))
    (hs : tapeMeasure (cover S) ≤ 2⁻¹ ^ n) (A W : Words)
    (ha : wordSet A ⊆ S) (hw : wordSet W ⊆ S) : W ⊆ greedy n A W := by
  induction W generalizing A with
  | nil => simp
  | cons w W ih =>
    have h : wordSet (A ++ [w]) ⊆ S := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ha h
      · obtain rfl := List.mem_singleton.mp h
        exact hw (by simp)
    have hf := (fits_iff n (A ++ [w])).mpr ((measure_mono (cover_mono h)).trans hs)
    change _ ⊆ greedy n (if fits n (A ++ [w]) then _ else _) W
    simp only [hf, ite_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (greedy_bounds n (A ++ [x]) W).1 (by simp)
    · exact ih _ h (fun y hy => hw (List.mem_cons_of_mem _ hy)) hx

/-- At each oracle extension, inherit all earlier admissions before trying new words. -/
noncomputable def accepted {R : OracleRelation} (hr : REPred R) (n : ℕ) (τ : List Bool) : Words :=
  τ.reverseRecOn (motive := fun _ => Words) [] fun u b A => greedy n A (raw hr n (u ++ [b]))

private theorem primrec_accepted {R : OracleRelation} (hr : REPred R) : Primrec₂ (accepted hr) := by
  have hraw : Primrec₂ (raw hr) := by primrec_tac [raw, primrec_bitWords, primrec_reStage hr]
  let run (a : ℕ × List Bool) (j : ℕ) : Words := Nat.rec (motive := fun _ => Words) ([] : Words)
    (fun i A => greedy a.1 A (raw hr a.1 (a.2.take (i + 1)))) j
  have hc : Primrec fun a : ℕ × List Bool => run a a.2.length := by
    apply Primrec.nat_rec' (h := fun (a : ℕ × List Bool) (q : ℕ × Words) =>
      greedy a.1 q.2 (raw hr a.1 (a.2.take (q.1 + 1)))) (Primrec.list_length.comp Primrec.snd) (Primrec.const [])
    primrec_tac [greedy, primrec_fits, hraw]
  apply hc.of_eq
  intro a
  have he (j : ℕ) (hj : j ≤ a.2.length) : run a j = accepted hr a.1 (a.2.take j) := by
    induction j with
    | zero => simp [run, accepted]
    | succ j ih =>
      change greedy _ (run a j) _ = _
      rw [ih (by omega), List.take_succ_eq_append_getElem (by omega : j < a.2.length)]
      simp only [accepted, List.reverseRecOn_concat]
  simpa using he a.2.length le_rfl

private theorem accepted_take {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) (s : ℕ) :
    accepted hr n (γ.take (s + 1)) =
      greedy n (accepted hr n (γ.take s)) (raw hr n (γ.take (s + 1))) := by
  simp [Tape.take_succ, accepted]

private theorem accepted_sound {R : OracleRelation} (hr : REPred R) (n : ℕ) (γ : Tape) (s : ℕ) :
    wordSet (accepted hr n (γ.take s)) ⊆ sectionSet R γ n := by
  induction s with
  | zero => simp [Tape.take, accepted, wordSet]
  | succ s ih =>
    rw [accepted_take]
    intro w hw
    rcases List.mem_append.mp ((greedy_bounds ..).2.1 hw) with h | h
    · exact ih h
    · exact (section_raw ..).mpr ⟨_, h⟩

/-- Uniformize any oracle test, preserving every level at its designated oracle. -/
theorem trim {α : Tape} (T : RelMLTest α) :
    ∃ R' : OracleRelation, REPred R' ∧
      (∀ γ n, tapeMeasure (cover (sectionSet R' γ n)) ≤ 2⁻¹ ^ n) ∧
      ∀ n, cover (sectionSet R' α n) = cover (sectionSet T.R α n) := by
  let R' : OracleRelation := fun a => a.2.2 ∈ accepted T.re a.1 a.2.1
  have hc := primrec_accepted T.re
  refine ⟨R', (re_of_test (p := fun a => (accepted T.re a.1 a.2.1).any fun w => decide (w = a.2.2))
    (by computable_tac)).of_eq (fun _ => by simp [R']), ?_, ?_⟩
  · intro γ n
    let A := fun s => wordSet (accepted T.re n (γ.take s))
    have mono : Monotone A := monotone_nat_of_le_succ fun s => by
      dsimp only [A]; rw [accepted_take]; exact (greedy_bounds ..).1
    have hb (s : ℕ) : fits n (accepted T.re n (γ.take s)) := by
      induction s with
      | zero => simp [Tape.take, accepted, fits, padded, maxLen, bitWords]
      | succ s ih => rw [accepted_take]; exact (greedy_bounds ..).2.2 ih
    have he : cover (sectionSet R' γ n) = ⋃ s, cover (A s) := by
      ext ω
      simp only [mem_cover, section_iff, mem_iUnion, R', A, wordSet, mem_ofPred_eq]
      aesop
    have hm : Monotone fun s => cover (A s) := fun _ _ h => cover_mono (mono h)
    rw [he, hm.measure_iUnion]
    exact iSup_le fun s => (fits_iff ..).mp (hb s)
  · intro n
    congr 1
    ext w
    constructor
    · intro h
      obtain ⟨s, hs⟩ := section_iff.mp h
      exact accepted_sound T.re n α s hs
    · intro h
      obtain ⟨s, hs⟩ := (section_raw ..).mp h
      apply section_iff.mpr
      refine ⟨s + 1, ?_⟩
      change w ∈ accepted T.re n (α.take (s + 1))
      rw [accepted_take]
      exact greedy_accepts n _ (T.measure_le n) _ _ (accepted_sound ..)
        (fun u hu => (section_raw ..).mpr ⟨_, hu⟩) (raw_mono T.re n α (Nat.le_succ s) hs)

end RelMLTest

private theorem take_min (α : Tape) (m j : ℕ) : (α.take m).take j = α.take (min j m) := by
  rcases le_total j m with h | h
  · rw [min_eq_left h, Tape.take_take _ h]
  · rw [min_eq_right h, List.take_of_length_le (by simpa using h)]

/-- Read all finite rectangles from one interleaved word. -/
private def jointWords (R : OracleRelation) (n : ℕ) : Set (List Bool) :=
  {w | ∃ j l, R (n, (halfWord 0 w).take j, (halfWord 1 w).take l)}

private theorem re_jointWords {R : OracleRelation} (hr : REPred R) :
    REPred fun a : ℕ × List Bool => a.2 ∈ jointWords R a.1 := by
  have hc := primrec_reStage hr
  apply (rePred_exists_nat (f := fun (a : ℕ × List Bool) s => reStage hr s.unpair.1
    (a.1, (halfWord 0 a.2).take s.unpair.2.unpair.1, (halfWord 1 a.2).take s.unpair.2.unpair.2))
    (by computable_tac [halfWord])).of_eq
  intro a
  constructor
  · rintro ⟨s, hs⟩; exact ⟨_, _, of_reStage hs⟩
  · rintro ⟨j, l, h⟩
    obtain ⟨s, hs⟩ := exists_reStage (hp := hr) h
    exact ⟨Nat.pair s (Nat.pair j l), by simpa using hs⟩

private theorem mem_joint (R : OracleRelation) (n : ℕ) (p : Tape × Tape) :
    interleave p ∈ cover (jointWords R n) ↔ p.2 ∈ cover (sectionSet R p.1 n) := by
  simp only [mem_cover_iff_take, section_iff, jointWords, mem_ofPred_eq]
  constructor
  · rintro ⟨m, j, l, h⟩
    simp only [halfWord_take p m 0 (by decide), halfWord_take p m 1 (by decide), ite_true,
      one_ne_zero, ite_false, take_min] at h
    exact ⟨_, _, h⟩
  · rintro ⟨l, j, h⟩
    let m := 2 * max j l
    refine ⟨m, j, l, ?_⟩
    simp only [halfWord_take p m 0 (by decide), halfWord_take p m 1 (by decide), ite_true,
      one_ne_zero, ite_false, Tape.take_take _ (show j ≤ (m + 1 - 0)/2 by dsimp [m]; omega),
      Tape.take_take _ (show l ≤ (m + 1 - 1)/2 by dsimp [m]; omega)]
    exact h

private theorem section_preimage (R : OracleRelation) (n : ℕ) (γ : Tape) :
    Prod.mk γ ⁻¹' (interleave ⁻¹' cover (jointWords R n)) = cover (sectionSet R γ n) :=
  Set.ext fun β => mem_joint R n (γ, β)

/-- Tonelli's formula for the mass of an effectively open union of rectangles. -/
private theorem measure_joint (R : OracleRelation) (n : ℕ) :
    tapeMeasure (cover (jointWords R n)) = ∫⁻ γ, tapeMeasure (cover (sectionSet R γ n)) ∂tapeMeasure := by
  have hm := measurePreserving_interleave
  let E := interleave ⁻¹' cover (jointWords R n)
  have hE : MeasurableSet E := hm.measurable (measurableSet_cover _)
  rw [← hm.measure_preimage (measurableSet_cover _).nullMeasurableSet]
  change (tapeMeasure.prod tapeMeasure) E = _
  rw [← lintegral_indicator_one hE, lintegral_prod _ (measurable_one.indicator hE).aemeasurable]
  apply lintegral_congr
  intro γ
  rw [← section_preimage R n γ]
  change ∫⁻ y, (Prod.mk γ ⁻¹' E).indicator 1 y ∂tapeMeasure = tapeMeasure (Prod.mk γ ⁻¹' E)
  exact lintegral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))

open Classical in
private theorem random_components {α β : Tape} (h : IsMLRandom tapeMeasure (interleave (α, β))) :
    IsMLRandom tapeMeasure α ∧ IsMLRandomRel α β := by
  constructor
  · intro T hf
    let R : OracleRelation := fun a => a.2.1 ∈ T.S a.1
    have he (γ : Tape) (n : ℕ) : cover (sectionSet R γ n) =
        if γ ∈ cover (T.S n) then univ else ∅ := by
      ext δ
      simp [mem_cover_iff_take, section_iff, R]
    have hr : REPred R := by
      have hc := primrec_reStage T.re
      exact (rePred_exists_nat (f := fun (a : ℕ × List Bool × List Bool) j =>
        reStage T.re j (a.1, a.2.1)) (by computable_tac)).of_eq fun _ => exists_reStage_iff
    have hb (n : ℕ) : tapeMeasure (cover (jointWords R n)) ≤ 2⁻¹ ^ n := by
      rw [measure_joint]
      have hi (γ : Tape) : tapeMeasure (cover (sectionSet R γ n)) = (cover (T.S n)).indicator 1 γ := by
        by_cases hh : γ ∈ cover (T.S n) <;> simp [he, hh]
      simp_rw [hi, lintegral_indicator_one (measurableSet_cover _)]
      exact T.measure_le n
    apply h ⟨jointWords R, re_jointWords hr, hb⟩
    apply mem_iInter.mpr
    intro n
    change interleave (α, β) ∈ cover (jointWords R n)
    rw [mem_joint, he]
    simp [T.mem_failSet.mp hf n]
  · intro T hf
    obtain ⟨R, hr, hb, he⟩ := T.trim
    apply h ⟨jointWords R, re_jointWords hr, fun n => ?_⟩
    · exact mem_iInter.mpr fun n => (mem_joint ..).mpr ((he n).symm ▸ hf n)
    · rw [measure_joint]
      exact (lintegral_mono fun γ => hb γ n).trans (by simp)

/-- Pull back the cylinders of a joint test to their two component prefixes. -/
private def rectangles (T : MLTest tapeMeasure) : OracleRelation :=
  fun a => ∃ w ∈ T.S a.1, halfWord 0 w = a.2.1 ∧ halfWord 1 w = a.2.2

private theorem re_rectangles (T : MLTest tapeMeasure) : REPred (rectangles T) := by
  let word (j : ℕ) := (Encodable.decode (α := List Bool) j).getD []
  have hc := primrec_reStage T.re
  apply (rePred_exists_nat (f := fun (a : ℕ × List Bool × List Bool) s =>
    reStage T.re s.unpair.1 (a.1, word s.unpair.2) &&
      decide (halfWord 0 (word s.unpair.2) = a.2.1) && decide (halfWord 1 (word s.unpair.2) = a.2.2))
    (by computable_tac [word, halfWord])).of_eq
  intro a
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨h, h₀⟩, h₁⟩; exact ⟨_, of_reStage (hp := T.re) h, h₀, h₁⟩
  · rintro ⟨w, hw, h₀, h₁⟩
    obtain ⟨s, hs⟩ := exists_reStage (hp := T.re) (b := (a.1, w)) hw
    exact ⟨Nat.pair s (Encodable.encode w), by simpa [word] using And.intro (And.intro hs h₀) h₁⟩

private theorem section_rectangles (T : MLTest tapeMeasure) (n : ℕ) (p : Tape × Tape) :
    p.2 ∈ cover (sectionSet (rectangles T) p.1 n) ↔ interleave p ∈ cover (T.S n) := by
  rw [mem_cover, mem_cover]
  constructor
  · rintro ⟨_, ⟨_, h₀, w, hw, rfl, rfl⟩, h₁⟩
    exact ⟨w, hw, show p ∈ interleave ⁻¹' cyl w from (preimage_cyl_interleave w).symm ▸ ⟨h₀, h₁⟩⟩
  · rintro ⟨w, hw, hm⟩
    have hmem : p ∈ cyl (halfWord 0 w) ×ˢ cyl (halfWord 1 w) := preimage_cyl_interleave w ▸ hm
    exact ⟨_, ⟨_, hmem.1, w, hw, rfl, rfl⟩, hmem.2⟩

open RelMLTest

/-- Oracles where the section at level `j + (k+j+1)` exceeds `2⁻ʲ`.
A finite union of cylinders witnesses every strict overflow. -/
private def heavyWords (T : MLTest tapeMeasure) (k : ℕ) : Set (List Bool) :=
  {τ | ∃ j, fits j (raw (re_rectangles T) (j + (k + (j + 1))) τ) = false}

private theorem heavyWords_re (T : MLTest tapeMeasure) :
    REPred fun a : ℕ × List Bool => a.2 ∈ heavyWords T a.1 := by
  have hr := primrec_reStage (re_rectangles T)
  exact (rePred_exists_nat (f := fun (a : ℕ × List Bool) j =>
    !fits j (raw (re_rectangles T) (j + (a.1 + (j + 1))) a.2)) (by computable_tac [raw, primrec_bitWords, primrec_fits])
    ).of_eq fun _ => by simp [heavyWords]

private theorem cover_heavyWords (T : MLTest tapeMeasure) (k : ℕ) :
    cover (heavyWords T k) = ⋃ j : ℕ, {γ | (2 : ℝ≥0∞)⁻¹ ^ j <
      tapeMeasure (cover (sectionSet (rectangles T) γ (j + (k + (j + 1)))))} := by
  ext γ
  simp only [mem_cover_iff_take, heavyWords, mem_ofPred_eq, mem_iUnion,
    measure_section_sup (re_rectangles T), lt_iSup_iff]
  have he (n j s : ℕ) := not_congr (fits_iff j (raw (re_rectangles T) n (γ.take s)))
  simp only [Bool.not_eq_true, not_le] at he
  simp_rw [he]
  exact exists_comm

private theorem heavyTest (T : MLTest tapeMeasure) (k : ℕ) :
    tapeMeasure (cover (heavyWords T k)) ≤ 2⁻¹ ^ k := by
  let F (n : ℕ) (γ : Tape) := tapeMeasure (cover (sectionSet (rectangles T) γ n))
  have sec (n : ℕ) (γ : Tape) : Prod.mk γ ⁻¹' (interleave ⁻¹' cover (T.S n)) =
      cover (sectionSet (rectangles T) γ n) := Set.ext fun β => (section_rectangles T n (γ, β)).symm
  have hm := measurePreserving_interleave
  have hmeas (n : ℕ) : Measurable (F n) := by
    convert (measurable_measure_prodMk_left (ν := tapeMeasure) (hm.measurable (measurableSet_cover (T.S n)))) using 1
    ext1 γ; rw [sec]
  have hint (n : ℕ) : (∫⁻ γ, F n γ ∂tapeMeasure) ≤ 2⁻¹ ^ n := by
    have h := T.measure_le n
    rw [← hm.measure_preimage (measurableSet_cover _).nullMeasurableSet,
      Measure.prod_apply (hm.measurable (measurableSet_cover _))] at h
    simpa only [sec, F] using h
  have hj (j : ℕ) : tapeMeasure {γ | (2 : ℝ≥0∞)⁻¹ ^ j < F (j + (k + (j + 1))) γ} ≤ 2⁻¹ ^ (k + (j + 1)) := by
    let m := j + (k + (j + 1))
    have h := meas_ge_le_lintegral_div (μ := tapeMeasure) (hmeas m).aemeasurable
      (ε := (2 : ℝ≥0∞)⁻¹ ^ j) (pow_ne_zero _ (by simp)) (by finiteness)
    apply le_trans (b := tapeMeasure {γ | (2 : ℝ≥0∞)⁻¹ ^ j ≤ F m γ})
    · apply measure_mono
      intro γ hγ
      exact le_of_lt (show (2 : ℝ≥0∞)⁻¹ ^ j < F m γ from hγ)
    apply h.trans
    calc (∫⁻ γ, F m γ ∂tapeMeasure) / 2⁻¹ ^ j ≤ 2⁻¹ ^ m / 2⁻¹ ^ j := by gcongr; exact hint m
         _ = _ := by rw [show m = (k + (j + 1)) + j by dsimp [m]; omega, pow_add, ENNReal.mul_div_cancel_right
                       (pow_ne_zero _ (by simp)) (by finiteness)]
  rw [cover_heavyWords]
  apply (measure_iUnion_le _).trans ((tsum_le_tsum hj).trans_eq ?_)
  simp_rw [pow_add (2⁻¹ : ℝ≥0∞) k]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- Van Lambalgen's theorem for interleaving under the fair-coin measure. -/
theorem isMLRandom_interleave_iff (α β : Tape) :
    IsMLRandom tapeMeasure (interleave (α, β)) ↔
      IsMLRandom tapeMeasure α ∧ IsMLRandomRel α β := by
  refine ⟨random_components, ?_⟩
  rintro ⟨hα, hβ⟩ T hf
  let H : MLTest tapeMeasure := ⟨heavyWords T, heavyWords_re T, heavyTest T⟩
  obtain ⟨k, hk⟩ := isMLRandom_iff.mp hα H
  change α ∉ cover (heavyWords T k) at hk
  rw [cover_heavyWords] at hk
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hk
  let R : OracleRelation := fun a => rectangles T (a.1 + (k + (a.1 + 1)), a.2)
  have hr : REPred R := by
    have hc := primrec_reStage (re_rectangles T)
    exact (rePred_exists_nat (f := fun (a : ℕ × List Bool × List Bool) s =>
      reStage (re_rectangles T) s (a.1 + (k + (a.1 + 1)), a.2)) (by computable_tac)).of_eq fun _ => exists_reStage_iff
  apply hβ ⟨R, hr, hk⟩
  intro j
  exact (section_rectangles T (j + (k + (j + 1))) (α, β)).mpr (T.mem_failSet.mp hf _)

/-- Repeating each bit of a tape twice produces a tape that fails a fair-coin Martin-Löf test. -/
theorem not_isMLRandom_interleave_self (α : Tape) : ¬ IsMLRandom tapeMeasure (interleave (α, α)) :=
  fun h => not_isMLRandomRel_self α ((isMLRandom_interleave_iff α α).mp h).2

end SOA.Solomonoff

#print axioms SOA.Solomonoff.RelMLTest.trim
#print axioms SOA.Solomonoff.isMLRandom_interleave_iff
#print axioms SOA.Solomonoff.not_isMLRandom_interleave_self
#print axioms SOA.Solomonoff.isMLRandomRel_iff_of_computable
#print axioms SOA.Solomonoff.not_isMLRandomRel_self
#print axioms SOA.Solomonoff.measurePreserving_interleave
