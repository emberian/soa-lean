import SOA.Solomonoff.Measure

/-!
# `M U` is lower semicomputable

Solomonoff's semimeasure of a monotone machine can be approximated from below by a computable
increasing sequence of dyadic rationals (Zvonkin–Levin 1970): after `n` steps, count the
length-`n` inputs `p` for which `U.run p` already begins with `h`; each such input carries
probability `2⁻¹ ^ n`.

## Main definitions

* `LowerSemicomputable f`: `f : β → ℝ≥0∞` is the pointwise supremum of an increasing sequence of
  nonnegative rationals, given as numerator/denominator pairs by a computable function.
* `prefixCount U h n`: the number of length-`n` inputs on which `U` has output a word beginning
  with `h`.

## Main results

* `M_eq_iSup_prefixCount`: `M U h = ⨆ n, prefixCount U h n * 2⁻¹ ^ n`, an increasing supremum
  (`monotone_prefixCount_mul`).
* `computable_prefixCount`: `prefixCount U` is computable (Mathlib's `Computable₂`).
* `lowerSemicomputable_M`: `fun h => M U h` is lower semicomputable.
* `Computable.list_countP`: counting the elements of a computable list that pass a computable
  test is computable.
-/

open MeasureTheory Set
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Computability lemmas -/

theorem primrec_bitWords : Primrec bitWords := by
  have hg : Primrec₂ fun (_ : ℕ × List (List Bool)) (w : List Bool) => [false :: w, true :: w] :=
    (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
        (Primrec.const []))).to₂
  have hf : Primrec₂ fun (_ : ℕ) (ws : List (List Bool)) =>
      ws.flatMap fun w => [false :: w, true :: w] :=
    (Primrec.list_flatMap Primrec.snd hg).to₂
  refine (Primrec.nat_rec₁ [[]] hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Nat.rec [[]] _ n : List (List Bool)).flatMap _ = _
    rw [ih]
    rfl

private theorem rec_countP_eq {γ : Type} [Inhabited γ] (L : List γ) (p : γ → Bool) :
    ∀ k ≤ L.length,
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + _root_.cond (p (L.getI i)) 1 0) k =
        (L.take k).countP p
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < L.length := hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk', List.countP_append,
      ← rec_countP_eq L p k hk'.le]
    simp [List.getI_eq_getElem L hk', Bool.cond_eq_ite]

/-- Counting the elements of a computable list that pass a computable test is computable. -/
theorem Computable.list_countP {β γ : Type} [Primcodable β] [Primcodable γ] [Inhabited γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun b => (f b).countP (p b) := by
  have hh : Computable₂ fun (b : β) (x : ℕ × ℕ) => x.2 + _root_.cond (p b ((f b).getI x.1)) 1 0 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.cond (hp.comp Computable.fst
        (Primrec.list_getI.to_comp.comp (hf.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
        (Computable.const 1) (Computable.const 0))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hf) (Computable.const 0) hh).of_eq
    fun b => ?_
  rw [rec_countP_eq (f b) (p b) _ le_rfl, List.take_length]

/-! ### Lower semicomputability -/

/-- `f : β → ℝ≥0∞` is *lower semicomputable*: it is the pointwise supremum of an increasing
sequence of nonnegative rationals `num / den`, the pairs `(num, den)` computed by a computable
function of the argument and the stage. -/
def LowerSemicomputable {β : Type} [Primcodable β] (f : β → ℝ≥0∞) : Prop :=
  ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧
    (∀ b, Monotone fun n => ((q b n).1 : ℝ≥0∞) / (q b n).2) ∧
    ∀ b, f b = ⨆ n, ((q b n).1 : ℝ≥0∞) / (q b n).2

variable {α : Type} [Primcodable α]

/-- The number of length-`n` inputs `p` on which `U.run p` begins with `h`. -/
def prefixCount (U : MonoMachine α) (h : List α) (n : ℕ) : ℕ :=
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  (bitWords n).countP fun p => decide (h <+: U.run p)

theorem computable_prefixCount (U : MonoMachine α) : Computable₂ (prefixCount U) := by
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  have hpre : Primrec₂ fun (h l : List α) => decide (h <+: l) :=
    (Primrec.eq.decide.comp₂ Primrec₂.left
      (Primrec.list_take.comp₂ (Primrec.list_length.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
      fun h l => decide_eq_decide.2 List.prefix_iff_eq_take.symm
  have := Computable.list_countP (f := fun x : List α × ℕ => bitWords x.2)
    (p := fun x p => decide (x.1 <+: U.run p))
    (primrec_bitWords.to_comp.comp Computable.snd)
    (hpre.to_comp.comp (Computable.fst.comp Computable.fst) (U.comp.comp Computable.snd))
  exact this.of_eq fun x => rfl

/-- The tapes on which `U` has output a word beginning with `h` after reading `n` bits. -/
theorem tapeMeasure_prefix_run (U : MonoMachine α) (h : List α) (n : ℕ) :
    tapeMeasure {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} = prefixCount U h n * 2⁻¹ ^ n := by
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [tapeMeasure_take_mem]
  rfl

theorem monotone_setOf_prefix_run (U : MonoMachine α) (h : List α) :
    Monotone fun n => {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} :=
  fun _ _ hnm _ hω => hω.trans (U.run_take_prefix _ hnm)

theorem monotone_prefixCount_mul (U : MonoMachine α) (h : List α) :
    Monotone fun n => (prefixCount U h n : ℝ≥0∞) * 2⁻¹ ^ n := fun n m hnm => by
  simp only [← tapeMeasure_prefix_run]
  exact measure_mono (monotone_setOf_prefix_run U h hnm)

/-- `M U h` is the increasing limit of the dyadic approximations `prefixCount U h n * 2⁻¹ ^ n`. -/
theorem M_eq_iSup_prefixCount (U : MonoMachine α) (h : List α) :
    M U h = ⨆ n, (prefixCount U h n : ℝ≥0∞) * 2⁻¹ ^ n := by
  have hset : Produces U h = ⋃ n, {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} := by
    ext ω
    simp only [Produces, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [M, hset, (monotone_setOf_prefix_run U h).measure_iUnion]
  simp only [tapeMeasure_prefix_run]

private theorem mul_inv_two_pow_eq_div (c n : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = (c : ℝ≥0∞) / ((bitWords n).length : ℕ) := by
  rw [length_bitWords, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- **Lower semicomputability of `M`** (Zvonkin–Levin): for every monotone machine `U`, the
function `h ↦ M U h` is lower semicomputable. -/
theorem lowerSemicomputable_M (U : MonoMachine α) : LowerSemicomputable (M U) := by
  refine ⟨fun h n => (prefixCount U h n, (bitWords n).length), ?_, fun h => ?_, fun h => ?_⟩
  · exact (computable_prefixCount U).pair
      ((Computable.list_length.comp primrec_bitWords.to_comp).comp Computable.snd).to₂
  · simpa only [← mul_inv_two_pow_eq_div] using monotone_prefixCount_mul U h
  · simpa only [← mul_inv_two_pow_eq_div] using M_eq_iSup_prefixCount U h

/-! ### A worked instance -/

/-- After three input bits, four of the eight inputs make `firstBit` output `[true]`. -/
example : prefixCount firstBit [true] 3 = 4 := by decide

/-- The stage-`n` approximation of `M firstBit [true] = 1/2` is already exact at `n = 1`. -/
example : (prefixCount firstBit [true] 1 : ℝ≥0∞) * 2⁻¹ ^ 1 = M firstBit [true] := by
  rw [M_firstBit_true, show prefixCount firstBit [true] 1 = 1 by decide]
  simp

end SOA.Solomonoff
