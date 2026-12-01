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
* `StandardLowerSemicomputable f`: the textbook definition, with nonzero denominators, and
  `lowerSemicomputable_iff_standard`: it agrees with `LowerSemicomputable`.
* `LowerSemicomputable.of_iSup`: a supremum of a computable family of rationals (not necessarily
  increasing) is lower semicomputable.
* `StandardLowerSemicomputable.exists_lt_of_lt`: every `r < f b` is exceeded by a stage, and the
  stages are finite numbers.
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

/-! ### The standard notion, and suprema of computable families of rationals

`LowerSemicomputable f` does not exclude stages with `den = 0`. In `ℝ≥0∞` the pair `(1, 0)`
denotes `⊤` and `(0, 0)` denotes `0`, so one may ask whether the definition is more permissive
than the textbook one, which approximates by rationals proper. It is not:
`lowerSemicomputable_iff_standard` shows the two agree for every `f : β → ℝ≥0∞`, with no
finiteness hypothesis. -/

theorem natCast_div_le_div {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d := by
  rw [ENNReal.div_le_iff_le_mul (.inl (by exact_mod_cast hb)) (.inl (by simp)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hd)) (.inl (by simp))]
  exact_mod_cast h

/-- The running maximum of a sequence of rationals `num / den`. -/
def runMax (g : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => if (runMax g n).1 * (g n).2 < (g n).1 * (runMax g n).2 then g n else runMax g n

section RunMax

variable {g : ℕ → ℕ × ℕ} (hpos : ∀ i, (g i).2 ≠ 0)

include hpos

theorem runMax_snd_ne_zero (n : ℕ) : (runMax g n).2 ≠ 0 := by
  induction n with
  | zero => simp [runMax]
  | succ n ih => rw [runMax]; split_ifs <;> simp [hpos, ih]

theorem runMax_le_succ (n : ℕ) :
    ((runMax g n).1 : ℝ≥0∞) / (runMax g n).2 ≤
      ((runMax g (n + 1)).1 : ℝ≥0∞) / (runMax g (n + 1)).2 := by
  rw [runMax]
  split_ifs with h
  · exact natCast_div_le_div (runMax_snd_ne_zero hpos n) (hpos n) h.le
  · exact le_rfl

theorem le_runMax_succ (n : ℕ) :
    ((g n).1 : ℝ≥0∞) / (g n).2 ≤ ((runMax g (n + 1)).1 : ℝ≥0∞) / (runMax g (n + 1)).2 := by
  rw [runMax]
  split_ifs with h
  · exact le_rfl
  · exact natCast_div_le_div (hpos n) (runMax_snd_ne_zero hpos n) (not_lt.1 h)

omit hpos in
theorem runMax_le_iSup (n : ℕ) :
    ((runMax g n).1 : ℝ≥0∞) / (runMax g n).2 ≤ ⨆ i, ((g i).1 : ℝ≥0∞) / (g i).2 := by
  induction n with
  | zero => simp [runMax]
  | succ n ih =>
    rw [runMax]
    split_ifs
    · exact le_iSup (fun i => ((g i).1 : ℝ≥0∞) / (g i).2) n
    · exact ih

end RunMax

theorem computable₂_runMax {β : Type} [Primcodable β] {g : β → ℕ → ℕ × ℕ} (hg : Computable₂ g) :
    Computable₂ fun b n => runMax (g b) n := by
  have hG : Computable fun a : (β × ℕ) × ℕ × ℕ × ℕ => g a.1.1 a.2.1 :=
    hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hR : Computable fun a : (β × ℕ) × ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  have hstep : Computable₂ fun (a : β × ℕ) (p : ℕ × ℕ × ℕ) =>
      if p.2.1 * (g a.1 p.1).2 < (g a.1 p.1).1 * p.2.2 then g a.1 p.1 else p.2 := by
    refine (Computable.cond (c := fun a : (β × ℕ) × ℕ × ℕ × ℕ =>
        decide (a.2.2.1 * (g a.1.1 a.2.1).2 < (g a.1.1 a.2.1).1 * a.2.2.2))
      (Primrec.nat_lt.decide.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hR) (Computable.snd.comp hG))
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hG) (Computable.snd.comp hR)))
      hG hR).of_eq fun a => ?_
    simp only [Bool.cond_decide]
  refine (Computable.nat_rec Computable.snd (Computable.const (0, 1)) hstep).of_eq fun a => ?_
  rcases a with ⟨b, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [runMax] at ih ⊢; rw [← ih]

section Standard

variable {β : Type} [Primcodable β]

/-- The textbook definition: `f` is the pointwise supremum of a computable increasing sequence of
nonnegative rationals `num / den` with `den ≠ 0`. -/
def StandardLowerSemicomputable (f : β → ℝ≥0∞) : Prop :=
  ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧ (∀ b n, (q b n).2 ≠ 0) ∧
    (∀ b, Monotone fun n => ((q b n).1 : ℝ≥0∞) / (q b n).2) ∧
    ∀ b, f b = ⨆ n, ((q b n).1 : ℝ≥0∞) / (q b n).2

theorem StandardLowerSemicomputable.lowerSemicomputable {f : β → ℝ≥0∞}
    (h : StandardLowerSemicomputable f) : LowerSemicomputable f :=
  let ⟨q, hq, _, hmono, hsup⟩ := h
  ⟨q, hq, hmono, hsup⟩

/-- A supremum of a computable family of rationals with nonzero denominators is lower
semicomputable in the standard sense (the family need not be increasing). -/
theorem StandardLowerSemicomputable.of_iSup {f : β → ℝ≥0∞} {g : β → ℕ → ℕ × ℕ}
    (hg : Computable₂ g) (hpos : ∀ b i, (g b i).2 ≠ 0)
    (hf : ∀ b, f b = ⨆ i, ((g b i).1 : ℝ≥0∞) / (g b i).2) : StandardLowerSemicomputable f := by
  refine ⟨fun b n => runMax (g b) n, computable₂_runMax hg,
    fun b n => runMax_snd_ne_zero (hpos b) n,
    fun b => monotone_nat_of_le_succ (runMax_le_succ (hpos b)), fun b => ?_⟩
  rw [hf b]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun n => runMax_le_iSup n)
  exact (le_runMax_succ (hpos b) i).trans
    (le_iSup (fun n => ((runMax (g b) n).1 : ℝ≥0∞) / (runMax (g b) n).2) (i + 1))

/-- **Suprema are lower semicomputable.** If `f b` is the supremum of a computable family of
rationals `num / den` with nonzero denominators, then `f` is lower semicomputable. -/
theorem LowerSemicomputable.of_iSup {f : β → ℝ≥0∞} {g : β → ℕ → ℕ × ℕ} (hg : Computable₂ g)
    (hpos : ∀ b i, (g b i).2 ≠ 0) (hf : ∀ b, f b = ⨆ i, ((g b i).1 : ℝ≥0∞) / (g b i).2) :
    LowerSemicomputable f :=
  (StandardLowerSemicomputable.of_iSup hg hpos hf).lowerSemicomputable

/-- Replace the stages with zero denominator: `(0, 0)` by `0 / 1` and `(a, 0)`, `a ≠ 0`, by
`a * n / 1`. -/
def clearDen (q : ℕ → ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  if (q n).2 = 0 then ((q n).1 * n, 1) else q n

theorem clearDen_snd_ne_zero (q : ℕ → ℕ × ℕ) (n : ℕ) : (clearDen q n).2 ≠ 0 := by
  rw [clearDen]; split_ifs with h
  · exact one_ne_zero
  · exact h

theorem iSup_clearDen {q : ℕ → ℕ × ℕ} (hmono : Monotone fun n => ((q n).1 : ℝ≥0∞) / (q n).2) :
    ⨆ n, ((clearDen q n).1 : ℝ≥0∞) / (clearDen q n).2 = ⨆ n, ((q n).1 : ℝ≥0∞) / (q n).2 := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · refine le_trans ?_ (le_iSup (fun n => ((q n).1 : ℝ≥0∞) / (q n).2) n)
    rw [clearDen]
    split_ifs with h
    · by_cases h0 : (q n).1 = 0
      · simp [h0]
      · rw [h, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h0)]; exact le_top
    · exact le_rfl
  · by_cases h : (q n).2 = 0
    · by_cases h0 : (q n).1 = 0
      · simp [h, h0]
      · -- the stage is `⊤`, so every later stage is, and `clearDen` grows without bound
        have htop : ((q n).1 : ℝ≥0∞) / (q n).2 = ⊤ := by
          rw [h, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h0)]
        have hall : ∀ k : ℕ, (k : ℝ≥0∞) ≤
            ⨆ m, ((clearDen q m).1 : ℝ≥0∞) / (clearDen q m).2 := by
          intro k
          have hm : ((q (max k n)).1 : ℝ≥0∞) / (q (max k n)).2 = ⊤ :=
            top_le_iff.1 (htop ▸ hmono (le_max_right k n))
          rw [ENNReal.div_eq_top] at hm
          obtain ⟨hnum, hden⟩ | ⟨hnum, -⟩ := hm
          · refine le_trans ?_ (le_iSup _ (max k n))
            have hden' : (q (max k n)).2 = 0 := by exact_mod_cast hden
            have hnum' : 1 ≤ (q (max k n)).1 :=
              Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hnum)
            rw [clearDen, ite_eq_left hden']
            simp only [Nat.cast_one, div_one]
            exact_mod_cast (le_max_left k n).trans (Nat.le_mul_of_pos_left _ hnum')
          · exact absurd hnum (ENNReal.natCast_ne_top _)
        by_contra hcon
        have hne : (⨆ m, ((clearDen q m).1 : ℝ≥0∞) / (clearDen q m).2) ≠ ⊤ :=
          fun h => hcon (h ▸ le_top)
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
        exact absurd hk (not_lt.2 (hall k))
    · refine le_trans (le_of_eq ?_) (le_iSup _ n)
      rw [clearDen, ite_eq_right h]

/-- **The frozen definition is the standard one.** Every `LowerSemicomputable` function is lower
semicomputable in the textbook sense, with nonzero denominators; no finiteness assumption is
needed. -/
theorem LowerSemicomputable.standard {f : β → ℝ≥0∞} (hf : LowerSemicomputable f) :
    StandardLowerSemicomputable f := by
  obtain ⟨q, hq, hmono, hsup⟩ := hf
  have hQ : Computable fun a : β × ℕ => q a.1 a.2 := hq
  have hcomp : Computable₂ fun b n => clearDen (q b) n := by
    refine (Computable.cond (c := fun a : β × ℕ => decide ((q a.1 a.2).2 = 0))
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp hQ) (Computable.const 0))
      (Computable.pair (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hQ) Computable.snd)
        (Computable.const 1))
      hQ).of_eq fun a => ?_
    simp only [Bool.cond_decide, clearDen]
  exact .of_iSup hcomp (fun b n => clearDen_snd_ne_zero (q b) n) fun b => by
    rw [hsup b, iSup_clearDen (hmono b)]

/-- The definition used throughout `SOA.Solomonoff` and the textbook definition agree. -/
theorem lowerSemicomputable_iff_standard {f : β → ℝ≥0∞} :
    LowerSemicomputable f ↔ StandardLowerSemicomputable f :=
  ⟨LowerSemicomputable.standard, StandardLowerSemicomputable.lowerSemicomputable⟩

/-- With nonzero denominators every stage is a finite number, and each `r < f b` is exceeded at
some stage: the usual "the set of rationals below `f b` is enumerable" reading. -/
theorem StandardLowerSemicomputable.exists_lt_of_lt {f : β → ℝ≥0∞}
    (h : StandardLowerSemicomputable f) : ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧
      (∀ b n, ((q b n).1 : ℝ≥0∞) / (q b n).2 ≠ ⊤) ∧
      ∀ b (r : ℝ≥0∞), r < f b ↔ ∃ n, r < ((q b n).1 : ℝ≥0∞) / (q b n).2 := by
  obtain ⟨q, hq, hpos, -, hsup⟩ := h
  refine ⟨q, hq, fun b n => ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (by exact_mod_cast hpos b n), fun b r => ?_⟩
  rw [hsup b, lt_iSup_iff]

/-- Instance: `M U` is lower semicomputable in the standard sense. -/
example (U : MonoMachine α) : StandardLowerSemicomputable (M U) := (lowerSemicomputable_M U).standard

/-- A function with value `⊤` handled by the conversion: the frozen definition accepts the
constant pair `(1, 0)`, and the standard one accepts the same function. -/
example : StandardLowerSemicomputable fun _ : ℕ => (⊤ : ℝ≥0∞) :=
  LowerSemicomputable.standard ⟨fun _ _ => (1, 0), Computable.const _, fun _ => monotone_const,
    fun _ => by simp⟩

end Standard

/-! ### A worked instance -/

/-- After three input bits, four of the eight inputs make `firstBit` output `[true]`. -/
example : prefixCount firstBit [true] 3 = 4 := by decide

/-- The stage-`n` approximation of `M firstBit [true] = 1/2` is already exact at `n = 1`. -/
example : (prefixCount firstBit [true] 1 : ℝ≥0∞) * 2⁻¹ ^ 1 = M firstBit [true] := by
  rw [M_firstBit_true, show prefixCount firstBit [true] 1 = 1 by decide]
  simp

end SOA.Solomonoff

#print axioms SOA.Solomonoff.lowerSemicomputable_iff_standard
