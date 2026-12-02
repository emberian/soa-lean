import SOA.Stream.Semimeasure
import SOA.Solomonoff.Prefix.Semicomputable

set_option autoImplicit false

/-!
# Computable stream rules are lower semicomputable semimeasures

The rule "problems are semimeasures that a universal machine contains" needs problem models to
be lower semicomputable. This file supplies the computability: closure of
`SOA.Solomonoff.LowerSemicomputable` under products and countable sums, and the fact that the
semimeasure of a uniformly computable family of rational kernels is lower semicomputable,
jointly in the index and the history.

## Main definitions

* `IsRat x`: `x : ℝ≥0∞` is a nonnegative rational (closed under `+`, `*`, finite sums).
* `Kernel.IsComputableFamily κ`: the kernels `κ i` take rational values `num / den` given by one
  computable function of the index, the history and the next symbol.
* `Kernel.IsComputable κ`: the same for one kernel.

## Main results

* `LowerSemicomputable.tsum_fst` (and `LowerSemicomputable.mul`, imported from the core): products and countable sums of lower
  semicomputable functions are lower semicomputable.
* `Kernel.IsComputableFamily.lowerSemicomputable_pathProb`: `(i, h) ↦ (κ i).pathProb h` is lower
  semicomputable.
* `Kernel.IsComputableFamily.of_finite`, `Kernel.IsComputableFamily.exceptAt`,
  `Kernel.IsComputableFamily.comp`: finite families of history-independent rational rules are
  computable; so is the family "`κ i`, except `κ' i` at time `m`", indexed by `(i, m)`.

The definitions of lower semicomputability are those of `SOA.Solomonoff.Semicomputable`
(Zvonkin–Levin 1970; Li–Vitányi, §4.5 for semimeasures on streams).
-/

open scoped ENNReal NNReal
open Encodable

namespace SOA.Solomonoff

/-! ### Arithmetic of fractions of natural numbers in `ℝ≥0∞` -/

/-- Fractions of natural numbers multiply as expected in `ℝ≥0∞`, also with zero denominators. -/
theorem natCast_div_mul_div (a b c d : ℕ) :
    (a : ℝ≥0∞) / b * ((c : ℝ≥0∞) / d) = ((a * c : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞) := by
  simp only [div_eq_mul_inv, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top d)) (Or.inl (ENNReal.natCast_ne_top b))]
  ring

/-- Fractions of natural numbers with nonzero denominators add as expected in `ℝ≥0∞`. -/
theorem natCast_div_add_div (a c : ℕ) {b d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℝ≥0∞) / b + (c : ℝ≥0∞) / d =
      ((a * d + c * b : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞) := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  push_cast
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hd' (ENNReal.natCast_ne_top d),
    mul_comm (b : ℝ≥0∞) d, ENNReal.mul_div_mul_right _ _ hb' (ENNReal.natCast_ne_top b)]

/-- The product of the suprema of two increasing sequences is the supremum of the products. -/
theorem iSup_mul_iSup_of_monotone {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) * ⨆ n, g n = ⨆ n, f n * g n := by
  rw [ENNReal.iSup_mul]
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun n => ?_)
  · rw [ENNReal.mul_iSup]
    exact iSup_le fun j => (mul_le_mul' (hf (le_max_left i j)) (hg (le_max_right i j))).trans
      (le_iSup (fun n => f n * g n) (max i j))
  · exact le_iSup_of_le n (mul_le_mul' le_rfl (le_iSup g n))

/-- A supremum over stages of the stage's partial sum is the sum of the suprema, for terms that
increase with the stage. -/
theorem iSup_sum_range_eq_tsum {F : ℕ → ℕ → ℝ≥0∞} (hF : ∀ k, Monotone (F k)) :
    ⨆ n, ∑ k ∈ Finset.range n, F k n = ∑' k, ⨆ n, F k n := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · exact (Finset.sum_le_sum fun k _ => le_iSup (F k) n).trans (sum_le_tsum _)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rw [ENNReal.finsetSum_iSup_of_monotone fun k => hF k]
    refine iSup_le fun n => le_iSup_of_le (max N n) ?_
    calc ∑ k ∈ Finset.range N, F k n ≤ ∑ k ∈ Finset.range N, F k (max N n) :=
          Finset.sum_le_sum fun k _ => hF k (le_max_right N n)
      _ ≤ ∑ k ∈ Finset.range (max N n), F k (max N n) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left N n))

/-! ### Products -/

-- `LowerSemicomputable.mul` is `SOA.Solomonoff.Prefix.Semicomputable`'s (imported).

/-- The sum `num / den` of two fractions. -/
def addFrac (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

/-- The sum of the first `n` fractions of a sequence, as a fraction. -/
def fracSum (t : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => addFrac (fracSum t k) (t k)

theorem fracSum_snd_ne_zero {t : ℕ → ℕ × ℕ} (ht : ∀ k, (t k).2 ≠ 0) (n : ℕ) :
    (fracSum t n).2 ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (ht n)

theorem fracSum_eq {t : ℕ → ℕ × ℕ} (ht : ∀ k, (t k).2 ≠ 0) (n : ℕ) :
    ((fracSum t n).1 : ℝ≥0∞) / (fracSum t n).2 =
      ∑ k ∈ Finset.range n, ((t k).1 : ℝ≥0∞) / (t k).2 := by
  induction n with
  | zero => simp [fracSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, natCast_div_add_div _ _ (fracSum_snd_ne_zero ht n) (ht n)]
    rfl

/-- The `k`-th term at stage `n` of the sum over an encodable index type. -/
def sumTerm {ι β : Type} [Encodable ι] (q : ι × β → ℕ → ℕ × ℕ) (b : β) (n k : ℕ) : ℕ × ℕ :=
  ((decode₂ ι k).map fun i => q (i, b) n).getD (0, 1)

/-- **Countable sums of lower semicomputable functions are lower semicomputable.** If
`(i, b) ↦ f (i, b)` is lower semicomputable, so is `b ↦ ∑' i, f (i, b)`. -/
theorem LowerSemicomputable.tsum_fst {ι β : Type} [Primcodable ι] [Primcodable β]
    {f : ι × β → ℝ≥0∞} (hf : LowerSemicomputable f) :
    LowerSemicomputable fun b => ∑' i, f (i, b) := by
  obtain ⟨q, hq, hpos, hmono, hsup⟩ := hf.standard
  have hQ : Computable fun a : (ι × β) × ℕ => q a.1 a.2 := hq
  have hterm : Computable fun a : (β × ℕ) × ℕ × ℕ × ℕ => sumTerm q a.1.1 a.1.2 a.2.1 :=
    Computable.option_getD
      (Computable.option_map
        (Primrec.decode₂.to_comp.comp (Computable.fst.comp Computable.snd))
        (hQ.comp (Computable.pair (Computable.pair Computable.snd
            (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))).to₂)
      (Computable.const (0, 1))
  have hacc : Computable fun a : (β × ℕ) × ℕ × ℕ × ℕ => a.2.2 :=
    Computable.snd.comp Computable.snd
  have hstep : Computable₂ fun (a : β × ℕ) (p : ℕ × ℕ × ℕ) =>
      addFrac p.2 (sumTerm q a.1 a.2 p.1) :=
    Computable.pair
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hacc) (Computable.snd.comp hterm))
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hterm) (Computable.snd.comp hacc)))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hacc) (Computable.snd.comp hterm))
  have hg : Computable₂ fun (b : β) (n : ℕ) => fracSum (sumTerm q b n) n := by
    refine (Computable.nat_rec Computable.snd (Computable.const (0, 1)) hstep).of_eq fun a => ?_
    rcases a with ⟨b, n⟩
    have : ∀ m : ℕ, (Nat.rec (0, 1) (fun y IH => addFrac IH (sumTerm q b n y)) m : ℕ × ℕ) =
        fracSum (sumTerm q b n) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [fracSum]; rw [← ih]
    exact this n
  have hterm_pos : ∀ b n k, (sumTerm q b n k).2 ≠ 0 := by
    intro b n k
    unfold sumTerm
    rcases decode₂ ι k with - | i
    · exact one_ne_zero
    · exact hpos (i, b) n
  have hterm_val : ∀ b n k, ((sumTerm q b n k).1 : ℝ≥0∞) / (sumTerm q b n k).2 =
      (decode₂ ι k).elim 0 fun i => ((q (i, b) n).1 : ℝ≥0∞) / (q (i, b) n).2 := by
    intro b n k
    unfold sumTerm
    rcases decode₂ ι k with - | i
    · simp
    · rfl
  refine .of_iSup hg (fun b n => fracSum_snd_ne_zero (hterm_pos b n) n) fun b => ?_
  simp only [fracSum_eq (hterm_pos b _), hterm_val]
  rw [iSup_sum_range_eq_tsum, ← tsum_decode₂_elim]
  · refine tsum_congr fun k => ?_
    rcases decode₂ ι k with - | i
    · simp
    · exact hsup (i, b)
  · intro k
    rcases decode₂ ι k with - | i
    · exact monotone_const
    · exact hmono (i, b)

end SOA.Solomonoff

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Rational numbers in `ℝ≥0∞` -/

/-- `x : ℝ≥0∞` is a nonnegative rational number. -/
def IsRat (x : ℝ≥0∞) : Prop := ∃ r : ℚ≥0, x = ((r : ℝ≥0) : ℝ≥0∞)

namespace IsRat

variable {x y : ℝ≥0∞}

theorem zero : IsRat 0 := ⟨0, by simp⟩

theorem add (hx : IsRat x) (hy : IsRat y) : IsRat (x + y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r + s, by push_cast; rfl⟩

theorem mul (hx : IsRat x) (hy : IsRat y) : IsRat (x * y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  exact ⟨r * s, by push_cast; rfl⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsRat (fun _ _ => add) zero h

theorem inv_natCast {n : ℕ} (hn : n ≠ 0) : IsRat ((n : ℝ≥0∞)⁻¹) :=
  ⟨(n : ℚ≥0)⁻¹, by
    rw [NNRat.cast_inv, NNRat.cast_natCast, ENNReal.coe_inv (by exact_mod_cast hn),
      ENNReal.coe_natCast]⟩

/-- A rational number is a fraction of natural numbers. -/
theorem exists_natCast_div (hx : IsRat x) : ∃ n d : ℕ, x = (n : ℝ≥0∞) / d := by
  obtain ⟨r, rfl⟩ := hx
  refine ⟨r.num, r.den, ?_⟩
  rw [NNRat.cast_def, ENNReal.coe_div (by exact_mod_cast r.den_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

end IsRat

/-! ### The path probability of a rational kernel as a fraction -/

/-- The running product of the next-symbol fractions along the first `k` symbols of `h`. -/
def pathFrac {α : Type*} [Inhabited α] (q : List α × α → ℕ × ℕ) (h : List α) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((pathFrac q h k).1 * (q (h.take k, h.getI k)).1,
      (pathFrac q h k).2 * (q (h.take k, h.getI k)).2)

theorem pathFrac_eq {α : Type*} [Fintype α] [Inhabited α] {κ : Kernel α} {q : List α × α → ℕ × ℕ}
    (hq : ∀ h a, κ h a = ((q (h, a)).1 : ℝ≥0∞) / (q (h, a)).2) (h : List α) :
    ∀ k ≤ h.length,
      ((pathFrac q h k).1 : ℝ≥0∞) / (pathFrac q h k).2 = κ.pathProb (h.take k)
  | 0, _ => by simp [pathFrac]
  | k + 1, hk => by
    have hk' : k < h.length := hk
    rw [pathFrac, ← natCast_div_mul_div, pathFrac_eq hq h k hk'.le, List.take_add_one,
      List.getElem?_eq_getElem hk', Option.toList_some, Kernel.pathProb_append_singleton, hq,
      List.getI_eq_getElem _ hk']

variable {α : Type} [Fintype α] [Primcodable α] {ι : Type} [Primcodable ι]

/-! ### Computable families of kernels -/

/-- A **uniformly computable family of rational kernels**: the next-symbol probabilities of
`κ i` are fractions `num / den` of natural numbers, computed by one computable function of the
index, the history and the next symbol. -/
def Kernel.IsComputableFamily (κ : ι → Kernel α) : Prop :=
  ∃ q : ι × List α × α → ℕ × ℕ, Computable q ∧
    ∀ i h a, κ i h a = ((q (i, h, a)).1 : ℝ≥0∞) / (q (i, h, a)).2

/-- A **computable rational kernel**: its next-symbol probabilities are fractions of natural
numbers computed by a computable function of the history and the next symbol. -/
def Kernel.IsComputable (κ : Kernel α) : Prop := Kernel.IsComputableFamily fun _ : Unit => κ

namespace Kernel.IsComputableFamily

/-- **The semimeasures of a computable family of kernels are lower semicomputable**, jointly in
the index and the history. (They are in fact computable: the approximating sequence is
constant.) -/
theorem lowerSemicomputable_pathProb [Inhabited α] {κ : ι → Kernel α}
    (hκ : IsComputableFamily κ) :
    LowerSemicomputable fun p : ι × List α => (κ p.1).pathProb p.2 := by
  obtain ⟨q, hq, hval⟩ := hκ
  have hacc : Computable fun a : (ι × List α) × ℕ × ℕ × ℕ => a.2.2 :=
    Computable.snd.comp Computable.snd
  have hstage : Computable fun a : (ι × List α) × ℕ × ℕ × ℕ =>
      q (a.1.1, a.1.2.take a.2.1, a.1.2.getI a.2.1) :=
    hq.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        (Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.fst))
        (Primrec.list_getI.to_comp.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))))
  have hstep : Computable₂ fun (a : ι × List α) (p : ℕ × ℕ × ℕ) =>
      (p.2.1 * (q (a.1, a.2.take p.1, a.2.getI p.1)).1,
        p.2.2 * (q (a.1, a.2.take p.1, a.2.getI p.1)).2) :=
    Computable.pair
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hacc) (Computable.fst.comp hstage))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hacc) (Computable.snd.comp hstage))
  have hcomp : Computable fun a : ι × List α =>
      pathFrac (fun p => q (a.1, p)) a.2 a.2.length := by
    refine (Computable.nat_rec (Computable.list_length.comp Computable.snd)
      (Computable.const (1, 1)) hstep).of_eq fun a => ?_
    rcases a with ⟨i, h⟩
    have : ∀ m : ℕ, (Nat.rec (1, 1) (fun y IH =>
        (IH.1 * (q (i, h.take y, h.getI y)).1, IH.2 * (q (i, h.take y, h.getI y)).2)) m :
          ℕ × ℕ) = pathFrac (fun p => q (i, p)) h m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [pathFrac]; rw [← ih]
    exact this h.length
  refine ⟨fun a _ => pathFrac (fun p => q (a.1, p)) a.2 a.2.length,
    hcomp.comp Computable.fst, fun _ => monotone_const, fun a => ?_⟩
  rw [iSup_const, pathFrac_eq (κ := κ a.1) (fun h b => hval a.1 h b) a.2 _ le_rfl,
    List.take_length]

/-- Reindexing a computable family along a computable map. -/
theorem comp {ι' : Type} [Primcodable ι'] {κ : ι → Kernel α} (hκ : IsComputableFamily κ)
    {g : ι' → ι} (hg : Computable g) : IsComputableFamily fun j => κ (g j) := by
  obtain ⟨q, hq, hval⟩ := hκ
  exact ⟨fun a => q (g a.1, a.2), hq.comp (Computable.pair (hg.comp Computable.fst)
    Computable.snd), fun j h a => hval (g j) h a⟩

/-- Each member of a computable family is a computable kernel. -/
theorem isComputable {κ : ι → Kernel α} (hκ : IsComputableFamily κ) (i : ι) :
    (κ i).IsComputable :=
  hκ.comp (Computable.const i)

/-- A finite family of rules that do not depend on the history and take rational values is a
computable family. -/
theorem of_finite [Finite ι] {κ : ι → Kernel α}
    (hκ : ∀ i a, ∃ n d : ℕ, ∀ h, κ i h a = (n : ℝ≥0∞) / d) : IsComputableFamily κ := by
  choose n d hnd using hκ
  refine ⟨fun a => (n a.1 a.2.2, d a.1 a.2.2), ?_, fun i h a => hnd i a h⟩
  exact ((Primrec.dom_finite fun a : ι × α => (n a.1 a.2, d a.1 a.2)).comp
    (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))).to_comp

/-- **Exceptions at a time are uniformly computable.** If `κ` and `κ'` are computable families,
so is the family "`κ i`, except `κ' i` at time `m`", indexed by `(i, m)`. -/
theorem exceptAt {κ κ' : ι → Kernel α} (hκ : IsComputableFamily κ)
    (hκ' : IsComputableFamily κ') :
    IsComputableFamily fun p : ι × ℕ => (κ p.1).exceptAt (κ' p.1) p.2 := by
  obtain ⟨q, hq, hval⟩ := hκ
  obtain ⟨q', hq', hval'⟩ := hκ'
  have harg : Computable fun a : (ι × ℕ) × List α × α => (a.1.1, a.2) :=
    Computable.pair (Computable.fst.comp Computable.fst) Computable.snd
  refine ⟨fun a => if a.2.1.length = a.1.2 then q' (a.1.1, a.2) else q (a.1.1, a.2), ?_,
    fun p h a => ?_⟩
  · refine (Computable.cond (c := fun a : (ι × ℕ) × List α × α =>
        decide (a.2.1.length = a.1.2))
      (Primrec.eq.decide.to_comp.comp
        (Computable.list_length.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst))
      (hq'.comp harg) (hq.comp harg)).of_eq fun a => ?_
    simp only [Bool.cond_decide]
  · by_cases hm : h.length = p.2
    · rw [Kernel.exceptOn_apply_of_mem (show h ∈ {y : List α | y.length = p.2} from hm), hval']
      simp only [hm, ↓reduceIte]
    · rw [Kernel.exceptOn_apply_of_notMem (show h ∉ {y : List α | y.length = p.2} from hm),
        hval]
      simp only [hm, ↓reduceIte]

end Kernel.IsComputableFamily

/-- The semimeasure of a computable rational kernel is lower semicomputable. -/
theorem Kernel.IsComputable.lowerSemicomputable_pathProb [Inhabited α] {κ : Kernel α}
    (hκ : κ.IsComputable) : LowerSemicomputable κ.pathProb :=
  (Kernel.IsComputableFamily.lowerSemicomputable_pathProb hκ).comp
    (Computable.pair (Computable.const ()) Computable.id)

end SOA.Stream
