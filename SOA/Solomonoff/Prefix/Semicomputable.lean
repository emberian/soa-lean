import SOA.Solomonoff.ConditionalComplexity
import SOA.Solomonoff.SemicomputableStandard

/-!
# Closure properties of lower semicomputable functions

`LowerSemicomputable f` (`SOA.Solomonoff.Semicomputable`) says that `f : β → ℝ≥0∞` is the
supremum of a computable increasing sequence of rationals. The class is closed under the
operations that the theory of prefix complexity uses all the time: sums, products, case
distinctions on a decidable condition, and countable sums over a second argument. These are the
"constructive semimeasure" manipulations of Gács's notes, §1.6.2 (for instance the marginal
`x ↦ ∑ y, m (x, y)` in Lemma 1.7.3).

## Main results

* `LowerSemicomputable.of_computable`: a computable rational-valued function.
* `LowerSemicomputable.add`, `LowerSemicomputable.mul`.
* `LowerSemicomputable.ite`: a case distinction on a computable Boolean.
* `LowerSemicomputable.tsum_nat`, `LowerSemicomputable.tsum`: if `(b, x) ↦ f b x` is lower
  semicomputable then so is the marginal `b ↦ ∑' x, f b x`.
* `LowerSemicomputable.indicator_mem`: the indicator of the graph of a partial computable
  function.
* `CondPrefixMachine.lowerSemicomputable_twoPowNeg_K`: `(z, y) ↦ 2^{-K(y | z)}` is lower
  semicomputable, for every conditional prefix machine.

All proofs go through `LowerSemicomputable.of_iSup`: exhibit the function as a supremum of a
computable family of rationals with nonzero denominators.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (version read: `source/w3/gacs-ait-notes.pdf`, 2021), §1.5 (semicomputable functions) and §1.6.2
  (constructive semimeasures).
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable

variable {β : Type} [Primcodable β]

/-! ### Arithmetic of numerator/denominator pairs -/

/-- The sum of two fractions given as numerator/denominator pairs. -/
def pairAdd (p r : ℕ × ℕ) : ℕ × ℕ := (p.1 * r.2 + r.1 * p.2, p.2 * r.2)

/-- The product of two fractions given as numerator/denominator pairs. -/
def pairMul (p r : ℕ × ℕ) : ℕ × ℕ := (p.1 * r.1, p.2 * r.2)

theorem pairAdd_snd_ne_zero {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) : (pairAdd p r).2 ≠ 0 :=
  Nat.mul_ne_zero hp hr

theorem pairMul_snd_ne_zero {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) : (pairMul p r).2 ≠ 0 :=
  Nat.mul_ne_zero hp hr

theorem pairAdd_div {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) :
    ((pairAdd p r).1 : ℝ≥0∞) / (pairAdd p r).2 = (p.1 : ℝ≥0∞) / p.2 + (r.1 : ℝ≥0∞) / r.2 := by
  have hp' : (p.2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hr' : (r.2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr
  simp only [pairAdd, Nat.cast_add, Nat.cast_mul]
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hr' (by simp),
    mul_comm (p.2 : ℝ≥0∞) r.2, ENNReal.mul_div_mul_right _ _ hp' (by simp)]

theorem pairMul_div (p r : ℕ × ℕ) :
    ((pairMul p r).1 : ℝ≥0∞) / (pairMul p r).2 = (p.1 : ℝ≥0∞) / p.2 * ((r.1 : ℝ≥0∞) / r.2) := by
  simp only [pairMul, Nat.cast_mul, div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
  ring

theorem primrec₂_pairAdd : Primrec₂ pairAdd :=
  Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec₂_pairMul : Primrec₂ pairMul :=
  Primrec.pair
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

/-- The sum of the first `n` fractions of a sequence of numerator/denominator pairs. -/
def pairSum (g : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => pairAdd (pairSum g n) (g n)

theorem pairSum_snd_ne_zero {g : ℕ → ℕ × ℕ} (hg : ∀ i, (g i).2 ≠ 0) :
    ∀ n, (pairSum g n).2 ≠ 0
  | 0 => one_ne_zero
  | n + 1 => pairAdd_snd_ne_zero (pairSum_snd_ne_zero hg n) (hg n)

theorem pairSum_div {g : ℕ → ℕ × ℕ} (hg : ∀ i, (g i).2 ≠ 0) :
    ∀ n, ((pairSum g n).1 : ℝ≥0∞) / (pairSum g n).2 =
      ∑ i ∈ Finset.range n, ((g i).1 : ℝ≥0∞) / (g i).2
  | 0 => by simp [pairSum]
  | n + 1 => by
    rw [pairSum, pairAdd_div (pairSum_snd_ne_zero hg n) (hg n), pairSum_div hg n,
      Finset.sum_range_succ]

theorem computable₂_pairSum {γ : Type} [Primcodable γ] {g : γ → ℕ → ℕ × ℕ}
    (hg : Computable₂ g) : Computable₂ fun c n => pairSum (g c) n := by
  have hh : Computable₂ fun (a : γ × ℕ) (x : ℕ × ℕ × ℕ) => pairAdd x.2 (g a.1 x.1) :=
    primrec₂_pairAdd.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec (f := fun a : γ × ℕ => a.2) (g := fun _ => ((0, 1) : ℕ × ℕ))
    Computable.snd (Computable.const _) hh).of_eq fun a => ?_
  induction a.2 with
  | zero => rfl
  | succ n ih => simp only [pairSum, ← ih]

attribute [irreducible] pairSum

/-! ### Closure properties -/

namespace LowerSemicomputable

/-- A function with computable rational values is lower semicomputable. -/
theorem of_computable {g : β → ℕ × ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => ((g b).1 : ℝ≥0∞) / (g b).2 :=
  ⟨fun b _ => g b, hg.comp Computable.fst, fun _ => monotone_const, fun _ => (iSup_const).symm⟩

theorem const_zero : LowerSemicomputable fun _ : β => (0 : ℝ≥0∞) := by
  simpa using of_computable (Computable.const ((0, 1) : ℕ × ℕ))

theorem const_one : LowerSemicomputable fun _ : β => (1 : ℝ≥0∞) := by
  simpa using of_computable (Computable.const ((1, 1) : ℕ × ℕ))

/-- `b ↦ 2^{-g b}` is lower semicomputable for computable `g`. -/
theorem inv_two_pow {g : β → ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => (2⁻¹ : ℝ≥0∞) ^ g b := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have := of_computable (Computable.pair (Computable.const 1)
    (hpow.to_comp.comp (Computable.const 2) hg))
  simpa [ENNReal.inv_pow] using this

/-- `b ↦ 2^{g b}` is lower semicomputable for computable `g`. -/
theorem two_pow {g : β → ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => (2 : ℝ≥0∞) ^ g b := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have := of_computable (Computable.pair (hpow.to_comp.comp (Computable.const 2) hg)
    (Computable.const 1))
  simpa using this

variable {f g : β → ℝ≥0∞}

/-- **Sums of lower semicomputable functions are lower semicomputable.** -/
theorem add (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b + g b := by
  obtain ⟨q, hq, hq0, -, hqs⟩ := hf.standard
  obtain ⟨r, hr, hr0, -, hrs⟩ := hg.standard
  refine of_iSup (g := fun b i => pairAdd (q b i.unpair.1) (r b i.unpair.2)) ?_
    (fun b i => pairAdd_snd_ne_zero (hq0 b _) (hr0 b _)) fun b => ?_
  · exact primrec₂_pairAdd.to_comp.comp
      (hq.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (hr.comp Computable.fst (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  · simp only [pairAdd_div (hq0 b _) (hr0 b _)]
    rw [iSup_unpair fun i j => ((q b i).1 : ℝ≥0∞) / (q b i).2 + ((r b j).1 : ℝ≥0∞) / (r b j).2,
      hqs b, hrs b, ENNReal.iSup_add]
    exact iSup_congr fun i => ENNReal.add_iSup _

/-- **Products of lower semicomputable functions are lower semicomputable.** -/
theorem mul (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b * g b := by
  obtain ⟨q, hq, hq0, -, hqs⟩ := hf.standard
  obtain ⟨r, hr, hr0, -, hrs⟩ := hg.standard
  refine of_iSup (g := fun b i => pairMul (q b i.unpair.1) (r b i.unpair.2)) ?_
    (fun b i => pairMul_snd_ne_zero (hq0 b _) (hr0 b _)) fun b => ?_
  · exact primrec₂_pairMul.to_comp.comp
      (hq.comp Computable.fst (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      (hr.comp Computable.fst (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  · simp only [pairMul_div]
    rw [iSup_unpair fun i j => ((q b i).1 : ℝ≥0∞) / (q b i).2 * (((r b j).1 : ℝ≥0∞) / (r b j).2),
      hqs b, hrs b, ENNReal.iSup_mul]
    exact iSup_congr fun i => ENNReal.mul_iSup _ _

/-- A case distinction on a computable Boolean between lower semicomputable functions. -/
theorem ite {c : β → Bool} (hc : Computable c) (hf : LowerSemicomputable f)
    (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => if c b = true then f b else g b := by
  obtain ⟨q, hq, hqm, hqs⟩ := hf
  obtain ⟨r, hr, hrm, hrs⟩ := hg
  refine ⟨fun b n => bif c b then q b n else r b n,
    Computable.cond (hc.comp Computable.fst) hq hr, fun b => ?_, fun b => ?_⟩
  · rcases h : c b
    · simpa [h] using hrm b
    · simpa [h] using hqm b
  · rcases h : c b
    · simpa [h] using hrs b
    · simpa [h] using hqs b

/-- **Marginals over `ℕ` are lower semicomputable.** -/
theorem tsum_nat {f : β → ℕ → ℝ≥0∞} (hf : LowerSemicomputable fun p : β × ℕ => f p.1 p.2) :
    LowerSemicomputable fun b => ∑' n, f b n := by
  obtain ⟨q, hq, hq0, hqm, hqs⟩ := hf.standard
  have hcomp : Computable₂ fun (a : β × ℕ) (n : ℕ) => q (a.1, n) a.2 :=
    hq.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.snd.comp Computable.fst)
  refine of_iSup
    (g := fun b i => pairSum (fun n => q (b, n) i.unpair.2) i.unpair.1) ?_
    (fun b i => pairSum_snd_ne_zero (g := fun n => q (b, n) i.unpair.2) (fun n => hq0 _ _)
      i.unpair.1) fun b => ?_
  · exact (computable₂_pairSum hcomp).comp
      (Computable.pair Computable.fst (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  · have hval : ∀ i : ℕ, ((pairSum (fun n => q (b, n) i.unpair.2) i.unpair.1).1 : ℝ≥0∞) /
        (pairSum (fun n => q (b, n) i.unpair.2) i.unpair.1).2 =
        ∑ n ∈ Finset.range i.unpair.1,
          ((q (b, n) i.unpair.2).1 : ℝ≥0∞) / (q (b, n) i.unpair.2).2 := fun i =>
      pairSum_div (g := fun n => q (b, n) i.unpair.2) (fun n => hq0 _ _) i.unpair.1
    simp only [hval]
    rw [iSup_unpair fun N m => ∑ n ∈ Finset.range N, ((q (b, n) m).1 : ℝ≥0∞) / (q (b, n) m).2,
      ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun N => ?_
    rw [← ENNReal.finsetSum_iSup_of_monotone fun n => hqm (b, n)]
    exact Finset.sum_congr rfl fun n _ => hqs (b, n)

/-- Extending a lower semicomputable function by `0` along `decode₂`. -/
theorem decode₂_elim {α : Type} [Primcodable α] {f : β → α → ℝ≥0∞}
    (hf : LowerSemicomputable fun p : β × α => f p.1 p.2) :
    LowerSemicomputable fun p : β × ℕ => (decode₂ α p.2).elim 0 (f p.1) := by
  obtain ⟨q, hq, hqm, hqs⟩ := hf
  refine ⟨fun p n => (decode₂ α p.2).elim (0, 1) fun x => q (p.1, x) n, ?_, fun p => ?_,
    fun p => ?_⟩
  · have : Computable fun a : (β × ℕ) × ℕ =>
        @Option.casesOn α (fun _ => ℕ × ℕ) (decode₂ α a.1.2) (0, 1) fun x => q (a.1.1, x) a.2 :=
      Computable.option_casesOn
        (Primrec.decode₂.to_comp.comp (Computable.snd.comp Computable.fst))
        (Computable.const _)
        (hq.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          Computable.snd) (Computable.snd.comp Computable.fst)).to₂
    exact this.of_eq fun a => by cases h : decode₂ α a.1.2 <;> simp [h]
  · rcases h : decode₂ α p.2 with - | x
    · simp only [h, Option.elim_none]
      exact monotone_const
    · simp only [h, Option.elim_some]
      exact hqm (p.1, x)
  · rcases h : decode₂ α p.2 with - | x
    · simp [h]
    · simp only [h, Option.elim_some]
      exact hqs (p.1, x)

/-- **Marginals are lower semicomputable.** If `(b, x) ↦ f b x` is lower semicomputable, so is
`b ↦ ∑' x, f b x`. -/
theorem tsum {α : Type} [Primcodable α] {f : β → α → ℝ≥0∞}
    (hf : LowerSemicomputable fun p : β × α => f p.1 p.2) :
    LowerSemicomputable fun b => ∑' x, f b x := by
  have := tsum_nat (f := fun b n => (decode₂ α n).elim 0 (f b)) hf.decode₂_elim
  simpa only [tsum_decode₂_elim] using this

open Classical in
/-- The indicator of the graph of a partial computable function is lower semicomputable. -/
theorem indicator_mem {σ τ : Type} [Primcodable σ] [Primcodable τ] {f : σ →. τ}
    (hf : Partrec f) :
    LowerSemicomputable fun p : σ × τ => if p.2 ∈ f p.1 then (1 : ℝ≥0∞) else 0 := by
  refine of_iSup
    (g := fun p s => if stageEval hf s p.1 = some p.2 then (1, 1) else (0, 1)) ?_
    (fun p s => by split_ifs <;> simp) fun p => ?_
  · exact (Primrec.ite
      (Primrec.eq.comp ((primrec_stageEval hf).comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.const (1, 1)) (Primrec.const (0, 1))).to_comp
  · split_ifs with h
    · obtain ⟨s, hs⟩ := stageEval_complete (hf := hf) h
      refine le_antisymm ?_ (iSup_le fun s => by split_ifs <;> simp)
      exact le_trans (by simp [hs]) (le_iSup _ s)
    · refine (ENNReal.iSup_eq_zero.2 fun s => ?_).symm
      rw [ite_eq_right fun hs => absurd (stageEval_sound hs) h]
      simp

end LowerSemicomputable

/-! ### Conditional prefix complexity -/

namespace CondPrefixMachine

variable {γ : Type} [Primcodable γ] (W : CondPrefixMachine γ β)

open Classical in
/-- Stage `⟨encode q, s⟩` of the approximation of `2^{-K(y | z)}`: the weight `1 / 2^{|q|}` if
`W` is seen to output `y` on `q` under the condition `z` within `s` steps, and `0` otherwise. -/
noncomputable def kApprox (zy : γ × β) (i : ℕ) : ℕ × ℕ :=
  (decode (α := List Bool) i.unpair.1).elim (0, 1) fun q =>
    if stageEval W.comp i.unpair.2 (zy.1, q) = some zy.2 then (1, 2 ^ q.length) else (0, 1)

theorem kApprox_snd_ne_zero (zy : γ × β) (i : ℕ) : (W.kApprox zy i).2 ≠ 0 := by
  rw [kApprox]
  rcases decode (α := List Bool) i.unpair.1 with - | q
  · simp
  · simp only [Option.elim_some]; split_ifs <;> simp

theorem computable₂_kApprox : Computable₂ W.kApprox := by
  classical
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec fun p : (γ × β) × ℕ => W.kApprox p.1 p.2 := by
    refine (Primrec.option_casesOn
      (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.const (0, 1))
      (Primrec.ite
        (Primrec.eq.comp ((primrec_stageEval W.comp).comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair (Primrec.const 1)
          (hpow.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)))
        (Primrec.const (0, 1))).to₂).of_eq fun p => ?_
    rw [kApprox]
    rcases decode (α := List Bool) p.2.unpair.1 with - | q <;> rfl
  exact h.to_comp

theorem twoPowNeg_K_eq_iSup (zy : γ × β) :
    twoPowNeg (W.K zy.1 zy.2) = ⨆ i, ((W.kApprox zy i).1 : ℝ≥0∞) / (W.kApprox zy i).2 := by
  classical
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · by_cases hK : W.K zy.1 zy.2 = ⊤
    · rw [hK, twoPowNeg_top]; exact zero_le
    obtain ⟨q, hq, hql⟩ := W.exists_eq_K hK
    obtain ⟨s, hs⟩ := stageEval_complete (hf := W.comp) (a := (zy.1, q)) hq
    refine le_trans ?_ (le_iSup _ (Nat.pair (encode q) s))
    rw [← hql, twoPowNeg_coe, kApprox]
    simp [hs, ENNReal.inv_pow]
  · rw [kApprox]
    rcases decode (α := List Bool) i.unpair.1 with - | q
    · simp
    · simp only [Option.elim_some]
      split_ifs with h
      · refine le_trans ?_ (twoPowNeg_antitone
          (W.K_le (z := zy.1) (q := q) (stageEval_sound (hf := W.comp) h)))
        simp [ENNReal.inv_pow]
      · simp

/-- **`2^{-K(y | z)}` is lower semicomputable** in `(z, y)`, for every conditional prefix
machine. -/
theorem lowerSemicomputable_twoPowNeg_K :
    LowerSemicomputable fun zy : γ × β => twoPowNeg (W.K zy.1 zy.2) :=
  .of_iSup W.computable₂_kApprox W.kApprox_snd_ne_zero W.twoPowNeg_K_eq_iSup

/-- Kraft's inequality for conditional prefix complexity. -/
theorem tsum_twoPowNeg_K_le_one (z : γ) : ∑' y, twoPowNeg (W.K z y) ≤ 1 :=
  (W.fix z).tsum_twoPowNeg_KP_le_one

end CondPrefixMachine

end SOA.Solomonoff
