import SOA.Solomonoff.DiscreteSemimeasure

/-!
# `LowerSemicomputable` is the standard notion

`LowerSemicomputable f` (in `SOA.Solomonoff.Semicomputable`) asks for a computable increasing
family of pairs `(num, den)` with `f b = ⨆ n, num / den`, and does not exclude `den = 0`. In
`ℝ≥0∞` the pair `(1, 0)` denotes `⊤` and `(0, 0)` denotes `0`, so one may ask whether the
definition is more permissive than the textbook one, which approximates by rationals proper.

It is not: `lowerSemicomputable_iff_standard` shows the two definitions agree for *every*
`f : β → ℝ≥0∞`, with no finiteness hypothesis. A stage with `den = 0` and `num = 0` is the
rational `0`; a stage with `den = 0` and `num ≠ 0` says `f b = ⊤`, which the rationals
`num * n / 1` say as well.

## Main definitions and results

* `StandardLowerSemicomputable f`: the textbook definition, with nonzero denominators.
* `lowerSemicomputable_iff_standard`: `LowerSemicomputable f ↔ StandardLowerSemicomputable f`.
* `StandardLowerSemicomputable.of_iSup`: suprema of computable families of rationals.
* `StandardLowerSemicomputable.exists_lt_of_lt`: every `r < f b` is exceeded by a stage, and the
  stages are finite numbers.
-/

namespace SOA.Solomonoff

open scoped ENNReal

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

/-- Instance: `M U` and `2^{-KP}` are lower semicomputable in the standard sense. -/
example {α : Type} [Primcodable α] (U : MonoMachine α) (V : PrefixMachine α) :
    StandardLowerSemicomputable (M U) ∧
      StandardLowerSemicomputable fun x => twoPowNeg (V.KP x) :=
  ⟨(lowerSemicomputable_M U).standard, V.lowerSemicomputable_twoPowNeg_KP.standard⟩

/-- A function with value `⊤` handled by the conversion: the frozen definition accepts the
constant pair `(1, 0)`, and the standard one accepts the same function. -/
example : StandardLowerSemicomputable fun _ : ℕ => (⊤ : ℝ≥0∞) :=
  LowerSemicomputable.standard ⟨fun _ _ => (1, 0), Computable.const _, fun _ => monotone_const,
    fun _ => by simp⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.lowerSemicomputable_iff_standard
