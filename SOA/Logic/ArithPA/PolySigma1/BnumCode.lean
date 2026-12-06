import SOA.Logic.ArithPA.InternalDAG

set_option autoImplicit false

/-!
# Internalized Binary-Numeral and `bnum`-Substitution Coding

Inside any model `V` of `𝗜𝚺₁`:
* `bnumCodeV`, `bnumLenV`, `bnumPowV`: the base-32 Polish code, token length and `32 ^ length`
  of the binary numeral `bnum n`, by `𝚺₁` recursion, with `bnumCodeV_nat` in the standard model;
* `substBnumVecV θ e`: the code of `θ` with `bnum (e i)` substituted for its bound variables,
  with `substBnumVecV_imp`, `substBnumVecV_neg`, `𝚺₁`-definability and `substBnumVecV_nat`;
* `codeBoxV`: the code of `boxPA a x` / `boxISigma1 a x` as a function of `a` and `x`.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 0. Shared Arithmetic & Exponential Helpers in `𝗜𝚺₁` -/

section Helpers

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exp_five_eq_32_ps : Exp.exp (5 : V) = 32 := by
  have h1 : (5 : V) = 4 + 1 := by norm_num
  have h2 : (4 : V) = 3 + 1 := by norm_num
  have h3 : (3 : V) = 2 + 1 := by norm_num
  have h4 : (2 : V) = 1 + 1 := by norm_num
  have h5 : (1 : V) = 0 + 1 := by norm_num
  rw [h1, exp_succ, h2, exp_succ, h3, exp_succ, h4, exp_succ, h5, exp_succ, exp_zero]
  norm_num

private lemma exp_five_mul_succ (k : V) :
    Exp.exp (5 * (k + 1)) = 32 * Exp.exp (5 * k) := by
  rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * k)), exp_five_eq_32_ps]

private lemma exp_five_mul_add (a b : V) :
    Exp.exp (5 * (a + b)) = Exp.exp (5 * a) * Exp.exp (5 * b) := by
  rw [mul_add, exp_add]

private lemma length_add_le_ps (x y : V) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ + 1 := by
  have hx : x < Exp.exp ‖x‖ := lt_exp_len_self (exponential_exp ‖x‖)
  have hy : y < Exp.exp ‖y‖ := lt_exp_len_self (exponential_exp ‖y‖)
  have hlt : x + y < Exp.exp (‖x‖ + ‖y‖ + 1) := by
    rw [exp_succ, two_mul]
    exact add_lt_add
      (lt_of_lt_of_le hx (exp_monotone_le.mpr le_self_add))
      (lt_of_lt_of_le hy (exp_monotone_le.mpr le_add_self))
  exact (exponential_exp (‖x‖ + ‖y‖ + 1)).lt_iff_len_le.mp hlt

private lemma length_le_self (x : V) : ‖x‖ ≤ x := by
  induction x using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ x ih =>
    calc ‖x + 1‖ ≤ ‖x‖ + 1 := length_add_one_le x
      _ ≤ x + 1 := add_le_add ih (le_refl 1)

private lemma two_le_of_ne_zero_ne_one {n : V} (h0 : n ≠ 0) (h1 : n ≠ 1) : (2 : V) ≤ n := by
  have hn1 : (1 : V) ≤ n := pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0)
  have hgt1 : (1 : V) < n := lt_of_le_of_ne hn1 fun heq => h1 heq.symm
  rw [← one_add_one_eq_two]
  exact lt_iff_succ_le.mp hgt1

private lemma div_two_pos_of_two_le {n : V} (h2 : (2 : V) ≤ n) : 0 < n / 2 := by
  by_contra h
  have hz : n / 2 = 0 := le_antisymm (not_lt.mp h) (Arithmetic.zero_le _)
  have hdm : 2 * (n / 2) + n % 2 = n := div_add_mod n 2
  rw [hz, mul_zero, zero_add] at hdm
  have hlt : n < 2 := hdm ▸ mod_lt n (by norm_num)
  exact not_lt_of_ge h2 hlt

private lemma nat_ofNat_eq (n : ℕ) [inst : Nat.AtLeastTwo n] :
    @OfNat.ofNat ℕ n
      (@instOfNatAtLeastTwo ℕ n
        (@Semiring.toNatCast ℕ
          (@CommSemiring.toSemiring ℕ FFL.FirstOrder.Arithmetic.instCommSemiring_foundation))
        inst) = n :=
  Arithmetic.natCast_nat n

end Helpers

/-! ### 1. Internalized Binary-Numeral Coding & `bnum`-Substitution Coding -/

section InternalBnumCode

/-! #### 1.1 `bnumCodeV`, `bnumLenV`, `bnumPowV` via `PR.Blueprint 1` -/

/-- Primitive-recursive blueprint computing the bottom-up binary-numeral state
`⟪cur, ⟪⟪preCode, preLen⟫, ⟪prePow, ⟪sufCode, sufLen⟫⟫⟫⟫` starting from `n`.
Maintains the invariant:
* `bnumCode(n) = preCode + prePow * (bnumCode(cur) + 32^(bnumLen(cur)) * sufCode)`
* `bnumLen(n) = preLen + bnumLen(cur) + sufLen`
* `prePow = 32^preLen = 2^(5 * preLen)`. -/
def bnumState.blueprint : PR.Blueprint 1 where
  zero := .mkSigma
    “y n.
      ∃ z1, !pairDef.val z1 0 0 ∧
      ∃ z2, !pairDef.val z2 1 z1 ∧
      ∃ z3, !pairDef.val z3 z1 z2 ∧
      !pairDef.val y n z3”
  succ := .mkSigma
    “y ih k n.
      ∃ cur, !pi₁Def.val cur ih ∧
      ((cur < 2 ∧ y = ih) ∨
       (1 < cur ∧
        ∃ rest, !pi₂Def.val rest ih ∧
        ∃ pCL, !pi₁Def.val pCL rest ∧
        ∃ preCode, !pi₁Def.val preCode pCL ∧
        ∃ preLen, !pi₂Def.val preLen pCL ∧
        ∃ pPS, !pi₂Def.val pPS rest ∧
        ∃ prePow, !pi₁Def.val prePow pPS ∧
        ∃ sCL, !pi₂Def.val sCL pPS ∧
        ∃ sufCode, !pi₁Def.val sufCode sCL ∧
        ∃ sufLen, !pi₂Def.val sufLen sCL ∧
        ∃ q, !divDef.val q cur 2 ∧
        ∃ r, !remDef.val r cur 2 ∧
        ((r = 0 ∧
          ∃ pCL', !pairDef.val pCL'
            (preCode + prePow * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) (preLen + 4) ∧
          ∃ pPS', !pairDef.val pPS' (prePow * (32 * 32 * 32 * 32)) sCL ∧
          ∃ rest', !pairDef.val rest' pCL' pPS' ∧
          !pairDef.val y q rest') ∨
         (0 < r ∧
          ∃ pCL', !pairDef.val pCL'
            (preCode + prePow * (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2))))) (preLen + 5) ∧
          ∃ sCL', !pairDef.val sCL' (2 + 32 * sufCode) (sufLen + 1) ∧
          ∃ pPS', !pairDef.val pPS' (prePow * (32 * 32 * 32 * 32 * 32)) sCL' ∧
          ∃ rest', !pairDef.val rest' pCL' pPS' ∧
          !pairDef.val y q rest'))))”

section BnumISigma1

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
noncomputable def bnumState.construction : PR.Construction V bnumState.blueprint where
  zero := fun v => ⟪v 0, ⟪⟪0, 0⟫, ⟪1, ⟪0, 0⟫⟫⟫⟫
  succ := fun _ _ ih =>
    let cur := π₁ ih
    if cur < 2 then ih
    else
      let rest := π₂ ih
      let preCode := π₁ (π₁ rest)
      let preLen := π₂ (π₁ rest)
      let prePow := π₁ (π₂ rest)
      let sufCode := π₁ (π₂ (π₂ rest))
      let sufLen := π₂ (π₂ (π₂ rest))
      let q := cur / 2
      let r := cur % 2
      if r = 0 then
        ⟪q, ⟪⟪preCode + prePow * (4 + 32 * (3 + 32 * (2 + 32 * 2))), preLen + 4⟫,
              ⟪prePow * (32 * 32 * 32 * 32), ⟪sufCode, sufLen⟫⟫⟫⟫
      else
        ⟪q, ⟪⟪preCode + prePow * (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))), preLen + 5⟫,
              ⟪prePow * (32 * 32 * 32 * 32 * 32), ⟪2 + 32 * sufCode, sufLen + 1⟫⟫⟫⟫
  zero_defined := .mk fun v => by simp [bnumState.blueprint]
  succ_defined := .mk fun v => by
    simp [bnumState.blueprint, numeral_eq_natCast_app]
    by_cases hlt : π₁ (v 1) < 2
    · have hnot : ¬(1 < π₁ (v 1)) := by
        intro h1
        have h2 : (2 : V) ≤ π₁ (v 1) := by
          rw [← one_add_one_eq_two]; exact lt_iff_succ_le.mp h1
        exact not_lt_of_ge h2 hlt
      simp [hlt, hnot]
    · have h1 : (1 : V) < π₁ (v 1) :=
        lt_of_lt_of_le one_lt_two (not_lt.mp hlt)
      by_cases hr : π₁ (v 1) % 2 = 0
      · simp [hlt, h1, hr]
      · have hrpos : (0 : V) < π₁ (v 1) % 2 := pos_iff_ne_zero.mpr hr
        simp [hlt, h1, hr, hrpos]

/-- Bottom-up binary-numeral state after `k` halving steps starting from `n`. -/
noncomputable def bnumStateAux (k n : V) : V :=
  bnumState.construction.result ![n] k

def bnumStateAuxDef : 𝚺ᴬ₁.Semisentence 3 := bnumState.blueprint.resultDef

instance bnumStateAux_defined :
    𝚺ᴬ₁-Function₂ (bnumStateAux : V → V → V) via bnumStateAuxDef :=
  .mk fun v => by
    have h := bnumState.construction.result_defined_iff (V := V) v
    have hv : (fun i : Fin 1 => v i.succ.succ) = ![v 2] := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
    rw [hv] at h
    simpa [bnumStateAux, bnumStateAuxDef] using h

@[definability, simp] instance bnumStateAux_definable :
    𝚺ᴬ₁-Function₂ (bnumStateAux : V → V → V) :=
  bnumStateAux_defined.to_definable

@[definability, simp] instance bnumStateAux_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (bnumStateAux : V → V → V) :=
  bnumStateAux_definable.of_sigmaOne

attribute [irreducible] bnumState.blueprint bnumStateAuxDef

@[simp] lemma bnumStateAux_zero (n : V) :
    bnumStateAux 0 n = ⟪n, ⟪⟪0, 0⟫, ⟪1, ⟪0, 0⟫⟫⟫⟫ := by
  simp [bnumStateAux, bnumState.construction]

open scoped Classical in
lemma bnumStateAux_succ (k n : V) :
    bnumStateAux (k + 1) n =
      if π₁ (bnumStateAux k n) < 2 then bnumStateAux k n
      else if π₁ (bnumStateAux k n) % 2 = 0 then
        ⟪π₁ (bnumStateAux k n) / 2,
          ⟪⟪π₁ (π₁ (π₂ (bnumStateAux k n))) +
              π₁ (π₂ (π₂ (bnumStateAux k n))) * (4 + 32 * (3 + 32 * (2 + 32 * 2))),
            π₂ (π₁ (π₂ (bnumStateAux k n))) + 4⟫,
           ⟪π₁ (π₂ (π₂ (bnumStateAux k n))) * (32 * 32 * 32 * 32),
            ⟪π₁ (π₂ (π₂ (π₂ (bnumStateAux k n)))),
             π₂ (π₂ (π₂ (π₂ (bnumStateAux k n))))⟫⟫⟫⟫
      else
        ⟪π₁ (bnumStateAux k n) / 2,
          ⟪⟪π₁ (π₁ (π₂ (bnumStateAux k n))) +
              π₁ (π₂ (π₂ (bnumStateAux k n))) *
                (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))),
            π₂ (π₁ (π₂ (bnumStateAux k n))) + 5⟫,
           ⟪π₁ (π₂ (π₂ (bnumStateAux k n))) * (32 * 32 * 32 * 32 * 32),
            ⟪2 + 32 * π₁ (π₂ (π₂ (π₂ (bnumStateAux k n)))),
             π₂ (π₂ (π₂ (π₂ (bnumStateAux k n)))) + 1⟫⟫⟫⟫ := by
  simp [bnumStateAux, bnumState.construction]

/-- Internalized base-32 Polish Gödel number of `bnum n` inside any `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁`. -/
noncomputable def bnumCodeV (n : V) : V :=
  let st := bnumStateAux ‖n‖ n
  π₁ (π₁ (π₂ st)) + π₁ (π₂ (π₂ st)) * ((π₁ st + 1) + 32 * π₁ (π₂ (π₂ (π₂ st))))

/-- Internalized token length of `bnum n` inside any `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁`. -/
noncomputable def bnumLenV (n : V) : V :=
  let st := bnumStateAux ‖n‖ n
  π₂ (π₁ (π₂ st)) + 1 + π₂ (π₂ (π₂ (π₂ st)))

/-- Internalized base-32 length power `32^(bnumLenV n) = 2^(5 * bnumLenV n)` of `bnum n`. -/
noncomputable def bnumPowV (n : V) : V :=
  Exp.exp (5 * bnumLenV n)

@[definability, simp] instance bnumCodeV_definable : 𝚺ᴬ₁-Function₁ (bnumCodeV : V → V) := by
  unfold bnumCodeV; definability

@[definability, simp] instance bnumCodeV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (bnumCodeV : V → V) :=
  bnumCodeV_definable.of_sigmaOne

@[definability, simp] instance bnumLenV_definable : 𝚺ᴬ₁-Function₁ (bnumLenV : V → V) := by
  unfold bnumLenV; definability

@[definability, simp] instance bnumLenV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (bnumLenV : V → V) :=
  bnumLenV_definable.of_sigmaOne

@[definability, simp] instance bnumPowV_definable : 𝚺ᴬ₁-Function₁ (bnumPowV : V → V) := by
  unfold bnumPowV; definability

@[definability, simp] instance bnumPowV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (bnumPowV : V → V) :=
  bnumPowV_definable.of_sigmaOne

private lemma bnumStateAux_prePow_eq (n k : V) :
    π₁ (π₂ (π₂ (bnumStateAux k n))) = Exp.exp (5 * π₂ (π₁ (π₂ (bnumStateAux k n)))) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih =>
    rw [bnumStateAux_succ]
    by_cases hlt : π₁ (bnumStateAux k n) < 2
    · simp only [hlt, ↓reduceIte]; exact ih
    · by_cases hr : π₁ (bnumStateAux k n) % 2 = 0
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ih, exp_five_mul_add]
        have h4 : Exp.exp (5 * (4 : V)) = 32 * 32 * 32 * 32 := by
          have : (5 * (4 : V)) = 5 + (5 + (5 + 5)) := by ring
          rw [this, exp_add, exp_add, exp_add, exp_five_eq_32_ps]; ring
        rw [h4]
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ih, exp_five_mul_add]
        have h5 : Exp.exp (5 * (5 : V)) = 32 * 32 * 32 * 32 * 32 := by
          have : (5 * (5 : V)) = 5 + (5 + (5 + (5 + 5))) := by ring
          rw [this, exp_add, exp_add, exp_add, exp_add, exp_five_eq_32_ps]; ring
        rw [h5]

private lemma bnumStateAux_step_even {m : V} (hm : 0 < m) (k : V) :
    π₁ (bnumStateAux (k + 1) (2 * m)) = π₁ (bnumStateAux k m) ∧
    π₁ (π₁ (π₂ (bnumStateAux (k + 1) (2 * m)))) =
      (4 + 32 * (3 + 32 * (2 + 32 * 2))) +
        (32 * 32 * 32 * 32) * π₁ (π₁ (π₂ (bnumStateAux k m))) ∧
    π₂ (π₁ (π₂ (bnumStateAux (k + 1) (2 * m)))) = 4 + π₂ (π₁ (π₂ (bnumStateAux k m))) ∧
    π₁ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m)))) =
      (32 * 32 * 32 * 32) * π₁ (π₂ (π₂ (bnumStateAux k m))) ∧
    π₁ (π₂ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m))))) =
      π₁ (π₂ (π₂ (π₂ (bnumStateAux k m)))) ∧
    π₂ (π₂ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m))))) =
      π₂ (π₂ (π₂ (π₂ (bnumStateAux k m)))) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    have hge2 : ¬(2 * m < 2) := by
      have hm1 : 1 ≤ m := pos_iff_one_le.mp hm
      exact not_lt.mpr (by calc (2 : V) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * m := mul_le_mul_left hm1)
    have hdiv : (2 * m) / 2 = m := by
      rw [mul_comm (2 : V) m]; simp
    have hmod : (2 * m) % 2 = 0 := by
      rw [mul_comm (2 : V) m]; simp
    rw [bnumStateAux_succ 0 (2 * m), bnumStateAux_zero, bnumStateAux_zero]
    simp only [pi₁_pair, pi₂_pair, hge2, hmod, hdiv, ↓reduceIte]
    refine ⟨trivial, by ring, by ring, by ring, trivial, trivial⟩
  | succ k ih =>
    obtain ⟨ihC, ihPC, ihPL, ihPP, ihSC, ihSL⟩ := ih
    rw [bnumStateAux_succ (k + 1) (2 * m), bnumStateAux_succ k m, ihC]
    by_cases hlt : π₁ (bnumStateAux k m) < 2
    · simp only [hlt, ↓reduceIte]
      exact ⟨ihC, ihPC, ihPL, ihPP, ihSC, ihSL⟩
    · by_cases hr : π₁ (bnumStateAux k m) % 2 = 0
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ihPC, ihPL, ihPP, ihSC, ihSL]
        refine ⟨trivial, by ring, by ring, by ring, rfl, rfl⟩
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ihPC, ihPL, ihPP, ihSC, ihSL]
        refine ⟨trivial, by ring, by ring, by ring, rfl, rfl⟩

private lemma bnumStateAux_step_odd {m : V} (hm : 0 < m) (k : V) :
    π₁ (bnumStateAux (k + 1) (2 * m + 1)) = π₁ (bnumStateAux k m) ∧
    π₁ (π₁ (π₂ (bnumStateAux (k + 1) (2 * m + 1)))) =
      (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) +
        (32 * 32 * 32 * 32 * 32) * π₁ (π₁ (π₂ (bnumStateAux k m))) ∧
    π₂ (π₁ (π₂ (bnumStateAux (k + 1) (2 * m + 1)))) = 5 + π₂ (π₁ (π₂ (bnumStateAux k m))) ∧
    π₁ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m + 1)))) =
      (32 * 32 * 32 * 32 * 32) * π₁ (π₂ (π₂ (bnumStateAux k m))) ∧
    π₁ (π₂ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m + 1))))) =
      π₁ (π₂ (π₂ (π₂ (bnumStateAux k m)))) +
        Exp.exp (5 * π₂ (π₂ (π₂ (π₂ (bnumStateAux k m))))) * 2 ∧
    π₂ (π₂ (π₂ (π₂ (bnumStateAux (k + 1) (2 * m + 1))))) =
      π₂ (π₂ (π₂ (π₂ (bnumStateAux k m)))) + 1 := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    have hge2 : ¬(2 * m + 1 < 2) := by
      have hm1 : 1 ≤ m := pos_iff_one_le.mp hm
      exact not_lt.mpr (by calc (2 : V) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * m := mul_le_mul_left hm1
        _ ≤ 2 * m + 1 := le_self_add)
    have h12 : (1 : V) < 2 := one_lt_two
    have hdiv : (2 * m + 1) / 2 = m := by
      have h := div_mul_add m (2 : V) (r := 1) h12
      simpa [mul_comm] using h
    have hmod : (2 * m + 1) % 2 = 1 := by
      have h := mod_add_mul (1 : V) m (by norm_num : (0 : V) < 2)
      rw [add_comm (1 : V), mul_comm m (2 : V)] at h
      rw [h, mod_eq_self_of_lt h12]
    have hmod0 : (2 * m + 1) % 2 ≠ 0 := by rw [hmod]; exact Arithmetic.one_ne_zero
    rw [bnumStateAux_succ 0 (2 * m + 1), bnumStateAux_zero, bnumStateAux_zero]
    simp only [pi₁_pair, pi₂_pair, hge2, hmod0, hdiv, ↓reduceIte]
    refine ⟨trivial, by ring, by ring, by ring, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨ihC, ihPC, ihPL, ihPP, ihSC, ihSL⟩ := ih
    rw [bnumStateAux_succ (k + 1) (2 * m + 1), bnumStateAux_succ k m, ihC]
    by_cases hlt : π₁ (bnumStateAux k m) < 2
    · simp only [hlt, ↓reduceIte]
      exact ⟨ihC, ihPC, ihPL, ihPP, ihSC, ihSL⟩
    · by_cases hr : π₁ (bnumStateAux k m) % 2 = 0
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ihPC, ihPL, ihPP, ihSC, ihSL]
        refine ⟨trivial, by ring, by ring, by ring, rfl, rfl⟩
      · simp only [hlt, hr, ↓reduceIte, pi₁_pair, pi₂_pair]
        rw [ihPC, ihPL, ihPP, ihSC, ihSL, exp_five_mul_succ]
        refine ⟨trivial, by ring, by ring, by ring, by ring, by ring⟩

@[simp] lemma bnumCodeV_zero : bnumCodeV (0 : V) = 1 := by
  simp [bnumCodeV]

@[simp] lemma bnumLenV_zero : bnumLenV (0 : V) = 1 := by
  simp [bnumLenV]

@[simp] lemma bnumPowV_zero : bnumPowV (0 : V) = 32 := by
  simp [bnumPowV, exp_five_eq_32_ps]

private lemma bnumStateAux_one_one : bnumStateAux (1 : V) 1 = ⟪1, ⟪⟪0, 0⟫, ⟪1, ⟪0, 0⟫⟫⟫⟫ := by
  have h10 : (1 : V) = 0 + 1 := (zero_add 1).symm
  conv_lhs => rw [h10]
  rw [bnumStateAux_succ 0 (0 + 1), bnumStateAux_zero, pi₁_pair, ← h10]
  simp

@[simp] lemma bnumCodeV_one : bnumCodeV (1 : V) = 2 := by
  simp [bnumCodeV, bnumStateAux_one_one, one_add_one_eq_two]

@[simp] lemma bnumLenV_one : bnumLenV (1 : V) = 1 := by
  simp [bnumLenV, bnumStateAux_one_one]

@[simp] lemma bnumPowV_one : bnumPowV (1 : V) = 32 := by
  simp [bnumPowV, bnumLenV_one, exp_five_eq_32_ps]

theorem bnumLenV_even {m : V} (hm : 0 < m) :
    bnumLenV (2 * m) = 4 + bnumLenV m := by
  simp only [bnumLenV, length_two_mul_of_pos hm]
  obtain ⟨_, _, hPL, _, _, hSL⟩ := bnumStateAux_step_even hm ‖m‖
  rw [hPL, hSL]; ring

theorem bnumLenV_odd {m : V} (hm : 0 < m) :
    bnumLenV (2 * m + 1) = 6 + bnumLenV m := by
  simp only [bnumLenV, length_two_mul_add_one]
  obtain ⟨_, _, hPL, _, _, hSL⟩ := bnumStateAux_step_odd hm ‖m‖
  rw [hPL, hSL]; ring

theorem bnumPowV_even {m : V} (hm : 0 < m) :
    bnumPowV (2 * m) = (32 * 32 * 32 * 32) * bnumPowV m := by
  simp only [bnumPowV, bnumLenV_even hm, exp_five_mul_add]
  have h4 : Exp.exp (5 * (4 : V)) = 32 * 32 * 32 * 32 := by
    have : (5 * (4 : V)) = 5 + (5 + (5 + 5)) := by ring
    rw [this, exp_add, exp_add, exp_add, exp_five_eq_32_ps]; ring
  rw [h4]

theorem bnumPowV_odd {m : V} (hm : 0 < m) :
    bnumPowV (2 * m + 1) = (32 * 32 * 32 * 32 * 32 * 32) * bnumPowV m := by
  simp only [bnumPowV, bnumLenV_odd hm, exp_five_mul_add]
  have h6 : Exp.exp (5 * (6 : V)) = 32 * 32 * 32 * 32 * 32 * 32 := by
    have : (5 * (6 : V)) = 5 + (5 + (5 + (5 + (5 + 5)))) := by ring
    rw [this, exp_add, exp_add, exp_add, exp_add, exp_add, exp_five_eq_32_ps]; ring
  rw [h6]

theorem bnumCodeV_even {m : V} (hm : 0 < m) :
    bnumCodeV (2 * m) =
      (4 + 32 * (3 + 32 * (2 + 32 * 2))) + (32 * 32 * 32 * 32) * bnumCodeV m := by
  simp only [bnumCodeV, length_two_mul_of_pos hm]
  obtain ⟨hC, hPC, _, hPP, hSC, _⟩ := bnumStateAux_step_even hm ‖m‖
  rw [hC, hPC, hPP, hSC]; ring

theorem bnumCodeV_odd {m : V} (hm : 0 < m) :
    bnumCodeV (2 * m + 1) =
      (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) +
      (32 * 32 * 32 * 32 * 32) * (bnumCodeV m + bnumPowV m * 2) := by
  simp only [bnumCodeV, bnumPowV, bnumLenV, length_two_mul_add_one]
  obtain ⟨hC, hPC, _, hPP, hSC, _⟩ := bnumStateAux_step_odd hm ‖m‖
  have hpp := bnumStateAux_prePow_eq m ‖m‖
  rw [hC, hPC, hPP, hSC]
  have hpow : Exp.exp (5 * (π₂ (π₁ (π₂ (bnumStateAux ‖m‖ m))) + 1 +
      π₂ (π₂ (π₂ (π₂ (bnumStateAux ‖m‖ m)))))) =
      π₁ (π₂ (π₂ (bnumStateAux ‖m‖ m))) * 32 *
        Exp.exp (5 * π₂ (π₂ (π₂ (π₂ (bnumStateAux ‖m‖ m))))) := by
    rw [hpp, exp_five_mul_add, exp_five_mul_add, mul_one, exp_five_eq_32_ps]
  rw [hpow]; ring

theorem bnumLenV_le (n : V) : bnumLenV n ≤ 6 * ‖n‖ + 1 := by
  induction n using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp [bnumLenV_one]
      · have hge2 : (2 : V) ≤ n := two_le_of_ne_zero_ne_one h0 h1
        set q := n / 2
        set r := n % 2
        have hq_pos : 0 < q := div_two_pos_of_two_le hge2
        have hr_lt : r < 2 := mod_lt n (by norm_num)
        have hdiv : 2 * q + r = n := div_add_mod n 2
        have hq_lt : q < n := by
          calc q < q + q := lt_add_of_pos_right q hq_pos
            _ = 2 * q := (two_mul q).symm
            _ ≤ 2 * q + r := le_self_add
            _ = n := hdiv
        have ihq := ih q hq_lt
        rcases eq_zero_or_pos r with hr0 | hrpos
        · have hn : n = 2 * q := by rw [← hdiv, hr0, add_zero]
          rw [hn, bnumLenV_even hq_pos, length_two_mul_of_pos hq_pos]
          have h46 : (4 : V) ≤ 6 := by norm_num
          calc 4 + bnumLenV q ≤ 4 + (6 * ‖q‖ + 1) := add_le_add (le_refl 4) ihq
            _ = (6 * ‖q‖ + 4) + 1 := by ring
            _ ≤ (6 * ‖q‖ + 6) + 1 := add_le_add (add_le_add (le_refl _) h46) (le_refl 1)
            _ = 6 * (‖q‖ + 1) + 1 := by ring
        · have hr1 : r = 1 :=
            le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr_lt))
              (pos_iff_one_le.mp hrpos)
          have hn : n = 2 * q + 1 := by rw [← hdiv, hr1]
          rw [hn, bnumLenV_odd hq_pos, length_two_mul_add_one]
          calc 6 + bnumLenV q ≤ 6 + (6 * ‖q‖ + 1) := add_le_add (le_refl 6) ihq
            _ = 6 * (‖q‖ + 1) + 1 := by ring

theorem bnumCodeV_lt_bnumPowV (n : V) : bnumCodeV n < bnumPowV n := by
  induction n using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp only [bnumCodeV_zero, bnumPowV_zero]; norm_num
    · by_cases h1 : n = 1
      · subst h1; simp only [bnumCodeV_one, bnumPowV_one]; norm_num
      · have hge2 : (2 : V) ≤ n := two_le_of_ne_zero_ne_one h0 h1
        set q := n / 2; set r := n % 2
        have hq_pos : 0 < q := div_two_pos_of_two_le hge2
        have hr_lt : r < 2 := mod_lt n (by norm_num)
        have hdiv : 2 * q + r = n := div_add_mod n 2
        have hq_lt : q < n := by
          calc q < q + q := lt_add_of_pos_right q hq_pos
            _ = 2 * q := (two_mul q).symm
            _ ≤ 2 * q + r := le_self_add
            _ = n := hdiv
        have ihq := ih q hq_lt
        rcases eq_zero_or_pos r with hr0 | hrpos
        · have hn : n = 2 * q := by rw [← hdiv, hr0, add_zero]
          rw [hn, bnumCodeV_even hq_pos, bnumPowV_even hq_pos]
          have hpre : (4 + 32 * (3 + 32 * (2 + 32 * 2)) : V) < 32 * 32 * 32 * 32 := by norm_num
          calc (4 + 32 * (3 + 32 * (2 + 32 * 2))) + (32 * 32 * 32 * 32) * bnumCodeV q
              < (32 * 32 * 32 * 32) + (32 * 32 * 32 * 32) * bnumCodeV q :=
                add_lt_add_of_lt_of_le hpre (le_refl _)
            _ = (32 * 32 * 32 * 32) * (bnumCodeV q + 1) := by ring
            _ ≤ (32 * 32 * 32 * 32) * bnumPowV q := mul_le_mul_left (lt_iff_succ_le.mp ihq)
        · have hr1 : r = 1 :=
            le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr_lt))
              (pos_iff_one_le.mp hrpos)
          have hn : n = 2 * q + 1 := by rw [← hdiv, hr1]
          rw [hn, bnumCodeV_odd hq_pos, bnumPowV_odd hq_pos]
          have hpre : (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2))) : V) <
              32 * 32 * 32 * 32 * 32 := by norm_num
          have hmid : bnumCodeV q + bnumPowV q * 2 + 1 ≤ 32 * bnumPowV q := by
            have h1' : bnumCodeV q + 1 ≤ bnumPowV q := lt_iff_succ_le.mp ihq
            have h3 : (3 : V) ≤ 32 := by norm_num
            calc bnumCodeV q + bnumPowV q * 2 + 1
                = (bnumCodeV q + 1) + 2 * bnumPowV q := by ring
              _ ≤ bnumPowV q + 2 * bnumPowV q := add_le_add h1' (le_refl _)
              _ = 3 * bnumPowV q := by ring
              _ ≤ 32 * bnumPowV q := mul_le_mul_right h3
          calc (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) +
                (32 * 32 * 32 * 32 * 32) * (bnumCodeV q + bnumPowV q * 2)
              < (32 * 32 * 32 * 32 * 32) +
                (32 * 32 * 32 * 32 * 32) * (bnumCodeV q + bnumPowV q * 2) :=
                add_lt_add_of_lt_of_le hpre (le_refl _)
            _ = (32 * 32 * 32 * 32 * 32) * (bnumCodeV q + bnumPowV q * 2 + 1) := by ring
            _ ≤ (32 * 32 * 32 * 32 * 32) * (32 * bnumPowV q) := mul_le_mul_left hmid
            _ = (32 * 32 * 32 * 32 * 32 * 32) * bnumPowV q := by ring

theorem bnumCodeV_pos (n : V) : 0 < bnumCodeV n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp only [bnumCodeV_one]; norm_num
    · have hge2 : (2 : V) ≤ n := two_le_of_ne_zero_ne_one h0 h1
      set q := n / 2; set r := n % 2
      have hq_pos : 0 < q := div_two_pos_of_two_le hge2
      have hr_lt : r < 2 := mod_lt n (by norm_num)
      have hdiv : 2 * q + r = n := div_add_mod n 2
      rcases eq_zero_or_pos r with hr0 | hrpos
      · have hn : n = 2 * q := by rw [← hdiv, hr0, add_zero]
        rw [hn, bnumCodeV_even hq_pos]
        exact lt_of_lt_of_le (by norm_num) le_self_add
      · have hr1 : r = 1 :=
          le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr_lt))
            (pos_iff_one_le.mp hrpos)
        have hn : n = 2 * q + 1 := by rw [← hdiv, hr1]
        rw [hn, bnumCodeV_odd hq_pos]
        exact lt_of_lt_of_le (by norm_num) le_self_add

private lemma flipTokV_le_six {t : V} (ht : t < 7) : flipTokV t = t :=
  (flipTokV_eq_of_FlipTokRelV (Or.inl ⟨ht, rfl⟩)).symm

private lemma base32DualV_append_bnum (y k : V) :
    ∀ c < Exp.exp (5 * k), base32DualV c = c → base32PowV c = Exp.exp (5 * k) →
      base32DualV (c + Exp.exp (5 * k) * y) = c + Exp.exp (5 * k) * base32DualV y ∧
      base32PowV (c + Exp.exp (5 * k) * y) = Exp.exp (5 * k) * base32PowV y := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    intro c hc _ _
    rw [mul_zero, exp_zero] at hc ⊢
    have hc0 : c = 0 := lt_one_iff_eq_zero.mp hc
    subst hc0
    simp
  | succ k ih =>
    intro c hc hD hP
    have hp' : Exp.exp (5 * (k + 1)) = 32 * Exp.exp (5 * k) := exp_five_mul_succ k
    set d := c % 32
    set q := c / 32
    have hd : d < 32 := mod_lt c (by norm_num)
    have hcdq : d + 32 * q = c := by rw [add_comm, div_add_mod]
    have hq_lt : q < Exp.exp (5 * k) := by
      have h1 : 32 * q < 32 * Exp.exp (5 * k) := by
        calc 32 * q ≤ d + 32 * q := le_add_self
          _ = c := hcdq
          _ < Exp.exp (5 * (k + 1)) := hc
          _ = 32 * Exp.exp (5 * k) := hp'
      exact (mul_lt_mul_iff_right₀ (by norm_num : (0 : V) < 32)).mp h1
    have hc_pos : 0 < c := by
      rcases eq_zero_or_pos c with rfl | hpos
      · simp only [base32PowV_zero] at hP
        rw [hp'] at hP
        have h32 : (32 : V) ≤ 32 * Exp.exp (5 * k) := by
          calc (32 : V) = 32 * 1 := (mul_one _).symm
            _ ≤ 32 * Exp.exp (5 * k) := mul_le_mul_left (pos_iff_one_le.mp (exp_pos _))
        rw [← hP] at h32
        exact (not_lt_of_ge h32 (by norm_num)).elim
      · exact hpos
    have hDc := base32DualV_cons hd (hcdq.symm ▸ hc_pos)
    have hPc := base32PowV_cons hd (hcdq.symm ▸ hc_pos)
    rw [hcdq, hD] at hDc
    rw [hcdq, hP, hp'] at hPc
    have hPq : base32PowV q = Exp.exp (5 * k) :=
      mul_left_cancel₀ (by norm_num : (32 : V) ≠ 0) hPc.symm
    have hDq : base32DualV q = q := by
      have hft_lt : flipTokV d < 32 := by
        by_cases h16 : d ≤ 16
        · exact flipTokV_lt_32 h16
        · have h16' : (16 : V) < d := not_le.mp h16
          have hfeq : flipTokV d = d :=
            (flipTokV_eq_of_FlipTokRelV (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h16', rfl⟩)))))))))))).symm
          rw [hfeq]; exact hd
      have heq : d + 32 * q = flipTokV d + 32 * base32DualV q := hcdq.trans hDc
      have hq1 : (d + 32 * q) / 32 = q := by
        rw [add_comm, mul_comm]; exact div_mul_add q 32 hd
      have hq2 : (flipTokV d + 32 * base32DualV q) / 32 = base32DualV q := by
        rw [add_comm, mul_comm]; exact div_mul_add (base32DualV q) 32 hft_lt
      rw [← hq2, ← heq, hq1]
    have hfd : flipTokV d = d := by
      have heq : d + 32 * q = flipTokV d + 32 * q := by rw [hcdq, hDc, hDq]
      exact (add_right_cancel heq).symm
    have hsum : c + Exp.exp (5 * (k + 1)) * y = d + 32 * (q + Exp.exp (5 * k) * y) := by
      rw [← hcdq, hp']; ring
    have hsum_pos : 0 < d + 32 * (q + Exp.exp (5 * k) * y) := by
      rw [← hsum]; exact lt_of_lt_of_le hc_pos le_self_add
    obtain ⟨ihD, ihP⟩ := ih q hq_lt hDq hPq
    rw [hsum, base32DualV_cons hd hsum_pos, base32PowV_cons hd hsum_pos, hfd, ihD, ihP]
    refine ⟨?_, ?_⟩
    · rw [← hcdq, hp']; ring
    · rw [hp']; ring

theorem base32DualV_bnumCodeV_and_pow (n : V) :
    base32DualV (bnumCodeV n) = bnumCodeV n ∧ base32PowV (bnumCodeV n) = bnumPowV n := by
  induction n using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp only [bnumCodeV_zero, bnumPowV_zero]
      have h1 : (1 : V) = 1 + 32 * 0 := by ring
      rw [h1, base32DualV_cons (by norm_num) (by norm_num),
        base32PowV_cons (by norm_num) (by norm_num), flipTokV_le_six (by norm_num)]
      simp
    · by_cases h1 : n = 1
      · subst h1
        simp only [bnumCodeV_one, bnumPowV_one]
        have h2 : (2 : V) = 2 + 32 * 0 := by ring
        rw [h2, base32DualV_cons (by norm_num) (by norm_num),
          base32PowV_cons (by norm_num) (by norm_num), flipTokV_le_six (by norm_num)]
        simp
      · have hge2 : (2 : V) ≤ n := two_le_of_ne_zero_ne_one h0 h1
        set q := n / 2; set r := n % 2
        have hq_pos : 0 < q := div_two_pos_of_two_le hge2
        have hr_lt : r < 2 := mod_lt n (by norm_num)
        have hdiv : 2 * q + r = n := div_add_mod n 2
        have hq_lt : q < n := by
          calc q < q + q := lt_add_of_pos_right q hq_pos
            _ = 2 * q := (two_mul q).symm
            _ ≤ 2 * q + r := le_self_add
            _ = n := hdiv
        obtain ⟨ihD, ihP⟩ := ih q hq_lt
        have hstep : ∀ (d x : V), d < 7 → 0 < d + 32 * x →
            base32DualV (d + 32 * x) = d + 32 * base32DualV x ∧
            base32PowV (d + 32 * x) = 32 * base32PowV x := fun d x hd hpos => by
          have hd32 : d < 32 := lt_trans hd (by norm_num)
          rw [base32DualV_cons hd32 hpos, base32PowV_cons hd32 hpos, flipTokV_le_six hd]
          exact ⟨rfl, rfl⟩
        rcases eq_zero_or_pos r with hr0 | hrpos
        · have hn : n = 2 * q := by rw [← hdiv, hr0, add_zero]
          rw [hn, bnumCodeV_even hq_pos, bnumPowV_even hq_pos]
          have hrew : (4 + 32 * (3 + 32 * (2 + 32 * 2))) + (32 * 32 * 32 * 32) * bnumCodeV q =
              4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * bnumCodeV q))) := by ring
          rw [hrew]
          have h1' := hstep 2 (bnumCodeV q) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h2' := hstep 2 (2 + 32 * bnumCodeV q) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h3' := hstep 3 (2 + 32 * (2 + 32 * bnumCodeV q)) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h4' := hstep 4 (3 + 32 * (2 + 32 * (2 + 32 * bnumCodeV q))) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          rw [h4'.1, h3'.1, h2'.1, h1'.1, ihD, h4'.2, h3'.2, h2'.2, h1'.2, ihP]
          exact ⟨by ring, by ring⟩
        · have hr1 : r = 1 :=
            le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr_lt))
              (pos_iff_one_le.mp hrpos)
          have hn : n = 2 * q + 1 := by rw [← hdiv, hr1]
          rw [hn, bnumCodeV_odd hq_pos, bnumPowV_odd hq_pos]
          have h2d : base32DualV (2 : V) = 2 ∧ base32PowV (2 : V) = 32 := by
            have := hstep 2 0 (by norm_num) (by norm_num)
            simpa using this
          have happ := base32DualV_append_bnum 2 (bnumLenV q) (bnumCodeV q)
            (bnumCodeV_lt_bnumPowV q) ihD ihP
          rw [h2d.1, h2d.2] at happ
          change base32DualV (bnumCodeV q + bnumPowV q * 2) = bnumCodeV q + bnumPowV q * 2 ∧
            base32PowV (bnumCodeV q + bnumPowV q * 2) = bnumPowV q * 32 at happ
          set mid := bnumCodeV q + bnumPowV q * 2
          have hrew : (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) +
              (32 * 32 * 32 * 32 * 32) * mid =
              3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * mid)))) := by ring
          rw [hrew]
          have h1' := hstep 2 mid (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h2' := hstep 2 (2 + 32 * mid) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h3' := hstep 3 (2 + 32 * (2 + 32 * mid)) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h4' := hstep 4 (3 + 32 * (2 + 32 * (2 + 32 * mid))) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          have h5' := hstep 3 (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * mid)))) (by norm_num) (lt_of_lt_of_le (by norm_num) le_self_add)
          rw [h5'.1, h4'.1, h3'.1, h2'.1, h1'.1, happ.1, h5'.2, h4'.2, h3'.2, h2'.2, h1'.2, happ.2]
          exact ⟨by ring, by ring⟩

end BnumISigma1

section BnumNat

theorem bnum_nat_all (n : ℕ) :
    bnumCodeV (V := ℕ) n = termCode (bnum n) ∧
    bnumLenV (V := ℕ) n = (toksOfTerm (bnum n)).length ∧
    bnumPowV (V := ℕ) n = 32 ^ (toksOfTerm (bnum n)).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨?_, ?_, ?_⟩
      · simp [bnum, bnumAux_zero, termCode, toksOfTerm, encodeTokens, TOK_ZERO]
      · simp [bnum, bnumAux_zero, toksOfTerm]
      · simp [bnum, bnumAux_zero, toksOfTerm, nat_ofNat_eq]
    | 1 =>
      refine ⟨?_, ?_, ?_⟩
      · simp [bnum, bnumAux_one, termCode, toksOfTerm, encodeTokens, TOK_ONE, nat_ofNat_eq]
      · simp [bnum, bnumAux_one, toksOfTerm]
      · simp [bnum, bnumAux_one, toksOfTerm, nat_ofNat_eq]
    | k + 2 =>
      set q := (k + 2) / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨ihC, ihL, ihP⟩ := ih q hq_lt
      by_cases hmod : (k + 2) % 2 = 0
      · have hkn : k + 2 = 2 * q := by omega
        have hC := bnumCodeV_even (V := ℕ) (m := q) hq_pos
        have hL := bnumLenV_even (V := ℕ) (m := q) hq_pos
        have hP := bnumPowV_even (V := ℕ) (m := q) hq_pos
        simp only [nat_ofNat_eq, ihC, ihL, ihP] at hC hL hP
        rw [hkn, bnum, bnumAux_eq_even hq_pos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hC]
          simp only [termCode, bnum, toksOfTerm, List.cons_append, List.nil_append, encodeTokens,
            TOK_MUL, TOK_ADD, TOK_ONE, TOK_BASE, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · rw [hL]
          simp only [bnum, toksOfTerm, List.length_cons, List.length_append, List.length_nil,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        · rw [hP]
          simp only [bnum, toksOfTerm, List.length_cons, List.length_append, List.length_nil,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show 0 + 1 + (0 + 1) + 1 + (toksOfTerm (bnumAux q : ClosedSemiterm ℒₒᵣ 0)).length + 1 =
              (toksOfTerm (bnumAux q : ClosedSemiterm ℒₒᵣ 0)).length + 4 by omega, pow_add]
          ring
      · have hkn : k + 2 = 2 * q + 1 := by omega
        have hC := bnumCodeV_odd (V := ℕ) (m := q) hq_pos
        have hL := bnumLenV_odd (V := ℕ) (m := q) hq_pos
        have hP := bnumPowV_odd (V := ℕ) (m := q) hq_pos
        simp only [nat_ofNat_eq, ihC, ihL, ihP] at hC hL hP
        rw [hkn, bnum, bnumAux_eq_odd hq_pos]
        refine ⟨?_, ?_, ?_⟩
        · rw [hC]
          simp only [termCode, bnum, toksOfTerm, List.cons_append, List.nil_append, encodeTokens,
            encodeTokens_append, TOK_MUL, TOK_ADD, TOK_ONE, TOK_BASE,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · rw [hL]
          simp only [bnum, toksOfTerm, List.length_cons, List.length_append, List.length_nil,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        · rw [hP]
          simp only [bnum, toksOfTerm, List.length_cons, List.length_append, List.length_nil,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show 0 + 1 + (0 + 1) + 1 +
              (toksOfTerm (bnumAux q : ClosedSemiterm ℒₒᵣ 0)).length + 1 + (0 + 1) + 1 =
              (toksOfTerm (bnumAux q : ClosedSemiterm ℒₒᵣ 0)).length + 6 by omega, pow_add]
          ring

theorem bnumCodeV_nat (n : ℕ) : bnumCodeV (V := ℕ) n = termCode (bnum n) :=
  (bnum_nat_all n).1

theorem bnumLenV_nat (n : ℕ) : bnumLenV (V := ℕ) n = (toksOfTerm (bnum n)).length :=
  (bnum_nat_all n).2.1

theorem bnumPowV_nat (n : ℕ) : bnumPowV (V := ℕ) n = 32 ^ (toksOfTerm (bnum n)).length :=
  (bnum_nat_all n).2.2

end BnumNat

/-! #### 1.2 General `bnum`-Substitution Code (`substBnumVecV`, `substBnum1V`, `substBnum2V`, `codeBoxV`) -/

/-- Chunk representation of a semiformula's Polish token stream with parameter holes `Fin n`. -/
inductive SubstChunk (n : ℕ) : Type
  | const (tok : ℕ) : SubstChunk n
  | param (i : Fin n) : SubstChunk n

/-- Predicate asserting every constant token in a chunk lies in `[1, M]`. -/
def ChunkOk (M : ℕ) {n : ℕ} : SubstChunk n → Prop
  | .const k => 1 ≤ k ∧ k ≤ M
  | .param _ => True

lemma ChunkOk.mono {M₁ M₂ n : ℕ} (h : M₁ ≤ M₂) {c : SubstChunk n} (hc : ChunkOk M₁ c) :
    ChunkOk M₂ c := by
  cases c with
  | const k => exact ⟨hc.1, le_trans hc.2 h⟩
  | param _ => trivial

/-- Token chunks for a closed term at quantifier depth `d` with `n` outer parameter slots.
Bound indices `< d` stay bound; indices in `[d, d + n)` become parameter holes `param (x - d)`. -/
def chunksOfTerm (n d : ℕ) {k : ℕ} : ClosedSemiterm ℒₒᵣ k → List (SubstChunk n)
  | #x =>
    if x.val < d then (toksOfBvar x.val).map SubstChunk.const
    else if h : x.val - d < n then [.param ⟨x.val - d, h⟩]
    else (toksOfBvar x.val).map SubstChunk.const
  | &x => Empty.elim x
  | .func (arity := 0) .zero _ => [.const TOK_ZERO]
  | .func (arity := 0) .one _ => [.const TOK_ONE]
  | .func (arity := 2) .add v =>
      .const TOK_ADD :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))
  | .func (arity := 2) .mul v =>
      .const TOK_MUL :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))

/-- Token chunks for a semisentence at quantifier depth `d` with `n` outer parameter slots. -/
def chunksOfForm (n : ℕ) : (d : ℕ) → {k : ℕ} → ArithmeticSemisentence k → List (SubstChunk n)
  | _, _, ⊤ => [.const TOK_VERUM]
  | _, _, ⊥ => [.const TOK_FALSUM]
  | d, _, .rel (arity := 2) .eq v =>
      .const TOK_EQ :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))
  | d, _, .nrel (arity := 2) .eq v =>
      .const TOK_NEQ :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))
  | d, _, .rel (arity := 2) .lt v =>
      .const TOK_LT :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))
  | d, _, .nrel (arity := 2) .lt v =>
      .const TOK_NLT :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1))
  | d, _, φ ⋏ ψ =>
      .const TOK_AND :: (chunksOfForm n d φ ++ chunksOfForm n d ψ)
  | d, _, φ ⋎ ψ =>
      .const TOK_OR :: (chunksOfForm n d φ ++ chunksOfForm n d ψ)
  | d, _, ∀¹ φ => .const TOK_ALL :: chunksOfForm n (d + 1) φ
  | d, _, ∃¹ φ => .const TOK_EXS :: chunksOfForm n (d + 1) φ

/-- Flip polarity of every constant token in a chunk list (parameter chunks are terms, fixed). -/
def flipChunk {n : ℕ} : SubstChunk n → SubstChunk n
  | .const t => .const (flipTok t)
  | .param i => .param i

lemma chunksOfTerm_ok (n d : ℕ) {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    ∀ c ∈ chunksOfTerm n d t, ChunkOk 6 c := by
  induction t with
  | bvar x =>
    intro c hc
    simp only [chunksOfTerm] at hc
    split_ifs at hc
    · rcases List.mem_map.mp hc with ⟨m, hm, rfl⟩
      exact toksOfBvar_mem hm
    · simp only [List.mem_singleton] at hc; subst hc; trivial
    · rcases List.mem_map.mp hc with ⟨m, hm, rfl⟩
      exact toksOfBvar_mem hm
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => intro c hc; simp only [chunksOfTerm, List.mem_singleton] at hc; subst hc; exact ⟨by decide, by decide⟩
    | 0, .one => intro c hc; simp only [chunksOfTerm, List.mem_singleton] at hc; subst hc; exact ⟨by decide, by decide⟩
    | 2, .add =>
      intro c hc
      simp only [chunksOfTerm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact ih 0 c h
      · exact ih 1 c h
    | 2, .mul =>
      intro c hc
      simp only [chunksOfTerm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact ih 0 c h
      · exact ih 1 c h

lemma chunksOfForm_ok (n : ℕ) : ∀ (d : ℕ) {k : ℕ} (φ : ArithmeticSemisentence k),
    ∀ c ∈ chunksOfForm n d φ, ChunkOk 16 c
  | _, _, ⊤, c, hc => by simp only [chunksOfForm, List.mem_singleton] at hc; subst hc; exact ⟨by decide, by decide⟩
  | _, _, ⊥, c, hc => by simp only [chunksOfForm, List.mem_singleton] at hc; subst hc; exact ⟨by decide, by decide⟩
  | d, _, .rel (arity := 2) .eq v, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact (chunksOfTerm_ok n d (v 0) c h).mono (by decide)
      · exact (chunksOfTerm_ok n d (v 1) c h).mono (by decide)
  | d, _, .nrel (arity := 2) .eq v, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact (chunksOfTerm_ok n d (v 0) c h).mono (by decide)
      · exact (chunksOfTerm_ok n d (v 1) c h).mono (by decide)
  | d, _, .rel (arity := 2) .lt v, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact (chunksOfTerm_ok n d (v 0) c h).mono (by decide)
      · exact (chunksOfTerm_ok n d (v 1) c h).mono (by decide)
  | d, _, .nrel (arity := 2) .lt v, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact (chunksOfTerm_ok n d (v 0) c h).mono (by decide)
      · exact (chunksOfTerm_ok n d (v 1) c h).mono (by decide)
  | d, _, φ ⋏ ψ, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact chunksOfForm_ok n d φ c h
      · exact chunksOfForm_ok n d ψ c h
  | d, _, φ ⋎ ψ, c, hc => by
      simp only [chunksOfForm, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | h | h
      · exact ⟨by decide, by decide⟩
      · exact chunksOfForm_ok n d φ c h
      · exact chunksOfForm_ok n d ψ c h
  | d, _, ∀¹ φ, c, hc => by
      simp only [chunksOfForm, List.mem_cons] at hc
      rcases hc with rfl | h
      · exact ⟨by decide, by decide⟩
      · exact chunksOfForm_ok n (d + 1) φ c h
  | d, _, ∃¹ φ, c, hc => by
      simp only [chunksOfForm, List.mem_cons] at hc
      rcases hc with rfl | h
      · exact ⟨by decide, by decide⟩
      · exact chunksOfForm_ok n (d + 1) φ c h

lemma map_flipChunk_chunksOfTerm (n d : ℕ) {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    (chunksOfTerm n d t).map flipChunk = chunksOfTerm n d t := by
  have h : ∀ l : List (SubstChunk n), (∀ c ∈ l, ChunkOk 6 c) → l.map flipChunk = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons]
      have ha := hl a (List.mem_cons_self ..)
      have has := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
      cases a with
      | const m => simp only [flipChunk, flipTok_term ha.2, has]
      | param i => simp only [flipChunk, has]
  exact h _ (chunksOfTerm_ok n d t)

lemma chunksOfForm_neg (n : ℕ) : ∀ (d : ℕ) {k : ℕ} (φ : ArithmeticSemisentence k),
    chunksOfForm n d (∼φ) = (chunksOfForm n d φ).map flipChunk
  | _, _, ⊤ => rfl
  | _, _, ⊥ => rfl
  | d, _, .rel (arity := 2) .eq v => by
      change SubstChunk.const TOK_NEQ :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)) =
        flipChunk (.const TOK_EQ) :: ((chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)).map flipChunk)
      rw [List.map_append, map_flipChunk_chunksOfTerm, map_flipChunk_chunksOfTerm]; rfl
  | d, _, .nrel (arity := 2) .eq v => by
      change SubstChunk.const TOK_EQ :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)) =
        flipChunk (.const TOK_NEQ) :: ((chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)).map flipChunk)
      rw [List.map_append, map_flipChunk_chunksOfTerm, map_flipChunk_chunksOfTerm]; rfl
  | d, _, .rel (arity := 2) .lt v => by
      change SubstChunk.const TOK_NLT :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)) =
        flipChunk (.const TOK_LT) :: ((chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)).map flipChunk)
      rw [List.map_append, map_flipChunk_chunksOfTerm, map_flipChunk_chunksOfTerm]; rfl
  | d, _, .nrel (arity := 2) .lt v => by
      change SubstChunk.const TOK_LT :: (chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)) =
        flipChunk (.const TOK_NLT) :: ((chunksOfTerm n d (v 0) ++ chunksOfTerm n d (v 1)).map flipChunk)
      rw [List.map_append, map_flipChunk_chunksOfTerm, map_flipChunk_chunksOfTerm]; rfl
  | d, _, φ ⋏ ψ => by
      change SubstChunk.const TOK_OR :: (chunksOfForm n d (∼φ) ++ chunksOfForm n d (∼ψ)) =
        flipChunk (.const TOK_AND) :: ((chunksOfForm n d φ ++ chunksOfForm n d ψ).map flipChunk)
      rw [List.map_append, chunksOfForm_neg n d φ, chunksOfForm_neg n d ψ]; rfl
  | d, _, φ ⋎ ψ => by
      change SubstChunk.const TOK_AND :: (chunksOfForm n d (∼φ) ++ chunksOfForm n d (∼ψ)) =
        flipChunk (.const TOK_OR) :: ((chunksOfForm n d φ ++ chunksOfForm n d ψ).map flipChunk)
      rw [List.map_append, chunksOfForm_neg n d φ, chunksOfForm_neg n d ψ]; rfl
  | d, _, ∀¹ φ => by
      change SubstChunk.const TOK_EXS :: chunksOfForm n (d + 1) (∼φ) =
        flipChunk (.const TOK_ALL) :: (chunksOfForm n (d + 1) φ).map flipChunk
      rw [chunksOfForm_neg n (d + 1) φ]; rfl
  | d, _, ∃¹ φ => by
      change SubstChunk.const TOK_ALL :: chunksOfForm n (d + 1) (∼φ) =
        flipChunk (.const TOK_EXS) :: (chunksOfForm n (d + 1) φ).map flipChunk
      rw [chunksOfForm_neg n (d + 1) φ]; rfl

section EvalChunks

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Evaluate a chunk list into `(base32Code, tokLen)` inside any `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁`. -/
noncomputable def evalChunksPairV {n : ℕ} : List (SubstChunk n) → (Fin n → V) → V × V
  | [], _ => (0, 0)
  | .const t :: cs, e =>
      let p := evalChunksPairV cs e
      ((t : V) + 32 * p.1, 1 + p.2)
  | .param i :: cs, e =>
      let p := evalChunksPairV cs e
      (bnumCodeV (e i) + bnumPowV (e i) * p.1, bnumLenV (e i) + p.2)

/-- Internalized Gödel number of substituting `bnum (e i)` for `#i` in `φ : ArithmeticSemisentence n`. -/
noncomputable def substBnumVecV {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V) : V :=
  (evalChunksPairV (chunksOfForm n 0 φ) e).1

/-- Internalized token length of substituting `bnum (e i)` for `#i` in `φ`. -/
noncomputable def substBnumVecLenV {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V) : V :=
  (evalChunksPairV (chunksOfForm n 0 φ) e).2

/-- Single-parameter internalized `bnum`-substitution code. -/
noncomputable def substBnum1V (θ : ArithmeticSemisentence 1) (a : V) : V :=
  substBnumVecV θ ![a]

/-- Two-parameter internalized `bnum`-substitution code. -/
noncomputable def substBnum2V (θ : ArithmeticSemisentence 2) (a b : V) : V :=
  substBnumVecV θ ![a, b]

/-- Internalized Gödel number of `boxPA a x` (`restrict = false`) or `boxISigma1 a x` (`restrict = true`). -/
noncomputable def codeBoxV (restrict : Bool) (a x : V) : V :=
  substBnum2V (if restrict then boxISigma1Semi else boxPASemi) a x

lemma evalChunksPairV_append {n : ℕ} (xs ys : List (SubstChunk n)) (e : Fin n → V) :
    (evalChunksPairV (xs ++ ys) e).1 =
      (evalChunksPairV xs e).1 +
        Exp.exp (5 * (evalChunksPairV xs e).2) * (evalChunksPairV ys e).1 ∧
    (evalChunksPairV (xs ++ ys) e).2 =
      (evalChunksPairV xs e).2 + (evalChunksPairV ys e).2 := by
  induction xs with
  | nil => simp [evalChunksPairV]
  | cons c cs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases c with
    | const t =>
      simp only [List.cons_append, evalChunksPairV, ih1, ih2]
      refine ⟨?_, by ring⟩
      rw [exp_five_mul_add, mul_one, exp_five_eq_32_ps]; ring
    | param i =>
      simp only [List.cons_append, evalChunksPairV, ih1, ih2]
      refine ⟨?_, by ring⟩
      rw [exp_five_mul_add]; simp only [bnumPowV]; ring

private lemma flipTokV_nat_cast (t : ℕ) (ht : t ≤ 16) :
    flipTokV (V := V) (t : V) = (flipTok t : V) := by
  have hrel : FlipTokRelV (V := V) (t : V) (flipTok t : V) := by
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first
      | omega
      | (left; exact ⟨by norm_num, rfl⟩)
      | (simp only [FlipTokRelV, flipTok, Nat.cast_ofNat]; norm_num)
  exact (flipTokV_eq_of_FlipTokRelV hrel).symm

lemma evalChunksPairV_dual_and_pow {n : ℕ} (cs : List (SubstChunk n))
    (hmem : ∀ c ∈ cs, ChunkOk 16 c) (e : Fin n → V) :
    base32DualV (evalChunksPairV cs e).1 = (evalChunksPairV (cs.map flipChunk) e).1 ∧
    base32PowV (evalChunksPairV cs e).1 = Exp.exp (5 * (evalChunksPairV cs e).2) := by
  induction cs with
  | nil => simp [evalChunksPairV]
  | cons c cs ih =>
    obtain ⟨ihD, ihP⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem c hx))
    have hc := hmem c (List.mem_cons_self ..)
    cases c with
    | const t =>
      simp only [List.map_cons, flipChunk, evalChunksPairV]
      have ht1 : (1 : V) ≤ (t : V) := by exact_mod_cast hc.1
      have ht32_nat : t < 32 := lt_of_le_of_lt hc.2 (by decide)
      have ht32 : (t : V) < 32 := by exact_mod_cast ht32_nat
      have hpos : (0 : V) < (t : V) + 32 * (evalChunksPairV cs e).1 :=
        lt_of_lt_of_le (lt_of_lt_of_le one_pos ht1) le_self_add
      rw [base32DualV_cons ht32 hpos, base32PowV_cons ht32 hpos,
        flipTokV_nat_cast t hc.2, ihD, ihP, exp_five_mul_add, mul_one, exp_five_eq_32_ps]
      exact ⟨rfl, rfl⟩
    | param i =>
      simp only [List.map_cons, flipChunk, evalChunksPairV, bnumPowV]
      obtain ⟨hbD, hbP⟩ := base32DualV_bnumCodeV_and_pow (e i)
      obtain ⟨hD, hP⟩ := base32DualV_append_bnum (evalChunksPairV cs e).1 (bnumLenV (e i))
        (bnumCodeV (e i)) (bnumCodeV_lt_bnumPowV (e i)) hbD hbP
      rw [hD, hP, ihD, ihP, exp_five_mul_add]
      exact ⟨rfl, rfl⟩

theorem substBnumVecV_neg {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V) :
    base32DualV (substBnumVecV φ e) = substBnumVecV (∼φ) e := by
  simp only [substBnumVecV, chunksOfForm_neg]
  exact (evalChunksPairV_dual_and_pow _ (chunksOfForm_ok n 0 φ) e).1

theorem base32PowV_substBnumVecV {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V) :
    base32PowV (substBnumVecV φ e) = Exp.exp (5 * substBnumVecLenV φ e) :=
  (evalChunksPairV_dual_and_pow _ (chunksOfForm_ok n 0 φ) e).2

theorem substBnumVecV_imp {n : ℕ} (φ ψ : ArithmeticSemisentence n) (e : Fin n → V) :
    substBnumVecV (φ 🡒 ψ) e = codeImpV (substBnumVecV φ e) (substBnumVecV ψ e) := by
  change (evalChunksPairV (chunksOfForm n 0 (∼φ ⋎ ψ)) e).1 = _
  simp only [chunksOfForm, evalChunksPairV, TOK_OR, Nat.cast_ofNat]
  rw [(evalChunksPairV_append _ _ e).1]
  have hdual := substBnumVecV_neg φ e
  have hpow := base32PowV_substBnumVecV φ e
  have hlen : (evalChunksPairV (chunksOfForm n 0 (∼φ)) e).2 = substBnumVecLenV φ e := by
    rw [chunksOfForm_neg]
    have hmap : ∀ (l : List (SubstChunk n)),
        (evalChunksPairV (l.map flipChunk) e).2 = (evalChunksPairV l e).2 := by
      intro l; induction l with
      | nil => rfl
      | cons c cs ih => cases c <;> simp [flipChunk, evalChunksPairV, ih]
    exact hmap _
  rw [hlen, ← hpow, codeImpV, hdual]
  rfl

theorem evalChunksPairV_definable1 (cs : List (SubstChunk 1)) :
    𝚺ᴬ₁-Function₁ (fun a : V => (evalChunksPairV cs ![a]).1) := by
  induction cs with
  | nil =>
    change 𝚺ᴬ₁-Function₁ (fun _ : V => (0 : V))
    definability
  | cons c cs ih =>
    cases c with
    | const t =>
      change 𝚺ᴬ₁-Function₁ (fun a : V => (t : V) + 32 * (evalChunksPairV cs ![a]).1)
      definability
    | param i =>
      fin_cases i
      change 𝚺ᴬ₁-Function₁ (fun a : V => bnumCodeV a + bnumPowV a * (evalChunksPairV cs ![a]).1)
      definability

theorem evalChunksPairV_definable2 (cs : List (SubstChunk 2)) :
    𝚺ᴬ₁-Function₂ (fun a b : V => (evalChunksPairV cs ![a, b]).1) := by
  induction cs with
  | nil =>
    change 𝚺ᴬ₁-Function₂ (fun _ _ : V => (0 : V))
    definability
  | cons c cs ih =>
    cases c with
    | const t =>
      change 𝚺ᴬ₁-Function₂ (fun a b : V => (t : V) + 32 * (evalChunksPairV cs ![a, b]).1)
      definability
    | param i =>
      fin_cases i
      · change 𝚺ᴬ₁-Function₂ (fun a b : V =>
          bnumCodeV a + bnumPowV a * (evalChunksPairV cs ![a, b]).1)
        definability
      · change 𝚺ᴬ₁-Function₂ (fun a b : V =>
          bnumCodeV b + bnumPowV b * (evalChunksPairV cs ![a, b]).1)
        definability

@[definability, simp] instance substBnum1V_definable (θ : ArithmeticSemisentence 1) :
    𝚺ᴬ₁-Function₁ (substBnum1V θ : V → V) :=
  evalChunksPairV_definable1 (chunksOfForm 1 0 θ)

@[definability, simp] instance substBnum1V_definable' (θ : ArithmeticSemisentence 1) (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (substBnum1V θ : V → V) :=
  (substBnum1V_definable θ).of_sigmaOne

@[definability, simp] instance substBnum2V_definable (θ : ArithmeticSemisentence 2) :
    𝚺ᴬ₁-Function₂ (substBnum2V θ : V → V → V) :=
  evalChunksPairV_definable2 (chunksOfForm 2 0 θ)

@[definability, simp] instance substBnum2V_definable' (θ : ArithmeticSemisentence 2) (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (substBnum2V θ : V → V → V) :=
  (substBnum2V_definable θ).of_sigmaOne

@[definability, simp] instance codeBoxV_definable (restrict : Bool) :
    𝚺ᴬ₁-Function₂ (codeBoxV restrict : V → V → V) := by
  unfold codeBoxV; exact substBnum2V_definable _

@[definability, simp] instance codeBoxV_definable' (restrict : Bool) (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (codeBoxV restrict : V → V → V) :=
  (codeBoxV_definable restrict).of_sigmaOne

private lemma chunksOfTerm_closed (d : ℕ) {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    chunksOfTerm 0 d t = (toksOfTerm t).map SubstChunk.const := by
  induction t with
  | bvar x =>
    simp only [chunksOfTerm, toksOfTerm]
    split_ifs <;> first | rfl | omega
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => rfl
    | 0, .one => rfl
    | 2, .add => simp [chunksOfTerm, toksOfTerm, ih 0, ih 1]
    | 2, .mul => simp [chunksOfTerm, toksOfTerm, ih 0, ih 1]

private lemma chunksOfForm_closed : ∀ (d : ℕ) {k : ℕ} (φ : ArithmeticSemisentence k),
    chunksOfForm 0 d φ = (toksOfForm φ).map SubstChunk.const
  | _, _, ⊤ => rfl
  | _, _, ⊥ => rfl
  | d, _, .rel (arity := 2) .eq v => by
      simp [chunksOfForm, toksOfForm, chunksOfTerm_closed d (v 0), chunksOfTerm_closed d (v 1)]
  | d, _, .nrel (arity := 2) .eq v => by
      simp [chunksOfForm, toksOfForm, chunksOfTerm_closed d (v 0), chunksOfTerm_closed d (v 1)]
  | d, _, .rel (arity := 2) .lt v => by
      simp [chunksOfForm, toksOfForm, chunksOfTerm_closed d (v 0), chunksOfTerm_closed d (v 1)]
  | d, _, .nrel (arity := 2) .lt v => by
      simp [chunksOfForm, toksOfForm, chunksOfTerm_closed d (v 0), chunksOfTerm_closed d (v 1)]
  | d, _, φ ⋏ ψ => by
      simp [chunksOfForm, toksOfForm, chunksOfForm_closed d φ, chunksOfForm_closed d ψ]
  | d, _, φ ⋎ ψ => by
      simp [chunksOfForm, toksOfForm, chunksOfForm_closed d φ, chunksOfForm_closed d ψ]
  | d, _, ∀¹ φ => by
      simp [chunksOfForm, toksOfForm, chunksOfForm_closed (d + 1) φ]
  | d, _, ∃¹ φ => by
      simp [chunksOfForm, toksOfForm, chunksOfForm_closed (d + 1) φ]

private lemma evalChunksPairV_map_const {n : ℕ} (ts : List ℕ) (e : Fin n → V) :
    (evalChunksPairV (ts.map SubstChunk.const) e).1 = (encodeTokens ts : V) ∧
    (evalChunksPairV (ts.map SubstChunk.const) e).2 = (ts.length : V) := by
  induction ts with
  | nil => simp [evalChunksPairV, encodeTokens]
  | cons t ts ih =>
    simp only [List.map_cons, evalChunksPairV, ih.1, ih.2, encodeTokens, TOK_BASE,
      List.length_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨trivial, by ring⟩

theorem substBnumVecV_closed (σ : ArithmeticSentence) :
    substBnumVecV (V := V) σ ![] = (sentCode σ : V) := by
  simp only [substBnumVecV, sentCode, chunksOfForm_closed]
  exact (evalChunksPairV_map_const (toksOfForm σ) ![]).1

end EvalChunks

section SubstBnumNat

/-- Expand chunks on `ℕ` into an explicit token list by splicing `toksOfTerm (bnum (e i))`. -/
def expandChunksNat {n : ℕ} (e : Fin n → ℕ) : List (SubstChunk n) → List ℕ
  | [] => []
  | .const t :: cs => t :: expandChunksNat e cs
  | .param i :: cs => toksOfTerm (bnum (e i)) ++ expandChunksNat e cs

private lemma expandChunksNat_append {n : ℕ} (e : Fin n → ℕ)
    (xs ys : List (SubstChunk n)) :
    expandChunksNat e (xs ++ ys) = expandChunksNat e xs ++ expandChunksNat e ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [expandChunksNat, ih, List.append_assoc]

private lemma evalChunksPairV_nat {n : ℕ} (cs : List (SubstChunk n)) (e : Fin n → ℕ) :
    (evalChunksPairV (V := ℕ) cs e).1 = encodeTokens (expandChunksNat e cs) ∧
    (evalChunksPairV (V := ℕ) cs e).2 = (expandChunksNat e cs).length := by
  induction cs with
  | nil => simp [evalChunksPairV, expandChunksNat, encodeTokens]
  | cons c cs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases c with
    | const t =>
      simp only [evalChunksPairV, expandChunksNat, encodeTokens, TOK_BASE, List.length_cons,
        ih1, ih2, nat_ofNat_eq, Arithmetic.natCast_nat]
      exact ⟨trivial, by omega⟩
    | param i =>
      simp only [evalChunksPairV, expandChunksNat, encodeTokens_append, TOK_BASE,
        List.length_append, ih1, ih2, bnumCodeV_nat, bnumLenV_nat, bnumPowV_nat, termCode]
      exact ⟨trivial, trivial⟩

/-- Typed `d`-fold lifting of a closed `bnum` substitution under `d` quantifiers. -/
def rewSubstBnumQ {n : ℕ} (e : Fin n → ℕ) :
    (d : ℕ) → Rew ℒₒᵣ Empty (n + d) Empty d
  | 0 => Rew.subst (fun i => bnum (e i))
  | d + 1 => (rewSubstBnumQ e d).q

private lemma rewSubstBnumQ_bvar {n : ℕ} (e : Fin n → ℕ) :
    ∀ (d : ℕ) (x : Fin (n + d)),
      rewSubstBnumQ e d (#x : ClosedSemiterm ℒₒᵣ (n + d)) =
        if h : x.val < d then #⟨x.val, h⟩
        else bnumAt d (e ⟨x.val - d, by omega⟩)
  | 0, x => by
      simp [rewSubstBnumQ, bnumAt, bnum]
  | d + 1, x => by
      simp only [rewSubstBnumQ]
      cases x using Fin.cases with
      | zero =>
        simp [Rew.q]
      | succ j =>
        have ih := rewSubstBnumQ_bvar e d j
        simp only [Rew.q, Rew.bind_bvar, Matrix.cons_val_succ, Function.comp_apply, Fin.val_succ]
        rw [ih]
        split_ifs with hj1 hj2 hj3
        · simp
        · omega
        · omega
        · have hsub : j.val + 1 - (d + 1) = j.val - d := by omega
          simp only [hsub, bnumAt, rew_bnumAux]

private lemma toksOfTerm_bnumAt {d : ℕ} (k : ℕ) :
    toksOfTerm (bnumAt d k : ClosedSemiterm ℒₒᵣ d) = toksOfTerm (bnum k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnumAt, bnum, bnumAux_zero, toksOfTerm]
    | 1 => simp [bnumAt, bnum, bnumAux_one, toksOfTerm]
    | k + 2 =>
      set q := (k + 2) / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have ihq := ih q hq_lt
      by_cases hmod : (k + 2) % 2 = 0
      · have hk : k + 2 = 2 * q := by omega
        rw [hk, bnumAt, bnum, bnumAux_eq_even hq_pos, bnumAux_eq_even hq_pos]
        simp only [toksOfTerm, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact congrArg (TOK_MUL :: ·) (congrArg (_ ++ ·) ihq)
      · have hk : k + 2 = 2 * q + 1 := by omega
        rw [hk, bnumAt, bnum, bnumAux_eq_odd hq_pos, bnumAux_eq_odd hq_pos]
        simp only [toksOfTerm, Matrix.cons_val_zero, Matrix.cons_val_one]
        simpa [bnumAt, bnum] using ihq

private lemma expandChunksNat_term {n : ℕ} (e : Fin n → ℕ) (d : ℕ)
    (t : ClosedSemiterm ℒₒᵣ (n + d)) :
    expandChunksNat e (chunksOfTerm n d t) =
      toksOfTerm (rewSubstBnumQ e d t) := by
  induction t with
  | bvar x =>
    rw [rewSubstBnumQ_bvar]
    simp only [chunksOfTerm]
    split_ifs with hx hlt
    · have hmap : ∀ l : List ℕ, expandChunksNat e (l.map SubstChunk.const) = l := by
        intro l; induction l with | nil => rfl | cons a as ih => simp [expandChunksNat, ih]
      rw [hmap]; rfl
    · simp [expandChunksNat, toksOfTerm_bnumAt]
    · exfalso; omega
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => simp [chunksOfTerm, expandChunksNat, Rew.func, toksOfTerm]
    | 0, .one => simp [chunksOfTerm, expandChunksNat, Rew.func, toksOfTerm]
    | 2, .add =>
      simp only [chunksOfTerm, expandChunksNat, expandChunksNat_append, Rew.func, toksOfTerm,
        Function.comp_apply, ih 0, ih 1]
    | 2, .mul =>
      simp only [chunksOfTerm, expandChunksNat, expandChunksNat_append, Rew.func, toksOfTerm,
        Function.comp_apply, ih 0, ih 1]

private lemma expandChunksNat_form {n : ℕ} (e : Fin n → ℕ) :
    ∀ (d : ℕ) (φ : ArithmeticSemisentence (n + d)),
      expandChunksNat e (chunksOfForm n d φ) =
        toksOfForm (rewSubstBnumQ e d ▹ φ)
  | _, ⊤ => rfl
  | _, ⊥ => rfl
  | d, .rel (arity := 2) .eq v => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append, expandChunksNat_term,
        Semiformula.rew_rel, toksOfForm]
  | d, .nrel (arity := 2) .eq v => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append, expandChunksNat_term,
        Semiformula.rew_nrel, toksOfForm]
  | d, .rel (arity := 2) .lt v => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append, expandChunksNat_term,
        Semiformula.rew_rel, toksOfForm]
  | d, .nrel (arity := 2) .lt v => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append, expandChunksNat_term,
        Semiformula.rew_nrel, toksOfForm]
  | d, φ ⋏ ψ => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append,
        expandChunksNat_form e d φ, expandChunksNat_form e d ψ]
      rfl
  | d, φ ⋎ ψ => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_append,
        expandChunksNat_form e d φ, expandChunksNat_form e d ψ]
      rfl
  | d, ∀¹ φ => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_form e (d + 1) φ,
        rewSubstBnumQ]
      rfl
  | d, ∃¹ φ => by
      simp only [chunksOfForm, expandChunksNat, expandChunksNat_form e (d + 1) φ,
        rewSubstBnumQ]
      rfl

theorem substBnumVecV_nat {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → ℕ) :
    substBnumVecV (V := ℕ) φ e = sentCode (Semiformula.subst φ (fun i => bnum (e i))) := by
  simp only [substBnumVecV, (evalChunksPairV_nat _ e).1, expandChunksNat_form e 0 φ, sentCode]
  rfl

theorem substBnum1V_nat (θ : ArithmeticSemisentence 1) (a : ℕ) :
    substBnum1V (V := ℕ) θ a = sentCode (Semiformula.subst θ ![bnum a]) := by
  have h := substBnumVecV_nat θ ![a]
  have hv : (fun i : Fin 1 => bnum ((![a] : Fin 1 → ℕ) i)) = ![bnum a] := by
    funext i; fin_cases i; rfl
  rw [hv] at h
  exact h

theorem substBnum2V_nat (θ : ArithmeticSemisentence 2) (a b : ℕ) :
    substBnum2V (V := ℕ) θ a b = sentCode (Semiformula.subst θ ![bnum a, bnum b]) := by
  have h := substBnumVecV_nat θ ![a, b]
  have hv : (fun i : Fin 2 => bnum ((![a, b] : Fin 2 → ℕ) i)) = ![bnum a, bnum b] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h

theorem codeBoxV_nat_PA (k : ℕ) (σ : ArithmeticSentence) :
    codeBoxV (V := ℕ) false k (sentCode σ) = sentCode (boxPA k σ) :=
  substBnum2V_nat boxPASemi k (sentCode σ)

theorem codeBoxV_nat_ISigma1 (k : ℕ) (σ : ArithmeticSentence) :
    codeBoxV (V := ℕ) true k (sentCode σ) = sentCode (boxISigma1 k σ) :=
  substBnum2V_nat boxISigma1Semi k (sentCode σ)

end SubstBnumNat

end InternalBnumCode

end SOA.Logic.ArithPA
