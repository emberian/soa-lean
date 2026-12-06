import SOA.Logic.ArithPA.BoxBasics
import SOA.Logic.ArithPA.PolySigma1.CodeGraphs

set_option autoImplicit false

/-!
# Short proofs of the code of a binary numeral

`codeAt t u w` says that `u` is the code of the numeral of `t` and `w` its length power
(`u = bnumCodeV t` and `w = bnumPowV t`); it is the graph `bnumCodeSemi` at three terms.
`isigma1_bnumCode` proves it at the numerals of `n`, `termCode (bnum n)` and
`32 ^ (toksOfTerm (bnum n)).length`, in length cubic in the bit length of `n`, by recursion on
the bits of `n`.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.BoundedLob (log2_mono log2_add_le log2_two_pow)

/-- `u = bnumCodeV t` and `w = bnumPowV t`: `u` is the code of the numeral of `t` and `w` is
`32` to the number of its tokens. -/
def codeAt {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence n :=
  Semiformula.subst bnumCodeSemi ![t, u, w]

lemma bpRanks_codeAt {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) :
    sigRank (codeAt t u w) ≤ 1 ∧ piRank (codeAt t u w) ≤ 2 := by
  have h := bpRanks_bnumCodeSemi
  show (bpRanks (Rew.subst ![t, u, w] ▹ bnumCodeSemi)).1 ≤ 1 ∧
    (bpRanks (Rew.subst ![t, u, w] ▹ bnumCodeSemi)).2 ≤ 2
  rw [bpRanks_rew]; exact h

lemma lowRank_codeAt {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) : LowRank (codeAt t u w) :=
  ⟨(bpRanks_codeAt t u w).1.trans (by omega), (bpRanks_codeAt t u w).2⟩

lemma eval_codeAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}
    (e : Fin n → V) (t u w : ClosedSemiterm ℒₒᵣ n) :
    V ⊧/e (codeAt t u w) ↔
      Semiterm.val e Empty.elim u = bnumCodeV (Semiterm.val e Empty.elim t) ∧
        Semiterm.val e Empty.elim w = bnumPowV (Semiterm.val e Empty.elim t) := by
  have hv : (Semiterm.val e Empty.elim ∘ ![t, u, w]) =
      ![Semiterm.val e Empty.elim t, Semiterm.val e Empty.elim u,
        Semiterm.val e Empty.elim w] := by
    funext i; fin_cases i <;> rfl
  simp only [codeAt, Semiformula.Evalb, Semiformula.eval_substs, hv]
  exact bnumCodeSemi_eval _ _ _

lemma instNum_codeAt {m : ℕ} (t u w : ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (codeAt t u w) v = codeAt (numSub v t) (numSub v u) (numSub v w) := by
  rw [codeAt, instNum_subst, codeAt]
  congr 1
  funext i; fin_cases i <;> rfl

/-- `0 < t`. -/
def posAt {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence n :=
  Semiformula.subst (“x. 0 < x” : ArithmeticSemisentence 1) ![t]

lemma lowRank_posAt {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) : LowRank (posAt t) := by
  have h : bpRanks (“x. 0 < x” : ArithmeticSemisentence 1) = (0, 0) := rfl
  exact LowRank.subst ⟨by simp [sigRank, h], by simp [piRank, h]⟩ _

lemma eval_posAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}
    (e : Fin n → V) (t : ClosedSemiterm ℒₒᵣ n) :
    V ⊧/e (posAt t) ↔ 0 < Semiterm.val e Empty.elim t := by
  simp [posAt]

lemma instNum_posAt {m : ℕ} (t : ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (posAt t) v = posAt (numSub v t) := by
  rw [posAt, instNum_subst, posAt]
  congr 1
  funext i; fin_cases i; rfl

/-- The numeral of `t` is `2 * h + b` with `h` positive. -/
lemma numSub_bitT_bvar {m : ℕ} (v : Fin m → ℕ) (i : Fin m) (b : Bool) (h : 0 < v i) :
    numSub v (bitT b #i) = bnum (2 * v i + b.toNat) := by
  simp only [numSub, rew_bitT, Rew.subst_bvar]
  exact bitT_bnumAux b h

lemma numSub_tokT_bvar {m : ℕ} (v : Fin m → ℕ) (i : Fin m) {t : ℕ} (ht : t < 32)
    (h : 0 < v i) : numSub v (tokT t #i) = bnum (t + 32 * v i) := by
  simp only [numSub, rew_tokT, Rew.subst_bvar]
  exact tokT_bnumAux ht h

lemma numSub_tokT {m : ℕ} (v : Fin m → ℕ) {t r : ℕ} (ht : t < 32) (hr : 0 < r)
    {u : ClosedSemiterm ℒₒᵣ m} (hu : numSub v u = bnum r) :
    numSub v (tokT t u) = bnum (t + 32 * r) := by
  rw [numSub, rew_tokT]
  rw [numSub] at hu
  rw [hu]
  exact tokT_bnumAux ht hr

/-- The code of the numeral of `n`. -/
def bnumCodeN (n : ℕ) : ℕ := termCode (bnum n)

/-- `32` to the number of tokens of the numeral of `n`. -/
def bnumPowN (n : ℕ) : ℕ := 32 ^ (toksOfTerm (bnum n)).length

lemma bnumCodeN_eq (n : ℕ) : bnumCodeN n = bnumCodeV (V := ℕ) n := (bnumCodeV_nat n).symm

lemma bnumPowN_eq (n : ℕ) : bnumPowN n = bnumPowV (V := ℕ) n := (bnumPowV_nat n).symm

lemma bnumCodeN_pos (n : ℕ) : 0 < bnumCodeN n := by
  rw [bnumCodeN_eq]; exact bnumCodeV_pos (V := ℕ) n

lemma bnumPowN_pos (n : ℕ) : 0 < bnumPowN n := Nat.pow_pos (by decide)

lemma bnumCodeN_lt (n : ℕ) : bnumCodeN n < bnumPowN n := by
  rw [bnumCodeN_eq, bnumPowN_eq]; exact bnumCodeV_lt_bnumPowV (V := ℕ) n

lemma log2_bnumPowN_le (n : ℕ) : Nat.log2 (bnumPowN n) ≤ 30 * Nat.log2 n + 5 := by
  have h : bnumPowN n = 2 ^ (5 * (toksOfTerm (bnum n)).length) := by
    rw [bnumPowN, pow_mul]; rfl
  rw [h, log2_two_pow]
  have := bnum_tokLen_le n
  omega

lemma log2_bnumCodeN_le (n : ℕ) : Nat.log2 (bnumCodeN n) ≤ 30 * Nat.log2 n + 5 :=
  (log2_mono (bnumCodeN_lt n).le).trans (log2_bnumPowN_le n)

/-- A sum of a code and twice a length power has about the bit length of the power. -/
lemma log2_code_add_pow_le (n : ℕ) :
    Nat.log2 (bnumCodeN n + 2 * bnumPowN n) ≤ 30 * Nat.log2 n + 7 := by
  have h : bnumPowN n = 2 ^ (5 * (toksOfTerm (bnum n)).length) := by
    rw [bnumPowN, pow_mul]; rfl
  have hlt := bnumCodeN_lt n
  have h4 : bnumCodeN n + 2 * bnumPowN n ≤ 2 ^ (5 * (toksOfTerm (bnum n)).length + 2) := by
    rw [pow_add, ← h]; omega
  have := log2_mono h4
  rw [log2_two_pow] at this
  have := bnum_tokLen_le n
  omega

lemma bnumCodeN_even {m : ℕ} (hm : 0 < m) :
    bnumCodeN (2 * m) = 4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * bnumCodeN m))) := by
  have h : bnumCodeV (V := ℕ) (2 * m) =
      (4 + 32 * (3 + 32 * (2 + 32 * 2))) + (32 * 32 * 32 * 32) * bnumCodeV (V := ℕ) m :=
    bnumCodeV_even (V := ℕ) hm
  rw [bnumCodeN_eq, bnumCodeN_eq, h]; ring

lemma bnumPowN_even {m : ℕ} (hm : 0 < m) :
    bnumPowN (2 * m) = 0 + 32 * (0 + 32 * (0 + 32 * (0 + 32 * bnumPowN m))) := by
  have h : bnumPowV (V := ℕ) (2 * m) = (32 * 32 * 32 * 32) * bnumPowV (V := ℕ) m :=
    bnumPowV_even (V := ℕ) hm
  rw [bnumPowN_eq, bnumPowN_eq, h]; ring

lemma bnumCodeN_odd {m : ℕ} (hm : 0 < m) :
    bnumCodeN (2 * m + 1) =
      3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (bnumCodeN m + 2 * bnumPowN m))))) := by
  have h : bnumCodeV (V := ℕ) (2 * m + 1) =
      (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * 2)))) +
        (32 * 32 * 32 * 32 * 32) * (bnumCodeV (V := ℕ) m + bnumPowV (V := ℕ) m * 2) :=
    bnumCodeV_odd (V := ℕ) hm
  rw [bnumCodeN_eq, bnumCodeN_eq, bnumPowN_eq, h]; ring

lemma bnumPowN_odd {m : ℕ} (hm : 0 < m) :
    bnumPowN (2 * m + 1) =
      0 + 32 * (0 + 32 * (0 + 32 * (0 + 32 * (0 + 32 * (0 + 32 * bnumPowN m))))) := by
  have h : bnumPowV (V := ℕ) (2 * m + 1) =
      (32 * 32 * 32 * 32 * 32 * 32) * bnumPowV (V := ℕ) m := bnumPowV_odd (V := ℕ) hm
  rw [bnumPowN_eq, bnumPowN_eq, h]; ring

lemma bnumCodeN_zero : bnumCodeN 0 = 1 := by
  rw [bnumCodeN_eq]; exact bnumCodeV_zero (V := ℕ)

lemma bnumPowN_zero : bnumPowN 0 = 32 := by
  rw [bnumPowN_eq]; exact bnumPowV_zero (V := ℕ)

lemma bnumCodeN_one : bnumCodeN 1 = 2 := by
  rw [bnumCodeN_eq]; exact bnumCodeV_one (V := ℕ)

lemma bnumPowN_one : bnumPowN 1 = 32 := by
  rw [bnumPowN_eq]; exact bnumPowV_one (V := ℕ)

/-- Positivity passes from a number to its double, with or without a low bit. -/
def posStep (b : Bool) : ArithmeticSemisentence 1 := posAt #0 🡒 posAt (bitT b #0)

lemma posStep_valid (b : Bool) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 1 → V) : V ⊧/e (posStep b) := by
  rw [posStep, eval_imp, eval_posAt, eval_posAt, val_bitT]
  intro h
  exact lt_of_lt_of_le (by simpa using h) (le_trans (by simp [two_mul]) le_self_add)

/-- The code and length power of the numeral of `2 * m`, for positive `m`. -/
def codeStepEven : ArithmeticSemisentence 3 :=
  posAt #0 🡒 codeAt #0 #1 #2 🡒
    codeAt (bitT false #0) (tokT 4 (tokT 3 (tokT 2 (tokT 2 #1))))
      (tokT 0 (tokT 0 (tokT 0 (tokT 0 #2))))

/-- The code and length power of the numeral of `2 * m + 1`, for positive `m`; `#3` is the sum
of the code of `m` and twice its length power. -/
def codeStepOdd : ArithmeticSemisentence 4 :=
  posAt #0 🡒 codeAt #0 #1 #2 🡒 addAt false #1 (bitT false #2) #3 🡒
    codeAt (bitT true #0) (tokT 3 (tokT 4 (tokT 3 (tokT 2 (tokT 2 #3)))))
      (tokT 0 (tokT 0 (tokT 0 (tokT 0 (tokT 0 (tokT 0 #2))))))

lemma codeStepEven_valid (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 3 → V) :
    V ⊧/e codeStepEven := by
  rw [codeStepEven, eval_imp, eval_imp, eval_posAt, eval_codeAt, eval_codeAt]
  simp only [val_bitT, val_tokT e (show 4 < 32 by decide), val_tokT e (show 3 < 32 by decide),
    val_tokT e (show 2 < 32 by decide), val_tokT e (show 0 < 32 by decide), Semiterm.val_bvar]
  rintro hm ⟨hc, hp⟩
  have hm' : (0 : V) < e 0 := hm
  simp only [Bool.toNat_false, Nat.cast_zero, add_zero]
  rw [bnumCodeV_even hm', bnumPowV_even hm', hc, hp]
  constructor <;> push_cast <;> ring

lemma codeStepOdd_valid (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 4 → V) :
    V ⊧/e codeStepOdd := by
  rw [codeStepOdd, eval_imp, eval_imp, eval_imp, eval_posAt, eval_codeAt, eval_addAt,
    eval_codeAt]
  simp only [val_bitT, val_tokT e (show 4 < 32 by decide), val_tokT e (show 3 < 32 by decide),
    val_tokT e (show 2 < 32 by decide), val_tokT e (show 0 < 32 by decide), Semiterm.val_bvar]
  rintro hm ⟨hc, hp⟩ hs
  have hm' : (0 : V) < e 0 := hm
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, add_zero] at hs ⊢
  rw [bnumCodeV_odd hm', bnumPowV_odd hm', ← hs, hc, hp]
  constructor <;> push_cast <;> ring

/-- **The code of a numeral.** `𝗜𝚺₁` proves that `bnum n` has code `termCode (bnum n)` and
length power `32 ^ (toksOfTerm (bnum n)).length`, in length cubic in the bit length of `n`. -/
theorem isigma1_bnumCode :
    ∃ c : ℕ, ∀ n : ℕ,
      proofSearchISigma1 (c * (Nat.log2 n + 1) ^ 3)
        (codeAt (bnum n) (bnum (bnumCodeN n)) (bnum (bnumPowN n))) = true := by
  obtain ⟨cp, hcp⟩ := exists_uniform (ι := Bool)
    (Q := fun b c => ∀ (v : Fin 1 → ℕ) (L : ℕ), logSum v ≤ L →
      proofSearchISigma1 (c * (L + 1)) (instNum (posStep b) v) = true)
    (fun b a a' haa h v L hL => proofSearchISigma1_mono (Nat.mul_le_mul_right _ haa) (h v L hL))
    (fun b => isigma1_inst_lowRank ((lowRank_posAt _).imp (lowRank_posAt _)) (posStep_valid b))
  obtain ⟨ce, hce⟩ := isigma1_inst_lowRank (φ := codeStepEven)
    ((lowRank_posAt _).imp ((lowRank_codeAt _ _ _).imp (lowRank_codeAt _ _ _)))
    codeStepEven_valid
  obtain ⟨co, hco⟩ := isigma1_inst_lowRank (φ := codeStepOdd)
    ((lowRank_posAt _).imp ((lowRank_codeAt _ _ _).imp
      ((lowRank_addAt _ _ _ _).imp (lowRank_codeAt _ _ _))))
    codeStepOdd_valid
  obtain ⟨K, hK⟩ := isigma1_bnum_add
  -- The numerals `0` and `1`.
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ,
      proofSearchISigma1 c0 (codeAt (bnum 0) (bnum (bnumCodeN 0)) (bnum (bnumPowN 0))) = true ∧
      proofSearchISigma1 c0 (codeAt (bnum 1) (bnum (bnumCodeN 1)) (bnum (bnumPowN 1))) = true ∧
      proofSearchISigma1 c0 (posAt (bnum 1)) = true := by
    obtain ⟨a, ha⟩ := isigma1_inst_lowRank (m := 0)
      (φ := codeAt (bnum 0) (bnum (bnumCodeN 0)) (bnum (bnumPowN 0))) (lowRank_codeAt _ _ _)
      (fun V _ _ e => by
        rw [eval_codeAt]
        simp [bnum, bnumAux_val, bnumCodeN_zero, bnumPowN_zero])
    obtain ⟨b, hb⟩ := isigma1_inst_lowRank (m := 0)
      (φ := codeAt (bnum 1) (bnum (bnumCodeN 1)) (bnum (bnumPowN 1))) (lowRank_codeAt _ _ _)
      (fun V _ _ e => by
        rw [eval_codeAt]
        simp [bnum, bnumAux_val, bnumCodeN_one, bnumPowN_one])
    obtain ⟨d, hd⟩ := isigma1_inst_lowRank (m := 0) (φ := posAt (bnum 1)) (lowRank_posAt _)
      (fun V _ _ e => by rw [eval_posAt]; simp [bnum, bnumAux_val])
    have ha' := ha ![] 0 (by simp [logSum])
    have hb' := hb ![] 0 (by simp [logSum])
    have hd' := hd ![] 0 (by simp [logSum])
    rw [instNum_zero] at ha' hb' hd'
    exact ⟨a + b + d, proofSearchISigma1_mono (by omega) ha',
      proofSearchISigma1_mono (by omega) hb', proofSearchISigma1_mono (by omega) hd'⟩
  -- One halving step costs at most `D L`, for numerals of bit length at most `L`.
  let D : ℕ → ℕ := fun L =>
    (ce + co) * (100 * (L + 1) + 1) + (c0 + L * (cp * (L + 1) + 1)) + K * (100 * (L + 1) + 1) ^ 2
      + 3
  have key : ∀ n : ℕ, 1 ≤ n → ∀ L : ℕ, Nat.log2 n ≤ L →
      proofSearchISigma1 (c0 + Nat.log2 n * (cp * (L + 1) + 1)) (posAt (bnum n)) = true ∧
      proofSearchISigma1 (c0 + Nat.log2 n * D L)
        (codeAt (bnum n) (bnum (bnumCodeN n)) (bnum (bnumPowN n))) = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn L hL
      by_cases h1 : n = 1
      · subst h1
        exact ⟨proofSearchISigma1_mono (Nat.le_add_right _ _) hc0.2.2,
          proofSearchISigma1_mono (Nat.le_add_right _ _) hc0.2.1⟩
      · have hn2 : 2 ≤ n := by omega
        set m := n / 2 with hm
        have hm1 : 1 ≤ m := by omega
        have hlog : Nat.log2 m + 1 = Nat.log2 n := log2_half_succ hn2
        obtain ⟨ihp, ihc⟩ := ih m (by omega) hm1 L (by omega)
        have hlp := log2_bnumPowN_le m
        have hlc := log2_bnumCodeN_le m
        have hcpos := bnumCodeN_pos m
        have hppos := bnumPowN_pos m
        -- positivity of `n`
        obtain ⟨b, hb⟩ : ∃ b : Bool, n = 2 * m + b.toNat :=
          ⟨decide (n % 2 = 1), by rw [toNat_decide_mod_two]; omega⟩
        have hpstep := hcp b ![m] L (by
          simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, add_zero]
          omega)
        rw [posStep, instNum_imp, instNum_posAt, instNum_posAt, numSub_bvar,
          numSub_bitT_bvar _ 0 b hm1] at hpstep
        simp only [Matrix.cons_val_zero] at hpstep
        rw [← hb] at hpstep
        have hpos := proofSearchISigma1_mp hpstep ihp
        have hposbound : c0 + Nat.log2 m * (cp * (L + 1) + 1) ≤ c0 + L * (cp * (L + 1) + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        refine ⟨proofSearchISigma1_mono ?_ hpos, ?_⟩
        · have e : Nat.log2 n * (cp * (L + 1) + 1) =
              Nat.log2 m * (cp * (L + 1) + 1) + cp * (L + 1) + 1 := by rw [← hlog]; ring
          omega
        · have hDstep : c0 + Nat.log2 n * D L = c0 + Nat.log2 m * D L + D L := by
            rw [← hlog]; ring
          rw [hDstep]
          cases b
          · -- even
            have hn' : n = 2 * m := by simpa using hb
            have hstep := hce ![m, bnumCodeN m, bnumPowN m] (100 * (L + 1)) (by
              simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
                Matrix.cons_val_succ, add_zero]
              omega)
            have q0 : numSub ![m, bnumCodeN m, bnumPowN m] (bitT false #0) = bnum n := by
              rw [numSub_bitT_bvar _ 0 false hm1, hn']; rfl
            have q1 : numSub ![m, bnumCodeN m, bnumPowN m]
                (tokT 4 (tokT 3 (tokT 2 (tokT 2 #1)))) = bnum (bnumCodeN n) := by
              rw [hn', bnumCodeN_even hm1]
              exact numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                (numSub_tokT _ (by decide) (by omega)
                  (numSub_tokT_bvar _ 1 (by decide) hcpos)))
            have q2 : numSub ![m, bnumCodeN m, bnumPowN m]
                (tokT 0 (tokT 0 (tokT 0 (tokT 0 #2)))) = bnum (bnumPowN n) := by
              rw [hn', bnumPowN_even hm1]
              exact numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                (numSub_tokT _ (by decide) (by omega)
                  (numSub_tokT_bvar _ 2 (by decide) hppos)))
            rw [codeStepEven, instNum_imp, instNum_imp, instNum_posAt, instNum_codeAt,
              instNum_codeAt, q0, q1, q2, numSub_bvar, numSub_bvar, numSub_bvar] at hstep
            refine proofSearchISigma1_mono ?_
              (proofSearchISigma1_mp (proofSearchISigma1_mp hstep ihp) ihc)
            have e1 : ce * (100 * (L + 1) + 1) ≤ (ce + co) * (100 * (L + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [D]
            omega
          · -- odd
            have hn' : n = 2 * m + 1 := by simpa using hb
            have hstep := hco ![m, bnumCodeN m, bnumPowN m, bnumCodeN m + 2 * bnumPowN m]
              (100 * (L + 1)) (by
                have := log2_code_add_pow_le m
                simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
                  Matrix.cons_val_succ, add_zero]
                omega)
            have hadd := hK false (bnumCodeN m) (2 * bnumPowN m) (100 * (L + 1)) (by
              have h2 : Nat.log2 (2 * bnumPowN m) ≤ Nat.log2 (bnumCodeN m + 2 * bnumPowN m) :=
                log2_mono (by omega)
              have := log2_code_add_pow_le m
              omega)
            have q0 : numSub ![m, bnumCodeN m, bnumPowN m, bnumCodeN m + 2 * bnumPowN m]
                (bitT true #0) = bnum n := by
              rw [numSub_bitT_bvar _ 0 true hm1, hn']; rfl
            have qp : numSub ![m, bnumCodeN m, bnumPowN m, bnumCodeN m + 2 * bnumPowN m]
                (bitT false #2) = bnum (2 * bnumPowN m) := by
              rw [numSub_bitT_bvar _ 2 false hppos]; rfl
            have q1 : numSub ![m, bnumCodeN m, bnumPowN m, bnumCodeN m + 2 * bnumPowN m]
                (tokT 3 (tokT 4 (tokT 3 (tokT 2 (tokT 2 #3))))) = bnum (bnumCodeN n) := by
              rw [hn', bnumCodeN_odd hm1]
              exact numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                (numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                  (numSub_tokT_bvar _ 3 (by decide) (by
                    show 0 < bnumCodeN m + 2 * bnumPowN m
                    omega)))))
            have q2 : numSub ![m, bnumCodeN m, bnumPowN m, bnumCodeN m + 2 * bnumPowN m]
                (tokT 0 (tokT 0 (tokT 0 (tokT 0 (tokT 0 (tokT 0 #2)))))) =
                  bnum (bnumPowN n) := by
              rw [hn', bnumPowN_odd hm1]
              exact numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                (numSub_tokT _ (by decide) (by omega) (numSub_tokT _ (by decide) (by omega)
                  (numSub_tokT _ (by decide) (by omega)
                    (numSub_tokT_bvar _ 2 (by decide) hppos)))))
            rw [codeStepOdd, instNum_imp, instNum_imp, instNum_imp, instNum_posAt,
              instNum_codeAt, instNum_addAt, instNum_codeAt, q0, q1, q2, qp, numSub_bvar,
              numSub_bvar, numSub_bvar, numSub_bvar] at hstep
            simp only [Bool.toNat_false, add_zero] at hadd
            refine proofSearchISigma1_mono ?_ (proofSearchISigma1_mp
              (proofSearchISigma1_mp (proofSearchISigma1_mp hstep ihp) ihc) hadd)
            have e1 : co * (100 * (L + 1) + 1) ≤ (ce + co) * (100 * (L + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [D]
            omega
  refine ⟨2 * c0 + 101 * (ce + co) + cp + 1 + 10201 * K + 3, fun n => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    exact proofSearchISigma1_mono
      (by simp only [show Nat.log2 0 = 0 by decide, zero_add, one_pow, mul_one]; omega) hc0.1
  refine proofSearchISigma1_mono ?_ (key n (by omega) (Nat.log2 n) le_rfl).2
  generalize Nat.log2 n = L
  have hX : 1 ≤ L + 1 := by omega
  have h1 : (ce + co) * (100 * (L + 1) + 1) ≤ 101 * (ce + co) * (L + 1) ^ 2 := by
    have : 100 * (L + 1) + 1 ≤ 101 * (L + 1) ^ 2 := by nlinarith
    calc (ce + co) * (100 * (L + 1) + 1) ≤ (ce + co) * (101 * (L + 1) ^ 2) :=
          Nat.mul_le_mul_left _ this
      _ = 101 * (ce + co) * (L + 1) ^ 2 := by ring
  have h2 : c0 + L * (cp * (L + 1) + 1) ≤ (c0 + cp + 1) * (L + 1) ^ 2 := by
    have e : (c0 + cp + 1) * (L + 1) ^ 2 =
        c0 * (L + 1) ^ 2 + (L + 1) * (cp * (L + 1)) + (L + 1) ^ 2 := by ring
    have a1 : c0 ≤ c0 * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have a2 : L * (cp * (L + 1)) ≤ (L + 1) * (cp * (L + 1)) := Nat.mul_le_mul_right _ (by omega)
    have a3 : L ≤ (L + 1) ^ 2 := by nlinarith
    have e2 : L * (cp * (L + 1) + 1) = L * (cp * (L + 1)) + L := by ring
    omega
  have h3 : K * (100 * (L + 1) + 1) ^ 2 ≤ 10201 * K * (L + 1) ^ 2 := by
    have : (100 * (L + 1) + 1) ^ 2 ≤ 10201 * (L + 1) ^ 2 :=
      (Nat.pow_le_pow_left (show 100 * (L + 1) + 1 ≤ 101 * (L + 1) by omega) 2).trans
        (by rw [Nat.mul_pow])
    calc K * (100 * (L + 1) + 1) ^ 2 ≤ K * (10201 * (L + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 10201 * K * (L + 1) ^ 2 := by ring
  have h4 : 3 ≤ 3 * (L + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hD : D L ≤ (101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 2 := by
    have e : (101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 2 =
        101 * (ce + co) * (L + 1) ^ 2 + (c0 + cp + 1) * (L + 1) ^ 2 +
          10201 * K * (L + 1) ^ 2 + 3 * (L + 1) ^ 2 := by ring
    simp only [D]
    omega
  have h5 : L * D L ≤ (101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 3 := by
    calc L * D L ≤ (L + 1) * ((101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) hD
      _ = (101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 3 := by ring
  have h6 : c0 ≤ c0 * (L + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  have e : (2 * c0 + 101 * (ce + co) + cp + 1 + 10201 * K + 3) * (L + 1) ^ 3 =
      c0 * (L + 1) ^ 3 + (101 * (ce + co) + (c0 + cp + 1) + 10201 * K + 3) * (L + 1) ^ 3 := by
    ring
  omega

end SOA.Logic.ArithPA
