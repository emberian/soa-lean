import SOA.Logic.ArithPA.BoundedPA
import SOA.Agency.OpenSource.Prog3Arith

set_option autoImplicit false

/-!
# `CDEBot` over first-order `𝗣𝗔`

The open-source programs of `Prog3Arith` run bounded proof search in `𝗣𝗔` and in rank-bounded
`𝗜𝚺₁`. This file proves what the benchmark agents play against each other.

* `stratifiedCDEPA_unexploitable`: the stratified `CDEBot(k)` cooperates only with a cooperating
  opponent, defects only against a defecting one, and never gets a negative payoff. This uses
  only the soundness of proof search in `ℕ`.
* `stratifiedCDEPA_solves_open_problem_10`: for all large `k`, the stratified `CDEBot(k)` reaches
  `(C, C)` with `DUPOC(k)` and with itself, and `(D, D)` with `EUPOD(k)`.
* `dupocPA_self_cooperates`, `eupodPA_self_defects`, `cupodPA_self_defects`: the three
  single-search agents against themselves, plus `cupodPA_never_exploits`.
* `naiveCDEPA_con_of_eupodD`: if `EUPOD(k)` defects against the equal-budget single-theory
  `CDEBot(k)`, then `𝗣𝗔` proves its own consistency up to length `k` in length `k` plus a
  polylogarithmic term.
* `outcomeCDEPA_unexploitable`, `outcomeCDEPA_solves_open_problem_10`: the stratified results for
  `outcomeCDEPA k`, which searches for a proof of the joint outcome `(C, C)`, then of `(D, D)`.
* `staggeredCDEPA_unexploitable`, `staggeredCDEPA_solves_open_problem_10`,
  `staggeredOutcomeCDEPA_unexploitable`, `staggeredOutcomeCDEPA_solves_open_problem_10`: pure
  single-checker `𝗣𝗔` resolutions (using only `Prog3.searchPA`, zero `𝗜𝚺₁`) under `PudlakConPA`.

The Löb arguments take the hypothesis `InnerNecHyp` of `BoundedPA` as an argument. Each branch
of an agent is specified by a formula valid in all models of `𝗜𝚺₁` (§6), which is instantiated
at the numerals of the programs; its premises are the facts "`p` is the code of this search
node" (§3) and "`h` is the code of the hypothesis searched for" (§4, §5), both with short proofs
at numerals. A hypothesis is either `Plays(q, p, a)` or the conjunction
`Plays(p, q, a) ⋏ Plays(q, p, a)`; a Boolean `j` selects the second.
-/

namespace SOA.Agency.OpenSource.CDEBotPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.ArithPA SOA.Agency.OpenSource.CDEBot
open SOA.Logic.BoundedLob hiding dagProofLen

/-! ### 1. What the agents compute, and unexploitability -/

theorem runProg3_dupocPA (k : ℕ) (q : Prog3) :
    runProg3 (dupocPA k) q =
      if proofSearchPA k (playsSent q (dupocPA k) .C) = true then .C else .D := rfl

theorem runProg3_eupodPA (k : ℕ) (q : Prog3) :
    runProg3 (eupodPA k) q =
      if proofSearchPA k (playsSent q (eupodPA k) .D) = true then .D else .E := rfl

/-- `CUPOD(k)`: defect iff `𝗣𝗔` proves within `k` that the opponent defects against it; else
cooperate. -/
def cupodPA (k : ℕ) : Prog3 :=
  .searchPA k (.plays .opp .self .D) (.const .D) (.const .C)

theorem runProg3_cupodPA (k : ℕ) (q : Prog3) :
    runProg3 (cupodPA k) q =
      if proofSearchPA k (playsSent q (cupodPA k) .D) = true then .D else .C := rfl

/-- **Non-exploitation of `CUPOD(k)`.** Against any program, `cupodPA k` never encroaches and
plays `D` only when its opponent plays `D` against it. -/
theorem cupodPA_never_exploits (k : ℕ) (opp : Prog3) :
    runProg3 (cupodPA k) opp ≠ .E ∧
    (runProg3 (cupodPA k) opp = .D → runProg3 opp (cupodPA k) = .D) := by
  rw [runProg3_cupodPA]
  split_ifs with h
  · exact ⟨by decide, fun _ => (models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h)⟩
  · exact ⟨by decide, fun hD => absurd hD (by decide)⟩

theorem runProg3_naiveCDEPA (k : ℕ) (q : Prog3) :
    runProg3 (naiveCDEPA k) q =
      if proofSearchPA k (playsSent q (naiveCDEPA k) .C) = true then .C
      else if proofSearchPA k (playsSent q (naiveCDEPA k) .D) = true then .D else .E := rfl

/-- The stratified `CDEBot(k)` searches `𝗜𝚺₁` for a proof that the opponent cooperates with it,
then `𝗣𝗔` for a proof that the opponent defects against it. -/
theorem runProg3_stratifiedCDEPA (k : ℕ) (q : Prog3) :
    runProg3 (stratifiedCDEPA k) q =
      if proofSearchISigma1 k (playsSent q (stratifiedCDEPA k) .C) = true then .C
      else if proofSearchPA k (playsSent q (stratifiedCDEPA k) .D) = true then .D else .E := rfl

/-- **Unexploitability.** Against any program, the stratified `CDEBot(k)` plays `C` only if the
opponent plays `C`, plays `D` only if the opponent plays `D`, and its payoff is never negative. -/
theorem stratifiedCDEPA_unexploitable (k : ℕ) (opp : Prog3) :
    (runProg3 (stratifiedCDEPA k) opp = .C → runProg3 opp (stratifiedCDEPA k) = .C) ∧
    (runProg3 (stratifiedCDEPA k) opp = .D → runProg3 opp (stratifiedCDEPA k) = .D) ∧
    0 ≤ (epdPayoff (runProg3 (stratifiedCDEPA k) opp) (runProg3 opp (stratifiedCDEPA k))).1 := by
  rw [runProg3_stratifiedCDEPA]
  split_ifs with h1 h2
  · rw [(models_playsSent_iff _ _ _).mp
      (proofSearchPA_sound_nat (proofSearchISigma1_sound_pa h1))]
    decide
  · rw [(models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h2)]
    decide
  · generalize runProg3 opp (stratifiedCDEPA k) = b
    cases b <;> decide

/-- The hypothesis "the outcome of the match is `(a, a)`". -/
def outcomeHyp (a : Action3) : HypTemplate :=
  .and (.plays .self .opp a) (.plays .opp .self a)

/-- The `CDEBot(k)` that searches for the joint outcome: it cooperates if `𝗜𝚺₁` proves within
length `k` that the outcome is `(C, C)`, else defects if `𝗣𝗔` proves within length `k` that the
outcome is `(D, D)`, else encroaches. -/
def outcomeCDEPA (k : ℕ) : Prog3 :=
  .searchISigma1 k (outcomeHyp .C) (.const .C)
    (.searchPA k (outcomeHyp .D) (.const .D) (.const .E))

theorem runProg3_outcomeCDEPA (k : ℕ) (q : Prog3) :
    runProg3 (outcomeCDEPA k) q =
      if proofSearchISigma1 k
          (playsSent (outcomeCDEPA k) q .C ⋏ playsSent q (outcomeCDEPA k) .C) = true then .C
      else if proofSearchPA k
          (playsSent (outcomeCDEPA k) q .D ⋏ playsSent q (outcomeCDEPA k) .D) = true then .D
      else .E := rfl

lemma models_and_right {σ τ : ArithmeticSentence} (h : ℕ↓[ℒₒᵣ] ⊧ σ ⋏ τ) :
    ℕ↓[ℒₒᵣ] ⊧ τ := by
  have h' : ℕ ⊧/![] (σ ⋏ τ) := h
  exact ((evalb_and σ τ ![]).mp h').2

/-- **Unexploitability of the outcome-searching `CDEBot`.** A proof of the outcome `(a, a)` is in
particular a proof that the opponent plays `a`. -/
theorem outcomeCDEPA_unexploitable (k : ℕ) (opp : Prog3) :
    (runProg3 (outcomeCDEPA k) opp = .C → runProg3 opp (outcomeCDEPA k) = .C) ∧
    (runProg3 (outcomeCDEPA k) opp = .D → runProg3 opp (outcomeCDEPA k) = .D) ∧
    0 ≤ (epdPayoff (runProg3 (outcomeCDEPA k) opp) (runProg3 opp (outcomeCDEPA k))).1 := by
  rw [runProg3_outcomeCDEPA]
  split_ifs with h1 h2
  · rw [(models_playsSent_iff _ _ _).mp (models_and_right
      (proofSearchPA_sound_nat (proofSearchISigma1_sound_pa h1)))]
    decide
  · rw [(models_playsSent_iff _ _ _).mp (models_and_right (proofSearchPA_sound_nat h2))]
    decide
  · generalize runProg3 opp (outcomeCDEPA k) = b
    cases b <;> decide

/-- Single-checker budget-staggered `CDEBot`: searches `𝗣𝗔` up to `b1 k` for the opponent's
cooperation, then `𝗣𝗔` up to `k` for the opponent's defection (using only `Prog3.searchPA`,
zero `𝗜𝚺₁`). -/
def staggeredCDEPA (b1 : ℕ → ℕ) (k : ℕ) : Prog3 :=
  .searchPA (b1 k) (.plays .opp .self .C) (.const .C)
    (.searchPA k (.plays .opp .self .D) (.const .D) (.const .E))

theorem runProg3_staggeredCDEPA (b1 : ℕ → ℕ) (k : ℕ) (q : Prog3) :
    runProg3 (staggeredCDEPA b1 k) q =
      if proofSearchPA (b1 k) (playsSent q (staggeredCDEPA b1 k) .C) = true then .C
      else if proofSearchPA k (playsSent q (staggeredCDEPA b1 k) .D) = true then .D
      else .E := rfl

/-- **Unexploitability of `staggeredCDEPA`.** -/
theorem staggeredCDEPA_unexploitable (b1 : ℕ → ℕ) (k : ℕ) (opp : Prog3) :
    (runProg3 (staggeredCDEPA b1 k) opp = .C → runProg3 opp (staggeredCDEPA b1 k) = .C) ∧
    (runProg3 (staggeredCDEPA b1 k) opp = .D → runProg3 opp (staggeredCDEPA b1 k) = .D) ∧
    0 ≤ (epdPayoff (runProg3 (staggeredCDEPA b1 k) opp)
      (runProg3 opp (staggeredCDEPA b1 k))).1 := by
  rw [runProg3_staggeredCDEPA]
  split_ifs with h1 h2
  · rw [(models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h1)]
    decide
  · rw [(models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h2)]
    decide
  · generalize runProg3 opp (staggeredCDEPA b1 k) = b
    cases b <;> decide

/-- Single-checker outcome-searching budget-staggered `CDEBot`: searches `𝗣𝗔` up to `b1 k` for
the joint outcome `(C, C)`, then `𝗣𝗔` up to `k` for `(D, D)` (using only `Prog3.searchPA`,
zero `𝗜𝚺₁`). -/
def staggeredOutcomeCDEPA (b1 : ℕ → ℕ) (k : ℕ) : Prog3 :=
  .searchPA (b1 k) (outcomeHyp .C) (.const .C)
    (.searchPA k (outcomeHyp .D) (.const .D) (.const .E))

theorem runProg3_staggeredOutcomeCDEPA (b1 : ℕ → ℕ) (k : ℕ) (q : Prog3) :
    runProg3 (staggeredOutcomeCDEPA b1 k) q =
      if proofSearchPA (b1 k)
          (playsSent (staggeredOutcomeCDEPA b1 k) q .C ⋏
            playsSent q (staggeredOutcomeCDEPA b1 k) .C) = true then .C
      else if proofSearchPA k
          (playsSent (staggeredOutcomeCDEPA b1 k) q .D ⋏
            playsSent q (staggeredOutcomeCDEPA b1 k) .D) = true then .D
      else .E := rfl

/-- **Unexploitability of `staggeredOutcomeCDEPA`.** -/
theorem staggeredOutcomeCDEPA_unexploitable (b1 : ℕ → ℕ) (k : ℕ) (opp : Prog3) :
    (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .C →
      runProg3 opp (staggeredOutcomeCDEPA b1 k) = .C) ∧
    (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .D →
      runProg3 opp (staggeredOutcomeCDEPA b1 k) = .D) ∧
    0 ≤ (epdPayoff (runProg3 (staggeredOutcomeCDEPA b1 k) opp)
      (runProg3 opp (staggeredOutcomeCDEPA b1 k))).1 := by
  rw [runProg3_staggeredOutcomeCDEPA]
  split_ifs with h1 h2
  · rw [(models_playsSent_iff _ _ _).mp (models_and_right (proofSearchPA_sound_nat h1))]
    decide
  · rw [(models_playsSent_iff _ _ _).mp (models_and_right (proofSearchPA_sound_nat h2))]
    decide
  · generalize runProg3 opp (staggeredOutcomeCDEPA b1 k) = b
    cases b <;> decide

/-! ### 2. The pairing of two numerals -/

section Pairing

lemma lt_two_of_mul_self {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {r : V}
    (h : r * r = r) : r < 2 := by
  by_contra hn
  have h1 : (1 : V) < r := lt_of_lt_of_le one_lt_two (not_lt.mp hn)
  have h2 := mul_lt_mul_of_pos_left h1 (lt_trans _root_.zero_lt_one h1)
  rw [mul_one, h] at h2
  exact _root_.lt_irrefl _ h2

lemma instNum_bpA {m : ℕ} (t u w : ArithTerm m) (v : Fin m → ℕ) :
    instNum (bpA t u w) v = bpA (numSub v t) (numSub v u) (numSub v w) := by
  rw [bpA, instNum_subst, bpA]
  congr 1
  funext i; fin_cases i <;> rfl

lemma numSub_tNum {m : ℕ} (v : Fin m → ℕ) (k : ℕ) : numSub v (tNum k) = bnum k :=
  rew_bnumAux _ k

/-- One bit of the pairing: `#3 = 2 * #0 + #6`, `#4 = 2 * #1 + #7` with bits `#6`, `#7`, and
`#5` the corresponding pair. -/
def bpStep : ArithmeticSemisentence 8 :=
  eqAt (tMul (#6 : ArithTerm 8) #6) #6 🡒 eqAt (tMul (#7 : ArithTerm 8) #7) #7 🡒
    eqAt (#3 : ArithTerm 8) (tAdd (tMul (tNum 2) #0) #6) 🡒
    eqAt (#4 : ArithTerm 8) (tAdd (tMul (tNum 2) #1) #7) 🡒
    eqAt (#5 : ArithTerm 8) (tAdd (tAdd (tMul (tNum 4) #2) (tMul (tNum 2) #7)) #6) 🡒
    bpA #0 #1 #2 🡒 bpA #3 #4 #5

lemma rk_bpStep : RankLE bpStep 2 2 :=
  rk_imp (rk_d0 _ _ _) (rk_imp (rk_d0 _ _ _) (rk_imp (rk_d0 _ _ _) (rk_imp (rk_d0 _ _ _)
    (rk_imp (rk_d0 _ _ _) (rk_imp ((rk_bpA _ _ _).mono (by decide) le_rfl)
      ((rk_bpA _ _ _).mono (by decide) le_rfl))))))

lemma bpStep_valid (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 8 → V) :
    V ⊧/e bpStep := by
  simp only [bpStep, bpA, evalb_imp, evalb_subst3, bPairSemi_eval, SmallD0.eval_eq, tAdd_valb,
    tMul_valb, tNum_valb, valb_bvar, Nat.cast_ofNat]
  intro h6 h7 h3 h4 h5 h
  rw [h3, h4, h5]
  exact BPairRelV_step (lt_two_of_mul_self h6) (lt_two_of_mul_self h7) h

/-- The numerals at which `bpStep` is instantiated. -/
def bpVec (a b : ℕ) : Fin 8 → ℕ :=
  ![a / 2, b / 2, bPair (a / 2) (b / 2), a, b, bPair a b, a % 2, b % 2]

variable {ι : Type} {n : ι → ℕ}

lemma logBdd_bPair {a b : ι → ℕ} (ha : LogBdd n a) (hb : LogBdd n b) :
    LogBdd n fun i => bPair (a i) (b i) :=
  (((PolyBdd.const 2).mul (PolyBdd.add ha hb)).add (PolyBdd.const 1)).mono fun i =>
    (log2_bPair_le _ _).trans (by omega)

lemma bPair_halves (a b : ℕ) :
    bPair a b = 4 * bPair (a / 2) (b / 2) + 2 * (b % 2) + a % 2 := by
  have h := bPair_step (a / 2) (b / 2) (Nat.mod_lt a (by decide : 0 < 2))
    (Nat.mod_lt b (by decide : 0 < 2))
  rwa [Nat.div_add_mod, Nat.div_add_mod] at h

/-- The pair of two numbers from the pair of their halves, in polylogarithmic length. -/
theorem bpStep_short :
    ∃ c d : ℕ, ∀ a b : ℕ, proofSearchISigma1 (c * (Nat.log2 a + Nat.log2 b + 1) ^ d)
      (bpA (bnum (a / 2)) (bnum (b / 2)) (bnum (bPair (a / 2) (b / 2))) 🡒
        bpA (bnum a) (bnum b) (bnum (bPair a b))) = true := by
  let n : ℕ × ℕ → ℕ := fun i => Nat.log2 i.1 + Nat.log2 i.2
  have hA : LogBdd n fun i => i.1 := PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_right _ _
  have hB : LogBdd n fun i => i.2 := PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_left _ _
  have hA2 : LogBdd n fun i => i.1 / 2 := hA.mono fun i => Nat.div_le_self _ _
  have hB2 : LogBdd n fun i => i.2 / 2 := hB.mono fun i => Nat.div_le_self _ _
  have hr : LogBdd n fun i => i.1 % 2 :=
    (LogBdd.const 2).mono fun i => (Nat.mod_lt _ (by decide)).le
  have hs : LogBdd n fun i => i.2 % 2 :=
    (LogBdd.const 2).mono fun i => (Nat.mod_lt _ (by decide)).le
  have hv : PolyBdd n fun i => logSum (bpVec i.1 i.2) :=
    hA2.logSum_cons (hB2.logSum_cons ((logBdd_bPair hA2 hB2).logSum_cons (hA.logSum_cons
      (hB.logSum_cons ((logBdd_bPair hA hB).logSum_cons (hr.logSum_cons
        (hs.logSum_cons polyBdd_logSum_nil)))))))
  have h0 : ShortI n fun i => instNum bpStep (bpVec i.1 i.2) :=
    ShortI.inst (rk_bpStep.1.trans (by decide)) (rk_bpStep.2.trans (by decide)) bpStep_valid hv
  have e0 : ∀ i : ℕ × ℕ, instNum bpStep (bpVec i.1 i.2) =
      (instNum (eqAt (tMul (#6 : ArithTerm 8) #6) #6) (bpVec i.1 i.2) 🡒
        instNum (eqAt (tMul (#7 : ArithTerm 8) #7) #7) (bpVec i.1 i.2) 🡒
        instNum (eqAt (#3 : ArithTerm 8) (tAdd (tMul (tNum 2) #0) #6)) (bpVec i.1 i.2) 🡒
        instNum (eqAt (#4 : ArithTerm 8) (tAdd (tMul (tNum 2) #1) #7)) (bpVec i.1 i.2) 🡒
        instNum (eqAt (#5 : ArithTerm 8) (tAdd (tAdd (tMul (tNum 4) #2) (tMul (tNum 2) #7)) #6))
          (bpVec i.1 i.2) 🡒
        bpA (bnum (i.1 / 2)) (bnum (i.2 / 2)) (bnum (bPair (i.1 / 2) (i.2 / 2))) 🡒
        bpA (bnum i.1) (bnum i.2) (bnum (bPair i.1 i.2))) := fun i => by
    simp only [bpStep, instNum_imp, instNum_bpA, numSub_bvar]
    rfl
  have m2 : ∀ a : ℕ, a % 2 * (a % 2) = a % 2 := fun a => by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h]
  obtain ⟨c, d, h⟩ := (((((h0.congr e0).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tMul_valb, valb_bvar]; exact m2 i.1)).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tMul_valb, valb_bvar]; exact m2 i.2)).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      exact (Nat.div_add_mod i.1 2).symm)).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      exact (Nat.div_add_mod i.2 2).symm)).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      exact bPair_halves i.1 i.2) |>.forall
  exact ⟨c, d, fun a b => h (a, b)⟩

lemma bp_zero : ∃ c : ℕ, proofSearchISigma1 c (bpA (bnum 0) (bnum 0) (bnum 0)) = true := by
  obtain ⟨c, hc⟩ := isigma1_inst_of_models (m := 0) (φ := bpA (bnum 0) (bnum 0) (bnum 0))
    ((rk_bpA _ _ _).1.trans (by decide)) ((rk_bpA _ _ _).2.trans (by decide))
    (fun V _ _ e => by
      have hz : (bnum 0 : ArithTerm 0).valb e = (0 : V) := by
        show (tNum 0 : ArithTerm 0).valb e = 0
        rw [tNum_valb, Nat.cast_zero]
      rw [bpA, evalb_subst3, bPairSemi_eval, hz]
      exact BPairRelV_zero)
  have h := hc ![] 0 (by simp [logSum])
  rw [instNum_zero] at h
  exact ⟨_, h⟩

/-- `𝗜𝚺₁` proves that `bnum (bPair a b)` is the pair of `bnum a` and `bnum b`, in length
polynomial in their bit lengths. -/
theorem isigma1_bPair :
    ∃ c d : ℕ, ∀ a b L : ℕ, Nat.log2 a + Nat.log2 b ≤ L →
      proofSearchISigma1 (c * (L + 1) ^ d)
        (bpA (bnum a) (bnum b) (bnum (bPair a b))) = true := by
  obtain ⟨c0, h0⟩ := bp_zero
  obtain ⟨c, d, hs⟩ := bpStep_short
  have key : ∀ (M L a b : ℕ), a + b < 2 ^ L → Nat.log2 a + Nat.log2 b ≤ M →
      proofSearchISigma1 (c0 + L * (c * (M + 1) ^ d + 1))
        (bpA (bnum a) (bnum b) (bnum (bPair a b))) = true := by
    intro M L
    induction L with
    | zero =>
      intro a b hab _
      have ha : a = 0 := by rw [pow_zero] at hab; omega
      have hb : b = 0 := by rw [pow_zero] at hab; omega
      subst ha hb
      rw [bPair_zero_zero]
      exact proofSearchISigma1_mono (Nat.le_add_right _ _) h0
    | succ L ih =>
      intro a b hab hM
      have hprev := ih (a / 2) (b / 2) (by rw [pow_succ] at hab; omega)
        ((Nat.add_le_add (log2_mono (Nat.div_le_self _ _))
          (log2_mono (Nat.div_le_self _ _))).trans hM)
      have hstep := proofSearchISigma1_mono
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hM 1) d)) (hs a b)
      refine proofSearchISigma1_mono ?_ (proofSearchISigma1_mp hstep hprev)
      rw [Nat.succ_mul]
      omega
  obtain ⟨C, D, hC⟩ : PolyBdd (fun L : ℕ => L)
      (fun L => c0 + (L + 2) * (c * (L + 1) ^ d + 1)) :=
    (PolyBdd.const c0).add ((PolyBdd.scale.add (PolyBdd.const 2)).mul
      ((PolyBdd.scale.poly c d).add (PolyBdd.const 1)))
  refine ⟨C, D, fun a b L hL => proofSearchISigma1_mono (hC L) (key L (L + 2) a b ?_ hL)⟩
  exact lt_of_lt_of_le (lt_two_pow_log2_succ (a + b))
    (Nat.pow_le_pow_right (by decide) (by have := log2_add_le a b; omega))

theorem short_bp {a b : ι → ℕ} (ha : LogBdd n a) (hb : LogBdd n b) :
    ShortI n fun i => bpA (bnum (a i)) (bnum (b i)) (bnum (bPair (a i) (b i))) := by
  obtain ⟨c, d, h⟩ := isigma1_bPair
  exact ⟨fun i => c * (Nat.log2 (a i) + Nat.log2 (b i) + 1) ^ d, (PolyBdd.add ha hb).poly c d,
    fun i => h _ _ _ le_rfl⟩

end Pairing

/-! ### 3. The code of a search node -/

section Node

variable {ι : Type} {n : ι → ℕ}

/-- The code of a search node with tag `tag`, budget `k`, hypothesis code `hyp` and branch codes
`th`, `el`. -/
def nodeCode (tag hyp th k el : ℕ) : ℕ := 4 * bPair k (bPair hyp (bPair th el)) + tag

/-- The code of the hypothesis `plays opp self a`, for the action coded `ah`. -/
def hypCode (ah : ℕ) : ℕ := bPair (ah + 1) (bPair 1 0)

/-- `p` is the code of a search node with budget `k` and `else` branch `el`; parameters
`(p, k, el)`. -/
def nodeSemi (tag hyp th : ℕ) : ArithmeticSemisentence 3 :=
  ∃¹ (∃¹ (∃¹ (searchDecA (tNum tag) (#3 : ArithTerm 6) #4 (tNum hyp) (tNum th) #5 #0 #1 #2)))

def nodeAt (tag hyp th : ℕ) {m : ℕ} (p k el : ArithTerm m) : ArithmeticSemisentence m :=
  Semiformula.subst (nodeSemi tag hyp th) ![p, k, el]

lemma rk_nodeAt (tag hyp th : ℕ) {m : ℕ} (p k el : ArithTerm m) :
    RankLE (nodeAt tag hyp th p k el) 1 2 :=
  rk_subst (rk_ex le_rfl (rk_ex le_rfl (rk_ex le_rfl (rk_searchDecA _ _ _ _ _ _ _ _ _)))) _

lemma eval_nodeAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (tag hyp th : ℕ)
    {m : ℕ} (p k el : ArithTerm m) (e : Fin m → V) :
    V ⊧/e (nodeAt tag hyp th p k el) ↔
      ∃ r2 r1 x0 : V, SearchDecV (tag : V) (p.valb e) (k.valb e) (hyp : V) (th : V) (el.valb e)
        x0 r1 r2 := by
  simp only [nodeAt, nodeSemi, evalb_subst3, evalb_ex, eval_searchDecA, tNum_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

lemma instNum_nodeAt (tag hyp th : ℕ) {m : ℕ} (p k el : ArithTerm m) (v : Fin m → ℕ) :
    instNum (nodeAt tag hyp th p k el) v =
      nodeAt tag hyp th (numSub v p) (numSub v k) (numSub v el) := by
  rw [nodeAt, instNum_subst, nodeAt]
  congr 1
  funext i; fin_cases i <;> rfl

/-- A node code from its three pairs: `#3 = ⟨k, #4⟩`, `#4 = ⟨hyp, #5⟩`, `#5 = ⟨th, el⟩`. -/
def nodeIntro (tag hyp th : ℕ) : ArithmeticSemisentence 6 :=
  eqAt (#0 : ArithTerm 6) (tAdd (tMul (tNum 4) #3) (tNum tag)) 🡒 bpA #1 #4 #3 🡒
    bpA (tNum hyp) #5 #4 🡒 bpA (tNum th) #2 #5 🡒 nodeAt tag hyp th #0 #1 #2

lemma rk_nodeIntro (tag hyp th : ℕ) : RankLE (nodeIntro tag hyp th) 2 2 :=
  rk_imp (rk_d0 _ _ _) (rk_imp ((rk_bpA _ _ _).mono (by decide) le_rfl)
    (rk_imp ((rk_bpA _ _ _).mono (by decide) le_rfl)
      (rk_imp ((rk_bpA _ _ _).mono (by decide) le_rfl)
        ((rk_nodeAt _ _ _ _ _ _).mono (by decide) le_rfl))))

lemma nodeIntro_valid (tag hyp th : ℕ) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 6 → V) : V ⊧/e (nodeIntro tag hyp th) := by
  simp only [nodeIntro, evalb_imp, eval_nodeAt, bpA, evalb_subst3, bPairSemi_eval,
    SmallD0.eval_eq, tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Nat.cast_ofNat]
  intro h1 h2 h3 h4
  refine ⟨e 5, e 4, e 3, ?_⟩
  unfold SearchDecV
  exact ⟨h1, h2, h3, h4⟩

/-- The numerals at which `nodeIntro` is instantiated. -/
def nodeVec (tag hyp th k el : ℕ) : Fin 6 → ℕ :=
  ![nodeCode tag hyp th k el, k, el, bPair k (bPair hyp (bPair th el)), bPair hyp (bPair th el),
    bPair th el]

lemma logBdd_nodeCode (tag hyp th : ℕ) {k el : ι → ℕ} (hk : LogBdd n k) (hel : LogBdd n el) :
    LogBdd n fun i => nodeCode tag hyp th (k i) (el i) :=
  ((LogBdd.const 4).mul (logBdd_bPair hk (logBdd_bPair (LogBdd.const hyp)
    (logBdd_bPair (LogBdd.const th) hel)))).add (LogBdd.const tag)

/-- `𝗜𝚺₁` proves in polylogarithmic length that the numeral of a node code is a node code. -/
theorem short_node (tag hyp th : ℕ) {k el x : ι → ℕ} (hk : LogBdd n k)
    (hel : LogBdd n el) (hx : ∀ i, x i = nodeCode tag hyp th (k i) (el i)) :
    ShortI n fun i => nodeAt tag hyp th (bnum (x i)) (bnum (k i)) (bnum (el i)) := by
  obtain rfl : x = fun i => nodeCode tag hyp th (k i) (el i) := funext hx
  have h2 : LogBdd n fun i => bPair th (el i) := logBdd_bPair (LogBdd.const th) hel
  have h1 : LogBdd n fun i => bPair hyp (bPair th (el i)) := logBdd_bPair (LogBdd.const hyp) h2
  have h0 : LogBdd n fun i => bPair (k i) (bPair hyp (bPair th (el i))) := logBdd_bPair hk h1
  have hv : PolyBdd n fun i => logSum (nodeVec tag hyp th (k i) (el i)) :=
    (logBdd_nodeCode tag hyp th hk hel).logSum_cons (hk.logSum_cons (hel.logSum_cons
      (h0.logSum_cons (h1.logSum_cons (h2.logSum_cons polyBdd_logSum_nil)))))
  have hI : ShortI n fun i => instNum (nodeIntro tag hyp th) (nodeVec tag hyp th (k i) (el i)) :=
    ShortI.inst ((rk_nodeIntro tag hyp th).1.trans (by decide))
      ((rk_nodeIntro tag hyp th).2.trans (by decide)) (nodeIntro_valid tag hyp th) hv
  have e0 : ∀ i, instNum (nodeIntro tag hyp th) (nodeVec tag hyp th (k i) (el i)) =
      (instNum (eqAt (#0 : ArithTerm 6) (tAdd (tMul (tNum 4) #3) (tNum tag)))
          (nodeVec tag hyp th (k i) (el i)) 🡒
        bpA (bnum (k i)) (bnum (bPair hyp (bPair th (el i))))
          (bnum (bPair (k i) (bPair hyp (bPair th (el i))))) 🡒
        bpA (bnum hyp) (bnum (bPair th (el i))) (bnum (bPair hyp (bPair th (el i)))) 🡒
        bpA (bnum th) (bnum (el i)) (bnum (bPair th (el i))) 🡒
        nodeAt tag hyp th (bnum (nodeCode tag hyp th (k i) (el i))) (bnum (k i))
          (bnum (el i))) := fun i => by
    simp only [nodeIntro, instNum_imp, instNum_bpA, instNum_nodeAt, numSub_bvar, numSub_tNum]
    rfl
  exact ((((hI.congr e0).mp (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      rfl)).mp (short_bp hk h1)).mp (short_bp (LogBdd.const hyp) h2)).mp
    (short_bp (LogBdd.const th) hel)

lemma hypPlaysDecV_cast {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ah : ℕ) :
    HypPlaysDecV ah ((hypCode ah : ℕ) : V) ((bPair 1 0 : ℕ) : V) := by
  refine ⟨BPairRelV_cast (ah + 1) (bPair 1 0), ?_⟩
  have h := BPairRelV_cast (V := V) 1 0
  rwa [Nat.cast_one, Nat.cast_zero] at h

end Node

/-! ### 4. The code of `Plays(x, y, a)` -/

section PlaysCode

variable {ι : Type} {n : ι → ℕ}

lemma instNum_pcA {m : ℕ} (T x y a c : ArithTerm m) (v : Fin m → ℕ) :
    instNum (pcA T x y a c) v =
      pcA (numSub v T) (numSub v x) (numSub v y) (numSub v a) (numSub v c) := by
  rw [pcA, instNum_subst, pcA]
  congr 1
  funext i; fin_cases i <;> rfl

/-- The code of `Plays(#1, #2, #3)` in the codes and length powers `#5 … #12` of the numerals of
`#0 … #3`, where `#0` is the code of the body of `Plays`. -/
def pcTerm : ArithTerm 13 :=
  tokAppT wrapToks₀ (tAdd #5 (tMul #6 (tokAppT wrapToks₁ (tAdd #7 (tMul #8
    (tokAppT wrapToks₂ (tAdd #9 (tMul #10 (tokAppT wrapToks₃ (tAdd #11 (tMul #12 #0)))))))))))

def pcIntro : ArithmeticSemisentence 13 :=
  codeAt #0 #5 #6 🡒 codeAt #1 #7 #8 🡒 codeAt #2 #9 #10 🡒 codeAt #3 #11 #12 🡒
    eqAt #4 pcTerm 🡒 pcA #0 #1 #2 #3 #4

lemma rk_codeAt {m : ℕ} (t u w : ArithTerm m) : RankLE (codeAt t u w) 1 2 := bpRanks_codeAt t u w

lemma rk_pcIntro : RankLE pcIntro 2 2 :=
  rk_imp ((rk_codeAt _ _ _).mono (by decide) le_rfl)
    (rk_imp ((rk_codeAt _ _ _).mono (by decide) le_rfl)
      (rk_imp ((rk_codeAt _ _ _).mono (by decide) le_rfl)
        (rk_imp ((rk_codeAt _ _ _).mono (by decide) le_rfl)
          (rk_imp (rk_d0 _ _ _) ((rk_pcA _ _ _ _ _).mono (by decide) le_rfl)))))

lemma pcIntro_valid (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 13 → V) :
    V ⊧/e pcIntro := by
  simp only [pcIntro, evalb_imp, eval_codeAt, pcA, evalb_subst5, playsCodeSemi_eval,
    SmallD0.eval_eq, pcTerm, tokAppT_valb, tAdd_valb, tMul_valb, Semiterm.val_bvar]
  rintro ⟨h5, h6⟩ ⟨h7, h8⟩ ⟨h9, h10⟩ ⟨h11, h12⟩ h
  rw [h, playsCodeV, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The numerals at which `pcIntro` is instantiated: the body code `T`, the two programs, the
action, the code `h`, and the codes and length powers of the numerals of the first four. -/
def pcVec (T x y a h : ℕ) : Fin 13 → ℕ :=
  ![T, x, y, a, h, bnumCodeN T, bnumPowN T, bnumCodeN x, bnumPowN x, bnumCodeN y, bnumPowN y,
    bnumCodeN a, bnumPowN a]

lemma pcTerm_nat (T x y a : ℕ) :
    (#4 : ArithTerm 13).valb (M := ℕ) (pcVec T x y a (playsCodeV (V := ℕ) T x y a)) =
      pcTerm.valb (M := ℕ) (pcVec T x y a (playsCodeV (V := ℕ) T x y a)) := by
  simp only [pcTerm, tokAppT_valb, tAdd_valb, tMul_valb, valb_bvar]
  show playsCodeV (V := ℕ) T x y a =
    tokApp wrapToks₀ (bnumCodeN T + bnumPowN T *
      tokApp wrapToks₁ (bnumCodeN x + bnumPowN x *
        tokApp wrapToks₂ (bnumCodeN y + bnumPowN y *
          tokApp wrapToks₃ (bnumCodeN a + bnumPowN a * T))))
  rw [playsCodeV]
  simp only [bnumCodeN_eq, bnumPowN_eq]

lemma instNum_pcIntro (T x y a h : ℕ) :
    instNum pcIntro (pcVec T x y a h) =
      (codeAt (bnum T) (bnum (bnumCodeN T)) (bnum (bnumPowN T)) 🡒
        codeAt (bnum x) (bnum (bnumCodeN x)) (bnum (bnumPowN x)) 🡒
        codeAt (bnum y) (bnum (bnumCodeN y)) (bnum (bnumPowN y)) 🡒
        codeAt (bnum a) (bnum (bnumCodeN a)) (bnum (bnumPowN a)) 🡒
        instNum (eqAt #4 pcTerm) (pcVec T x y a h) 🡒
        pcA (bnum T) (bnum x) (bnum y) (bnum a) (bnum h)) := by
  simp only [pcIntro, instNum_imp, instNum_codeAt, instNum_pcA, numSub_bvar]
  rfl

lemma small_playsCode {x y : ι → ℕ} (hx : LogBdd n x) (hy : LogBdd n y) (a : ℕ) :
    PolyBdd n fun i => sentTokLen (playsSentCode (x i) (y i) a) :=
  ((PolyBdd.const (22 + (toksOfTerm (bnum PLAYS_TAIL_CODE)).length +
      (toksOfTerm (bnum a)).length + (toksOfForm playsBody).length + 2)).add
    (((PolyBdd.const 6).mul hx).add ((PolyBdd.const 6).mul hy))).mono fun i => by
      rw [sentTokLen_playsSentCode]
      have h1 := bnum_tokLen_le (x i)
      have h2 := bnum_tokLen_le (y i)
      omega

/-- `𝗜𝚺₁` proves in polylogarithmic length that the numeral of the code of `Plays(x, y, a)` is
that code. -/
theorem short_pc (a : ℕ) {x y : ι → ℕ} (hx : LogBdd n x)
    (hy : LogBdd n y) :
    ShortI n fun i => pcA (bnum PLAYS_TAIL_CODE) (bnum (x i)) (bnum (y i)) (bnum a)
      (bnum (sentCode (playsSentCode (x i) (y i) a))) := by
  have hT : LogBdd n fun _ : ι => PLAYS_TAIL_CODE := LogBdd.const _
  have ha : LogBdd n fun _ : ι => a := LogBdd.const _
  have hh : LogBdd n fun i => sentCode (playsSentCode (x i) (y i) a) :=
    logBdd_sentCode (small_playsCode hx hy a)
  have hv : PolyBdd n fun i => logSum (pcVec PLAYS_TAIL_CODE (x i) (y i) a
      (sentCode (playsSentCode (x i) (y i) a))) :=
    hT.logSum_cons (hx.logSum_cons (hy.logSum_cons (ha.logSum_cons (hh.logSum_cons
      ((logBdd_bnumCodeN hT).logSum_cons ((logBdd_bnumPowN hT).logSum_cons
      ((logBdd_bnumCodeN hx).logSum_cons ((logBdd_bnumPowN hx).logSum_cons
      ((logBdd_bnumCodeN hy).logSum_cons ((logBdd_bnumPowN hy).logSum_cons
      ((logBdd_bnumCodeN ha).logSum_cons ((logBdd_bnumPowN ha).logSum_cons
        polyBdd_logSum_nil))))))))))))
  have hI := ShortI.inst (rk_pcIntro.1.trans (by decide)) (rk_pcIntro.2.trans (by decide))
    pcIntro_valid hv
  exact (((((hI.congr fun i => instNum_pcIntro _ _ _ _ _).mp (ShortI.bnumCode hT)).mp
    (ShortI.bnumCode hx)).mp (ShortI.bnumCode hy)).mp (ShortI.bnumCode ha)).mp
    (ShortI.eq _ _ hv fun i => by
      rw [← playsCodeV_nat]; exact pcTerm_nat PLAYS_TAIL_CODE (x i) (y i) a)

end PlaysCode

/-! ### 5. The code of the hypothesis a node searches for -/

section HypCode

variable {ι : Type} {n : ι → ℕ}

section Models

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code of a conjunction from the codes of its conjuncts. -/
noncomputable def andCodeV (c₁ c₂ : V) : V := 13 + 32 * (c₁ + base32PowV c₁ * c₂)

/-- The code of `Plays(p, q, ah) ⋏ Plays(q, p, ah)`. -/
noncomputable def bothCodeV (T p q : V) (ah : ℕ) : V :=
  andCodeV (playsCodeV T p q ah) (playsCodeV T q p ah)

/-- The code of the hypothesis `plays self opp a`, for the action coded `ah`. -/
def selfOppCode (ah : ℕ) : ℕ := bPair (ah + 1) (bPair 0 1)

/-- The code of the hypothesis `outcomeHyp a`, for the action coded `ah`. -/
def bothCode (ah : ℕ) : ℕ := bPair 5 (bPair (selfOppCode ah) (hypCode ah))

/-- The code of the hypothesis of a node: `outcomeHyp a` if `j`, else `plays opp self a`. -/
def hypK (j : Bool) (ah : ℕ) : ℕ := bif j then bothCode ah else hypCode ah

/-- The code of the sentence a node of the program `p` searches for against `q`. -/
noncomputable def hcodeV (j : Bool) (ah : ℕ) (T p q : V) : V :=
  bif j then bothCodeV T p q ah else playsCodeV T q p ah

/-- A table row recording the code of `plays self opp ah`. -/
lemma row_selfOpp (T p q i cur : V) {ah : ℕ} (hah : ah < 3) (p1 p2 w6 hc1 c1 hc2 c2 : V) :
    RowBodyV T p q i cur ((selfOppCode ah : ℕ) : V) (playsCodeV T p q ah) p1 p2 (ah : V)
      ((bPair 0 1 : ℕ) : V) 0 1 p q w6 cur hc1 c1 hc2 c2 := by
  have h1 := BPairRelV_cast (V := V) (ah + 1) (bPair 0 1)
  have h2 := BPairRelV_cast (V := V) 0 1
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [Nat.cast_zero, Nat.cast_one] at h2
  exact Or.inl ⟨rfl, by exact_mod_cast hah, h1, h2, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩),
    rfl⟩

/-- A table row recording the code of `plays opp self ah`. -/
lemma row_oppSelf (T p q i cur : V) {ah : ℕ} (hah : ah < 3) (p1 p2 w6 hc1 c1 hc2 c2 : V) :
    RowBodyV T p q i cur ((hypCode ah : ℕ) : V) (playsCodeV T q p ah) p1 p2 (ah : V)
      ((bPair 1 0 : ℕ) : V) 1 0 q p w6 cur hc1 c1 hc2 c2 := by
  have h1 := BPairRelV_cast (V := V) (ah + 1) (bPair 1 0)
  have h2 := BPairRelV_cast (V := V) 1 0
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [Nat.cast_zero, Nat.cast_one] at h2
  exact Or.inl ⟨rfl, by exact_mod_cast hah, h1, h2, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩,
    rfl⟩

/-- A table row recording the code of the conjunction of the hypotheses of rows `p1`, `p2`. -/
lemma row_both (T p q i cur : V) (ah : ℕ) {p1 p2 : V} (h1 : p1 < i) (h2 : p2 < i)
    (w3 w4 w5 w6 : V) :
    RowBodyV T p q i cur ((bothCode ah : ℕ) : V) (bothCodeV T p q ah) p1 p2
      ((bPair (selfOppCode ah) (hypCode ah) : ℕ) : V) (base32DualV (playsCodeV T p q ah))
      (base32PowV (playsCodeV T p q ah)) w3 w4 w5 w6 cur
      ((selfOppCode ah : ℕ) : V) (playsCodeV T p q ah) ((hypCode ah : ℕ) : V)
      (playsCodeV T q p ah) := by
  have h5 := BPairRelV_cast (V := V) 5 (bPair (selfOppCode ah) (hypCode ah))
  rw [Nat.cast_ofNat] at h5
  exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2, h5, BPairRelV_cast _ _, ⟨rfl, rfl⟩, rfl⟩))

/-- A table row for a search node. -/
lemma row_search {restrict : Bool} {tag cur k hyp th el x0 r1 r2 : V} (htag : TagOf restrict tag)
    (hdec : SearchDecV tag cur k hyp th el x0 r1 r2) (T p q i : V) {p1 : V} (hp1 : p1 < i)
    (p2 code1 hc2 c2 nxt : V)
    (hstep : (BoxCoreV restrict k code1 ∧ nxt = th) ∨ (¬ BoxCoreV restrict k code1 ∧ nxt = el)) :
    RowBodyV T p q i cur 0 0 p1 p2 x0 k r1 hyp r2 th el nxt hyp code1 hc2 c2 := by
  have srow : SearchRowV restrict tag i cur 0 p1 x0 k r1 hyp r2 th el nxt hyp code1 :=
    ⟨rfl, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, hp1, rfl, hstep⟩
  rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl srow))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr srow))))

/-- Read a table stored as a list, twelve columns per row, by the value of each cell. -/
lemma beta_cells (xs : List V) : ∃ c d : V, ∀ (i j : ℕ) (v : V), xs[12 * i + j]? = some v →
    beta c d (12 * (i : V) + (j : V)) = v := by
  obtain ⟨c, d, E⟩ := beta_table xs
  refine ⟨c, d, fun i j v hv => ?_⟩
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  exact E i j h

local macro "tb" E:ident i:num j:num : tactic =>
  `(tactic| (simpa using $E:ident $i $j _ rfl))

/-- A search whose hypothesis `outcomeHyp ah` is provable within budget takes its `then` branch;
if that branch is the constant `a`, the program plays `a`. -/
theorem playsV_of_boxBoth {restrict : Bool} {tag T p q k th el x0 r1 r2 : V}
    (htag : TagOf restrict tag) (ah a : ℕ) (hah : ah < 3) (ha : a < 3)
    (hdec : SearchDecV tag p k ((bothCode ah : ℕ) : V) th el x0 r1 r2) (hth : th = 4 * (a : V))
    (hbx : BoxCoreV restrict k (bothCodeV T p q ah)) : PlaysV T p q a := by
  let xs : List V :=
    [p, ((selfOppCode ah : ℕ) : V), playsCodeV T p q ah, 0, 0, (ah : V),
      ((bPair 0 1 : ℕ) : V), 0, 1, p, q, 0,
     p, ((hypCode ah : ℕ) : V), playsCodeV T q p ah, 0, 0, (ah : V),
      ((bPair 1 0 : ℕ) : V), 1, 0, q, p, 0,
     p, ((bothCode ah : ℕ) : V), bothCodeV T p q ah, 0, 1,
      ((bPair (selfOppCode ah) (hypCode ah) : ℕ) : V), base32DualV (playsCodeV T p q ah),
      base32PowV (playsCodeV T p q ah), 0, 0, 0, 0,
     p, 0, 0, 2, 0, x0, k, r1, ((bothCode ah : ℕ) : V), r2, th, el,
     th]
  obtain ⟨c, d, E⟩ := beta_cells xs
  have haV : (a : V) < 3 := by exact_mod_cast ha
  refine ⟨c, d, 4, ⟨by tb E 0 0, ?_, haV⟩, fun i hi => ?_⟩
  · rw [← hth]; tb E 4 0
  · rcases lt_four_cases hi with rfl | rfl | rfl | rfl
    · exact rowOKV_of (row_selfOpp T p q 0 p hah 0 0 0 _ _ _ _)
        (by tb E 0 0) (by tb E 0 1) (by tb E 0 2) (by tb E 0 3)
        (by tb E 0 4) (by tb E 0 5) (by tb E 0 6) (by tb E 0 7) (by tb E 0 8)
        (by tb E 0 9) (by tb E 0 10) (by tb E 0 11) (by tb E 1 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_oppSelf T p q 1 p hah 0 0 0 _ _ _ _)
        (by tb E 1 0) (by tb E 1 1) (by tb E 1 2) (by tb E 1 3)
        (by tb E 1 4) (by tb E 1 5) (by tb E 1 6) (by tb E 1 7) (by tb E 1 8)
        (by tb E 1 9) (by tb E 1 10) (by tb E 1 11)
        (by rw [one_add_one_eq_two]; tb E 2 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_both T p q 2 p ah (p1 := 0) (p2 := 1) (by norm_num) (by norm_num)
          0 0 0 0)
        (by tb E 2 0) (by tb E 2 1) (by tb E 2 2) (by tb E 2 3)
        (by tb E 2 4) (by tb E 2 5) (by tb E 2 6) (by tb E 2 7) (by tb E 2 8)
        (by tb E 2 9) (by tb E 2 10) (by tb E 2 11)
        (by rw [two_add_one_eq_three]; tb E 3 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 1 1) (by tb E 1 2)
    · exact rowOKV_of (row_search htag hdec T p q 3 (p1 := 2) (by norm_num) 0
          (bothCodeV T p q ah) _ _ th (Or.inl ⟨hbx, rfl⟩))
        (by tb E 3 0) (by tb E 3 1) (by tb E 3 2) (by tb E 3 3)
        (by tb E 3 4) (by tb E 3 5) (by tb E 3 6) (by tb E 3 7) (by tb E 3 8)
        (by tb E 3 9) (by tb E 3 10) (by tb E 3 11)
        (by rw [three_add_one_eq_four]; tb E 4 0)
        (by tb E 2 1) (by tb E 2 2) (by tb E 0 1) (by tb E 0 2)

lemma lt_succ_cases {i m : V} (h : i < m + 1) : i < m ∨ i = m :=
  lt_or_eq_of_le (le_iff_lt_succ.mpr h)

lemma lt_eight_cases {i : V} (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have e8 : (8 : V) = 7 + 1 := by norm_num
  have e7 : (7 : V) = 6 + 1 := by norm_num
  have e6 : (6 : V) = 5 + 1 := by norm_num
  have e5 : (5 : V) = 4 + 1 := by norm_num
  rcases lt_succ_cases (e8 ▸ h) with h | rfl
  · rcases lt_succ_cases (e7 ▸ h) with h | rfl
    · rcases lt_succ_cases (e6 ▸ h) with h | rfl
      · rcases lt_succ_cases (e5 ▸ h) with h | rfl
        · rcases lt_four_cases h with rfl | rfl | rfl | rfl <;> simp
        · simp
      · simp
    · simp
  · simp

/-- A search whose hypothesis `outcomeHyp ahC` is not provable falls to its `else` branch; if
that is a search whose hypothesis `outcomeHyp ahD` is provable and whose `then` branch is the
constant `a`, the program plays `a`. -/
theorem playsV_of_notBoxBoth_boxBoth {r₁ r₂ : Bool}
    {tag₁ tag₂ T p q k thC el x0 r1 r2 k' th' el' y0 s1 s2 : V}
    (htag₁ : TagOf r₁ tag₁) (htag₂ : TagOf r₂ tag₂) (ahC ahD a : ℕ)
    (hC3 : ahC < 3) (hD3 : ahD < 3) (ha : a < 3)
    (hdec : SearchDecV tag₁ p k ((bothCode ahC : ℕ) : V) thC el x0 r1 r2)
    (hdec' : SearchDecV tag₂ el k' ((bothCode ahD : ℕ) : V) th' el' y0 s1 s2)
    (hth' : th' = 4 * (a : V))
    (hnbox : ¬ BoxCoreV r₁ k (bothCodeV T p q ahC))
    (hbx : BoxCoreV r₂ k' (bothCodeV T p q ahD)) : PlaysV T p q a := by
  let xs : List V :=
    [p, ((selfOppCode ahC : ℕ) : V), playsCodeV T p q ahC, 0, 0, (ahC : V),
      ((bPair 0 1 : ℕ) : V), 0, 1, p, q, 0,
     p, ((hypCode ahC : ℕ) : V), playsCodeV T q p ahC, 0, 0, (ahC : V),
      ((bPair 1 0 : ℕ) : V), 1, 0, q, p, 0,
     p, ((bothCode ahC : ℕ) : V), bothCodeV T p q ahC, 0, 1,
      ((bPair (selfOppCode ahC) (hypCode ahC) : ℕ) : V), base32DualV (playsCodeV T p q ahC),
      base32PowV (playsCodeV T p q ahC), 0, 0, 0, 0,
     p, 0, 0, 2, 0, x0, k, r1, ((bothCode ahC : ℕ) : V), r2, thC, el,
     el, ((selfOppCode ahD : ℕ) : V), playsCodeV T p q ahD, 0, 0, (ahD : V),
      ((bPair 0 1 : ℕ) : V), 0, 1, p, q, 0,
     el, ((hypCode ahD : ℕ) : V), playsCodeV T q p ahD, 0, 0, (ahD : V),
      ((bPair 1 0 : ℕ) : V), 1, 0, q, p, 0,
     el, ((bothCode ahD : ℕ) : V), bothCodeV T p q ahD, 4, 5,
      ((bPair (selfOppCode ahD) (hypCode ahD) : ℕ) : V), base32DualV (playsCodeV T p q ahD),
      base32PowV (playsCodeV T p q ahD), 0, 0, 0, 0,
     el, 0, 0, 6, 0, y0, k', s1, ((bothCode ahD : ℕ) : V), s2, th', el',
     th']
  obtain ⟨c, d, E⟩ := beta_cells xs
  have haV : (a : V) < 3 := by exact_mod_cast ha
  have e5 : (4 : V) + 1 = 5 := by norm_num
  have e6 : (5 : V) + 1 = 6 := by norm_num
  have e7 : (6 : V) + 1 = 7 := by norm_num
  have e8 : (7 : V) + 1 = 8 := by norm_num
  refine ⟨c, d, 8, ⟨by tb E 0 0, ?_, haV⟩, fun i hi => ?_⟩
  · rw [← hth']; tb E 8 0
  · rcases lt_eight_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowOKV_of (row_selfOpp T p q 0 p hC3 0 0 0 _ _ _ _)
        (by tb E 0 0) (by tb E 0 1) (by tb E 0 2) (by tb E 0 3)
        (by tb E 0 4) (by tb E 0 5) (by tb E 0 6) (by tb E 0 7) (by tb E 0 8)
        (by tb E 0 9) (by tb E 0 10) (by tb E 0 11) (by tb E 1 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_oppSelf T p q 1 p hC3 0 0 0 _ _ _ _)
        (by tb E 1 0) (by tb E 1 1) (by tb E 1 2) (by tb E 1 3)
        (by tb E 1 4) (by tb E 1 5) (by tb E 1 6) (by tb E 1 7) (by tb E 1 8)
        (by tb E 1 9) (by tb E 1 10) (by tb E 1 11)
        (by rw [one_add_one_eq_two]; tb E 2 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_both T p q 2 p ahC (p1 := 0) (p2 := 1) (by norm_num) (by norm_num)
          0 0 0 0)
        (by tb E 2 0) (by tb E 2 1) (by tb E 2 2) (by tb E 2 3)
        (by tb E 2 4) (by tb E 2 5) (by tb E 2 6) (by tb E 2 7) (by tb E 2 8)
        (by tb E 2 9) (by tb E 2 10) (by tb E 2 11)
        (by rw [two_add_one_eq_three]; tb E 3 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 1 1) (by tb E 1 2)
    · exact rowOKV_of (row_search htag₁ hdec T p q 3 (p1 := 2) (by norm_num) 0
          (bothCodeV T p q ahC) _ _ el (Or.inr ⟨hnbox, rfl⟩))
        (by tb E 3 0) (by tb E 3 1) (by tb E 3 2) (by tb E 3 3)
        (by tb E 3 4) (by tb E 3 5) (by tb E 3 6) (by tb E 3 7) (by tb E 3 8)
        (by tb E 3 9) (by tb E 3 10) (by tb E 3 11)
        (by rw [three_add_one_eq_four]; tb E 4 0)
        (by tb E 2 1) (by tb E 2 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_selfOpp T p q 4 el hD3 0 0 0 _ _ _ _)
        (by tb E 4 0) (by tb E 4 1) (by tb E 4 2) (by tb E 4 3)
        (by tb E 4 4) (by tb E 4 5) (by tb E 4 6) (by tb E 4 7) (by tb E 4 8)
        (by tb E 4 9) (by tb E 4 10) (by tb E 4 11)
        (by rw [e5]; tb E 5 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_oppSelf T p q 5 el hD3 0 0 0 _ _ _ _)
        (by tb E 5 0) (by tb E 5 1) (by tb E 5 2) (by tb E 5 3)
        (by tb E 5 4) (by tb E 5 5) (by tb E 5 6) (by tb E 5 7) (by tb E 5 8)
        (by tb E 5 9) (by tb E 5 10) (by tb E 5 11)
        (by rw [e6]; tb E 6 0)
        (by tb E 0 1) (by tb E 0 2) (by tb E 0 1) (by tb E 0 2)
    · exact rowOKV_of (row_both T p q 6 el ahD (p1 := 4) (p2 := 5) (by norm_num) (by norm_num)
          0 0 0 0)
        (by tb E 6 0) (by tb E 6 1) (by tb E 6 2) (by tb E 6 3)
        (by tb E 6 4) (by tb E 6 5) (by tb E 6 6) (by tb E 6 7) (by tb E 6 8)
        (by tb E 6 9) (by tb E 6 10) (by tb E 6 11)
        (by rw [e7]; tb E 7 0)
        (by tb E 4 1) (by tb E 4 2) (by tb E 5 1) (by tb E 5 2)
    · exact rowOKV_of (row_search htag₂ hdec' T p q 7 (p1 := 6) (by norm_num) 0
          (bothCodeV T p q ahD) _ _ th' (Or.inl ⟨hbx, rfl⟩))
        (by tb E 7 0) (by tb E 7 1) (by tb E 7 2) (by tb E 7 3)
        (by tb E 7 4) (by tb E 7 5) (by tb E 7 6) (by tb E 7 7) (by tb E 7 8)
        (by tb E 7 9) (by tb E 7 10) (by tb E 7 11)
        (by rw [e8]; tb E 8 0)
        (by tb E 6 1) (by tb E 6 2) (by tb E 0 1) (by tb E 0 2)

/-- A search for either kind of hypothesis that succeeds takes its `then` branch. -/
theorem playsV_of_boxK (j : Bool) {restrict : Bool} {tag T p q k th el x0 r1 r2 : V}
    (htag : TagOf restrict tag) (ah a : ℕ) (hah : ah < 3) (ha : a < 3)
    (hdec : SearchDecV tag p k ((hypK j ah : ℕ) : V) th el x0 r1 r2) (hth : th = 4 * (a : V))
    (hbx : BoxCoreV restrict k (hcodeV j ah T p q)) : PlaysV T p q a := by
  cases j
  · exact playsV_of_box htag ah a hah ha hdec hth (hypPlaysDecV_cast ah) hbx
  · exact playsV_of_boxBoth htag ah a hah ha hdec hth hbx

/-- Two nested searches for either kind of hypothesis, the first failing and the second
succeeding. -/
theorem playsV_of_notBox_boxK (j : Bool) {r₁ r₂ : Bool}
    {tag₁ tag₂ T p q k thC el x0 r1 r2 k' th' el' y0 s1 s2 : V}
    (htag₁ : TagOf r₁ tag₁) (htag₂ : TagOf r₂ tag₂) (ahC ahD a : ℕ)
    (hC3 : ahC < 3) (hD3 : ahD < 3) (ha : a < 3)
    (hdec : SearchDecV tag₁ p k ((hypK j ahC : ℕ) : V) thC el x0 r1 r2)
    (hdec' : SearchDecV tag₂ el k' ((hypK j ahD : ℕ) : V) th' el' y0 s1 s2)
    (hth' : th' = 4 * (a : V))
    (hnbox : ¬ BoxCoreV r₁ k (hcodeV j ahC T p q))
    (hbx : BoxCoreV r₂ k' (hcodeV j ahD T p q)) : PlaysV T p q a := by
  cases j
  · exact playsV_of_notBox_box htag₁ htag₂ ahC ahD a hC3 hD3 ha hdec (hypPlaysDecV_cast ahC)
      hdec' hth' (hypPlaysDecV_cast ahD) hnbox hbx
  · exact playsV_of_notBoxBoth_boxBoth htag₁ htag₂ ahC ahD a hC3 hD3 ha hdec hdec' hth' hnbox
      hbx

lemma mul_of_appendDual {dl pw c₂ w₀ w₁ z : V} (h0 : w₀ = dl + pw * 1)
    (h1 : w₁ = dl + pw * (c₂ + 1)) (h2 : w₁ = w₀ + z) : z = pw * c₂ := by
  subst h0 h1
  have h : dl + pw * 1 + z = dl + pw * 1 + pw * c₂ := by rw [← h2]; ring
  exact add_left_cancel h

end Models

/-- `h` is the code of the conjunction of the sentences coded `c₁` and `c₂`; parameters
`(c₁, c₂, h)`. The product `base32PowV c₁ * c₂` is the difference of two appended codes. -/
noncomputable def andSemi : ArithmeticSemisentence 3 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (eqAt (#0 : ArithTerm 7) (tAdd #5 (tNum 1)) ⋏
    (adAt (#4 : ArithTerm 7) (tNum 1) #1 ⋏ (adAt (#4 : ArithTerm 7) #0 #2 ⋏
      (eqAt (#2 : ArithTerm 7) (tAdd #1 #3) ⋏
        eqAt (#6 : ArithTerm 7) (tAdd (tNum 13) (tMul (tNum 32) (tAdd #4 #3))))))))))

noncomputable def andAt {m : ℕ} (c₁ c₂ h : ArithTerm m) : ArithmeticSemisentence m :=
  Semiformula.subst andSemi ![c₁, c₂, h]

lemma rk_adAt {m : ℕ} (t u w : ArithTerm m) : RankLE (adAt t u w) 2 2 := lowRank_adAt t u w

lemma rk_andAt {m : ℕ} (c₁ c₂ h : ArithTerm m) : RankLE (andAt c₁ c₂ h) 2 3 :=
  rk_subst (rk_ex (by decide) (rk_ex (by decide) (rk_ex (by decide) (rk_ex (by decide)
    (rk_and (rk_d0 _ 2 2) (rk_and (rk_adAt _ _ _) (rk_and (rk_adAt _ _ _)
      (rk_and (rk_d0 _ _ _) (rk_d0 _ _ _))))))))) _

lemma eval_andAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ}
    (c₁ c₂ h : ArithTerm m) (e : Fin m → V) :
    V ⊧/e (andAt c₁ c₂ h) ↔ h.valb e = andCodeV (c₁.valb e) (c₂.valb e) := by
  simp only [andAt, andSemi, evalb_subst3, evalb_ex, evalb_and, eval_adAt, SmallD0.eval_eq,
    tAdd_valb, tMul_valb, tNum_valb, Semiterm.val_bvar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · rintro ⟨z, w1, w0, y1, rfl, h0, h1, h2, h3⟩
    rw [h3, andCodeV, mul_of_appendDual h0 h1 h2]
  · intro hh
    exact ⟨base32PowV (c₁.valb e) * c₂.valb e, _, _, _, rfl, rfl, rfl, by ring, hh⟩

lemma instNum_andAt {m : ℕ} (c₁ c₂ h : ArithTerm m) (v : Fin m → ℕ) :
    instNum (andAt c₁ c₂ h) v = andAt (numSub v c₁) (numSub v c₂) (numSub v h) := by
  rw [andAt, instNum_subst, andAt]
  congr 1
  funext i; fin_cases i <;> rfl

/-- Variables `(c₁, c₂, h, y, w₀, w₁, z)`. -/
noncomputable def andIntro : ArithmeticSemisentence 7 :=
  eqAt (#3 : ArithTerm 7) (tAdd #1 (tNum 1)) 🡒 adAt (#0 : ArithTerm 7) (tNum 1) #4 🡒
    adAt (#0 : ArithTerm 7) #3 #5 🡒 eqAt (#5 : ArithTerm 7) (tAdd #4 #6) 🡒
    eqAt (#2 : ArithTerm 7) (tAdd (tNum 13) (tMul (tNum 32) (tAdd #0 #6))) 🡒 andAt #0 #1 #2

lemma rk_andIntro : RankLE andIntro 3 3 :=
  rk_imp (rk_d0 _ _ _) (rk_imp ((rk_adAt _ _ _).mono (by decide) (by decide))
    (rk_imp ((rk_adAt _ _ _).mono (by decide) (by decide)) (rk_imp (rk_d0 _ _ _)
      (rk_imp (rk_d0 _ _ _) ((rk_andAt _ _ _).mono (by decide) le_rfl)))))

lemma andIntro_valid (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 7 → V) :
    V ⊧/e andIntro := by
  simp only [andIntro, evalb_imp, eval_andAt, eval_adAt, SmallD0.eval_eq, tAdd_valb, tMul_valb,
    tNum_valb, Semiterm.val_bvar, Nat.cast_ofNat, Nat.cast_one]
  intro hy h0 h1 h2 h3
  rw [hy] at h1
  rw [h3, andCodeV, mul_of_appendDual h0 h1 h2]

lemma instNum_andIntro (c₁ c₂ h y w₀ w₁ z : ℕ) :
    instNum andIntro ![c₁, c₂, h, y, w₀, w₁, z] =
      (instNum (eqAt (#3 : ArithTerm 7) (tAdd #1 (tNum 1))) ![c₁, c₂, h, y, w₀, w₁, z] 🡒
        adAt (bnum c₁) (bnum 1) (bnum w₀) 🡒 adAt (bnum c₁) (bnum y) (bnum w₁) 🡒
        instNum (eqAt (#5 : ArithTerm 7) (tAdd #4 #6)) ![c₁, c₂, h, y, w₀, w₁, z] 🡒
        instNum (eqAt (#2 : ArithTerm 7) (tAdd (tNum 13) (tMul (tNum 32) (tAdd #0 #6))))
          ![c₁, c₂, h, y, w₀, w₁, z] 🡒
        andAt (bnum c₁) (bnum c₂) (bnum h)) := by
  simp only [andIntro, instNum_imp, instNum_adAt, instNum_andAt, numSub_bvar, numSub_tNum]
  rfl

lemma sentTokLen_and (σ τ : ArithmeticSentence) :
    sentTokLen (σ ⋏ τ) = sentTokLen σ + sentTokLen τ + 1 := by
  simp only [sentTokLen, toksOfForm, List.length_cons, List.length_append]

lemma adVal_le {ts : List ℕ} (hts : ∀ t ∈ ts, t ≤ 16) (y : ℕ) :
    adVal ts y ≤ 32 ^ ts.length * (y + 1) := by
  rw [adVal_eq]
  have h := encodeTokens_lt (xs := ts.map flipTok) (fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact lt_of_le_of_lt (flipTok_le (hts u hu)) (by decide))
  rw [List.length_map, show TOK_BASE = 32 from rfl] at h
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma logBdd_adVal {ts : ι → List ℕ} {y : ι → ℕ} (hts : ∀ i, ∀ t ∈ ts i, t ≤ 16)
    (hlen : PolyBdd n fun i => (ts i).length) (hy : LogBdd n y) :
    LogBdd n fun i => adVal (ts i) (y i) :=
  (PolyBdd.add (PolyBdd.add (PolyBdd.mul (PolyBdd.const 5) hlen) hy) (PolyBdd.const 1)).mono
    fun i => by
      have h : adVal (ts i) (y i) ≤ 2 ^ (5 * (ts i).length + (Nat.log2 (y i) + 1)) := by
        refine (adVal_le (hts i) (y i)).trans ?_
        rw [pow_add, pow_mul]
        exact Nat.mul_le_mul (le_of_eq (by norm_num)) (lt_two_pow_log2_succ (y i))
      have h' := log2_mono h
      rw [log2_two_pow] at h'
      omega

/-- `𝗜𝚺₁` proves in polynomial length that the numeral of the code of `σ ⋏ τ` is the code of the
conjunction of the sentences coded by the numerals of the codes of `σ` and `τ`. -/
theorem short_and {σ τ : ι → ArithmeticSentence} (hσ : PolyBdd n fun i => sentTokLen (σ i))
    (hτ : PolyBdd n fun i => sentTokLen (τ i)) :
    ShortI n fun i => andAt (bnum (sentCode (σ i))) (bnum (sentCode (τ i)))
      (bnum (sentCode (σ i ⋏ τ i))) := by
  let vec : ι → Fin 7 → ℕ := fun i => ![sentCode (σ i), sentCode (τ i), sentCode (σ i ⋏ τ i),
    sentCode (τ i) + 1, adVal (toksOfForm (σ i)) 1, adVal (toksOfForm (σ i)) (sentCode (τ i) + 1),
    32 ^ sentTokLen (σ i) * sentCode (τ i)]
  have h1 : LogBdd n fun i => sentCode (σ i) := logBdd_sentCode hσ
  have h2 : LogBdd n fun i => sentCode (τ i) := logBdd_sentCode hτ
  have h3 : LogBdd n fun i => sentCode (σ i ⋏ τ i) :=
    logBdd_sentCode (((hσ.add hτ).add (PolyBdd.const 1)).mono fun i =>
      (sentTokLen_and _ _).le)
  have hy : LogBdd n fun i => sentCode (τ i) + 1 := h2.add (LogBdd.const 1)
  have hts : ∀ i, ∀ t ∈ toksOfForm (σ i), t ≤ 16 := fun i t ht => (toksOfForm_mem _ ht).2
  have hw0 : LogBdd n fun i => adVal (toksOfForm (σ i)) 1 :=
    logBdd_adVal hts hσ (LogBdd.const 1)
  have hw1 : LogBdd n fun i => adVal (toksOfForm (σ i)) (sentCode (τ i) + 1) :=
    logBdd_adVal hts hσ hy
  have hz : LogBdd n fun i => 32 ^ sentTokLen (σ i) * sentCode (τ i) :=
    h3.mono fun i => by rw [sentCode_and]; omega
  have hv : PolyBdd n fun i => logSum (vec i) :=
    h1.logSum_cons (h2.logSum_cons (h3.logSum_cons (hy.logSum_cons (hw0.logSum_cons
      (hw1.logSum_cons (hz.logSum_cons polyBdd_logSum_nil))))))
  have hI : ShortI n fun i => instNum andIntro (vec i) :=
    ShortI.inst (rk_andIntro.1.trans (by decide)) (rk_andIntro.2.trans (by decide))
      andIntro_valid hv
  have fA0 : ShortI n fun i => adAt (bnum (sentCode (σ i))) (bnum 1)
      (bnum (adVal (toksOfForm (σ i)) 1)) :=
    ShortI.appendDual (ts := fun i => toksOfForm (σ i)) (y := fun _ => 1)
      (fun i t ht => toksOfForm_mem _ ht) (fun _ => Nat.one_pos) hσ
      (PolyBdd.add (PolyBdd.add h1 (LogBdd.const 1)) hw0)
  have fA1 : ShortI n fun i => adAt (bnum (sentCode (σ i))) (bnum (sentCode (τ i) + 1))
      (bnum (adVal (toksOfForm (σ i)) (sentCode (τ i) + 1))) :=
    ShortI.appendDual (ts := fun i => toksOfForm (σ i)) (y := fun i => sentCode (τ i) + 1)
      (fun i t ht => toksOfForm_mem _ ht) (fun _ => Nat.succ_pos _) hσ
      (PolyBdd.add (PolyBdd.add h1 hy) hw1)
  exact (((((hI.congr fun i => instNum_andIntro _ _ _ _ _ _ _).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      rfl)).mp fA0).mp fA1).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, valb_bvar]
      show adVal (toksOfForm (σ i)) (sentCode (τ i) + 1) =
        adVal (toksOfForm (σ i)) 1 + 32 ^ sentTokLen (σ i) * sentCode (τ i)
      rw [adVal_eq, adVal_eq, sentTokLen]; ring)).mp
    (ShortI.eq _ _ hv fun i => by
      simp only [tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Arithmetic.natCast_nat]
      exact sentCode_and _ _)

/-- `h` is the code of `Plays(p, q, ah) ⋏ Plays(q, p, ah)`; parameters `(T, p, q, h)`. -/
noncomputable def bothSemi (ah : ℕ) : ArithmeticSemisentence 4 :=
  ∃¹ (∃¹ (pcA (#2 : ArithTerm 6) #3 #4 (tNum ah) #0 ⋏
    (pcA (#2 : ArithTerm 6) #4 #3 (tNum ah) #1 ⋏ andAt (#0 : ArithTerm 6) #1 #5)))

/-- `h` is the code of the sentence a node of `p` searches for against `q`. -/
noncomputable def hcAt (j : Bool) (ah : ℕ) {m : ℕ} (T p q h : ArithTerm m) :
    ArithmeticSemisentence m :=
  bif j then Semiformula.subst (bothSemi ah) ![T, p, q, h] else pcA T q p (tNum ah) h

lemma rk_hcAt (j : Bool) (ah : ℕ) {m : ℕ} (T p q h : ArithTerm m) :
    RankLE (hcAt j ah T p q h) 2 3 := by
  cases j
  · exact (rk_pcA _ _ _ _ _).mono (by decide) (by decide)
  · exact rk_subst (rk_ex (by decide) (rk_ex (by decide)
      (rk_and ((rk_pcA _ _ _ _ _).mono (by decide) (by decide))
        (rk_and ((rk_pcA _ _ _ _ _).mono (by decide) (by decide)) (rk_andAt _ _ _))))) _

lemma eval_hcAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (j : Bool) (ah : ℕ)
    {m : ℕ} (T p q h : ArithTerm m) (e : Fin m → V) :
    V ⊧/e (hcAt j ah T p q h) ↔ h.valb e = hcodeV j ah (T.valb e) (p.valb e) (q.valb e) := by
  cases j
  · simp only [hcAt, hcodeV, Bool.cond_false, pcA, evalb_subst5, playsCodeSemi_eval, tNum_valb]
  · simp only [hcAt, hcodeV, Bool.cond_true, bothSemi, evalb_subst4, evalb_ex, evalb_and, pcA,
      evalb_subst5, playsCodeSemi_eval, eval_andAt, tNum_valb, valb_bvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, bothCodeV]
    constructor
    · rintro ⟨c2, c1, rfl, rfl, hh⟩
      exact hh
    · intro hh
      exact ⟨_, _, rfl, rfl, hh⟩

lemma instNum_hcAt (j : Bool) (ah : ℕ) {m : ℕ} (T p q h : ArithTerm m) (v : Fin m → ℕ) :
    instNum (hcAt j ah T p q h) v =
      hcAt j ah (numSub v T) (numSub v p) (numSub v q) (numSub v h) := by
  cases j
  · simp only [hcAt, Bool.cond_false, instNum_pcA, numSub_tNum]
    rfl
  · simp only [hcAt, Bool.cond_true]
    rw [instNum_subst]
    congr 1
    funext i; fin_cases i <;> rfl

/-- Variables `(T, p, q, h, c₁, c₂)`. -/
noncomputable def hcIntro (ah : ℕ) : ArithmeticSemisentence 6 :=
  pcA (#0 : ArithTerm 6) #1 #2 (tNum ah) #4 🡒 pcA (#0 : ArithTerm 6) #2 #1 (tNum ah) #5 🡒
    andAt (#4 : ArithTerm 6) #5 #3 🡒 hcAt true ah #0 #1 #2 #3

lemma rk_hcIntro (ah : ℕ) : RankLE (hcIntro ah) 3 3 :=
  rk_imp ((rk_pcA _ _ _ _ _).mono (by decide) (by decide))
    (rk_imp ((rk_pcA _ _ _ _ _).mono (by decide) (by decide))
      (rk_imp ((rk_andAt _ _ _).mono (by decide) le_rfl)
        ((rk_hcAt _ _ _ _ _ _).mono (by decide) le_rfl)))

lemma hcIntro_valid (ah : ℕ) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 6 → V) : V ⊧/e (hcIntro ah) := by
  simp only [hcIntro, evalb_imp, eval_hcAt, eval_andAt, pcA, evalb_subst5, playsCodeSemi_eval,
    tNum_valb, valb_bvar, hcodeV, Bool.cond_true, bothCodeV]
  intro h1 h2 h3
  rw [h3, h1, h2]

lemma instNum_hcIntro (ah T x y h c₁ c₂ : ℕ) :
    instNum (hcIntro ah) ![T, x, y, h, c₁, c₂] =
      (pcA (bnum T) (bnum x) (bnum y) (bnum ah) (bnum c₁) 🡒
        pcA (bnum T) (bnum y) (bnum x) (bnum ah) (bnum c₂) 🡒
        andAt (bnum c₁) (bnum c₂) (bnum h) 🡒 hcAt true ah (bnum T) (bnum x) (bnum y) (bnum h)) := by
  simp only [hcIntro, instNum_imp, instNum_pcA, instNum_andAt, instNum_hcAt, numSub_bvar,
    numSub_tNum]
  rfl

/-- The sentence a node of the program coded `x` searches for against the program coded `y`. -/
def hsent (j : Bool) (ah x y : ℕ) : ArithmeticSentence :=
  bif j then playsSentCode x y ah ⋏ playsSentCode y x ah else playsSentCode y x ah

lemma small_hsent (j : Bool) (ah : ℕ) {x y : ι → ℕ} (hx : LogBdd n x) (hy : LogBdd n y) :
    PolyBdd n fun i => sentTokLen (hsent j ah (x i) (y i)) := by
  cases j
  · exact small_playsCode hy hx ah
  · exact (((small_playsCode hx hy ah).add (small_playsCode hy hx ah)).add
      (PolyBdd.const 1)).mono fun i => (sentTokLen_and _ _).le

/-- `𝗜𝚺₁` proves in polylogarithmic length that the numeral of the code of the sentence searched
for is that code. -/
theorem short_hc (j : Bool) (ah : ℕ) {x y : ι → ℕ} (hx : LogBdd n x) (hy : LogBdd n y) :
    ShortI n fun i => hcAt j ah (bnum PLAYS_TAIL_CODE) (bnum (x i)) (bnum (y i))
      (bnum (sentCode (hsent j ah (x i) (y i)))) := by
  cases j
  · exact short_pc ah hy hx
  · have hT : LogBdd n fun _ : ι => PLAYS_TAIL_CODE := LogBdd.const _
    have h1 : LogBdd n fun i => sentCode (playsSentCode (x i) (y i) ah) :=
      logBdd_sentCode (small_playsCode hx hy ah)
    have h2 : LogBdd n fun i => sentCode (playsSentCode (y i) (x i) ah) :=
      logBdd_sentCode (small_playsCode hy hx ah)
    have hh : LogBdd n fun i => sentCode (hsent true ah (x i) (y i)) :=
      logBdd_sentCode (small_hsent true ah hx hy)
    have hv : PolyBdd n fun i => logSum ![PLAYS_TAIL_CODE, x i, y i,
        sentCode (hsent true ah (x i) (y i)), sentCode (playsSentCode (x i) (y i) ah),
        sentCode (playsSentCode (y i) (x i) ah)] :=
      hT.logSum_cons (hx.logSum_cons (hy.logSum_cons (hh.logSum_cons (h1.logSum_cons
        (h2.logSum_cons polyBdd_logSum_nil)))))
    have hI := ShortI.inst ((rk_hcIntro ah).1.trans (by decide))
      ((rk_hcIntro ah).2.trans (by decide)) (hcIntro_valid ah) hv
    exact (((hI.congr fun i => instNum_hcIntro ah _ _ _ _ _ _).mp (short_pc ah hx hy)).mp
      (short_pc ah hy hx)).mp
      (short_and (small_playsCode hx hy ah) (small_playsCode hy hx ah))

end HypCode

/-! ### 6. Branch specifications at numerals -/

section Specs

variable {ι : Type} {n : ι → ℕ}

lemma evalb_bot {V : Type} [ORingStructure V] {m : ℕ} (e : Fin m → V) :
    V ⊧/e (⊥ : ArithmeticSemisentence m) ↔ False := by simp [Semiformula.Evalb]

lemma rk_bot {m : ℕ} (s p : ℕ) : RankLE (⊥ : ArithmeticSemisentence m) s p := by
  have h : bpRanks (⊥ : ArithmeticSemisentence m) = (0, 0) := rfl
  simp [RankLE, sigRank, piRank, h]

lemma rk_boxAt (r : Bool) {m : ℕ} (t u : ArithTerm m) : RankLE (boxAt r t u) 2 2 :=
  lowRank_boxAt r t u

lemma instNum_bot {m : ℕ} (v : Fin m → ℕ) : instNum (⊥ : ArithmeticSemisentence m) v = ⊥ := by
  simp [instNum, Semiformula.subst]

lemma instNum_neg {m : ℕ} (φ : ArithmeticSemisentence m) (v : Fin m → ℕ) :
    instNum (∼φ) v = ∼ instNum φ v := by
  simp [instNum, Semiformula.subst]

lemma instNum_wrapAt (T : ℕ) {m : ℕ} (t u w : ArithTerm m) (v : Fin m → ℕ) :
    instNum (Semiformula.subst (Semiformula.subst playsWrap ![bnumAt 3 T, #0, #1, #2])
        ![t, u, w]) v =
      Semiformula.subst playsWrap ![bnum T, numSub v t, numSub v u, numSub v w] := by
  rw [instNum_subst, subst_subst]
  congr 1
  funext i
  fin_cases i
  · exact rew_bnumAux _ T
  · simp
  · simp
  · simp

lemma instNum_playsSemi {m : ℕ} (t u w : ArithTerm m) (v : Fin m → ℕ) :
    instNum (Semiformula.subst playsSemi ![t, u, w]) v =
      Semiformula.subst playsWrap
        ![bnum PLAYS_TAIL_CODE, numSub v t, numSub v u, numSub v w] :=
  instNum_wrapAt PLAYS_TAIL_CODE t u w v

lemma cast_four_mul {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a : ℕ) :
    ((4 * a : ℕ) : V) = 4 * (a : V) := by push_cast; ring

/-- A search node whose `then` branch is the constant `a`: a proof within budget of its
hypothesis gives `Plays(p, q, a)`. Variables `(p, q, k, el, h)`, with `h` the code of the
hypothesis. -/
noncomputable def specForm (r j : Bool) (ah a : ℕ) : ArithmeticSemisentence 5 :=
  nodeAt (searchTag r) (hypK j ah) (4 * a) (#0 : ArithTerm 5) #2 #3 🡒
    hcAt j ah (tNum PLAYS_TAIL_CODE) #0 #1 #4 🡒 boxAt r #2 #4 🡒
    Semiformula.subst playsSemi ![#0, #1, tNum a]

lemma rk_specForm (r j : Bool) (ah a : ℕ) : RankLE (specForm r j ah a) 3 4 :=
  rk_imp ((rk_nodeAt _ _ _ _ _ _).mono (by decide) (by decide))
    (rk_imp ((rk_hcAt _ _ _ _ _ _).mono (by decide) le_rfl)
      (rk_imp ((rk_boxAt _ _ _).mono (by decide) (by decide)) (rk_playsA _)))

lemma specForm_valid (r j : Bool) {ah a : ℕ} (hah : ah < 3) (ha : a < 3) (V : Type)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 5 → V) :
    V ⊧/e (specForm r j ah a) := by
  simp only [specForm, evalb_imp, eval_nodeAt, eval_hcAt, evalb_subst3, playsSemi_eval,
    eval_boxAt, tNum_valb, Semiterm.val_bvar]
  rintro ⟨r2, r1, x0, hdec⟩ hh hbx
  rw [hh] at hbx
  exact playsV_of_boxK j (tagOf_searchTag r) ah a hah ha hdec (cast_four_mul a) hbx

lemma instNum_specForm (r j : Bool) (ah a x y k el h : ℕ) :
    instNum (specForm r j ah a) ![x, y, k, el, h] =
      (nodeAt (searchTag r) (hypK j ah) (4 * a) (bnum x) (bnum k) (bnum el) 🡒
        hcAt j ah (bnum PLAYS_TAIL_CODE) (bnum x) (bnum y) (bnum h) 🡒
        boxAt r (bnum k) (bnum h) 🡒 playsSentCode x y a) := by
  simp only [specForm, instNum_imp, instNum_nodeAt, instNum_hcAt, instNum_boxAt,
    instNum_playsSemi, numSub_bvar, numSub_tNum]
  rfl

/-- **Search specification at numerals.** -/
theorem short_spec (r j : Bool) {ah a : ℕ} (hah : ah < 3) (ha : a < 3)
    {k el x y : ι → ℕ} (hk : LogBdd n k) (hel : LogBdd n el) (hy : LogBdd n y)
    (hx : ∀ i, x i = nodeCode (searchTag r) (hypK j ah) (4 * a) (k i) (el i)) :
    ShortI n fun i =>
      boxOf r (k i) (hsent j ah (x i) (y i)) 🡒 playsSentCode (x i) (y i) a := by
  have hxb : LogBdd n x := (logBdd_nodeCode _ _ _ hk hel).mono fun i => (hx i).le
  have hh : LogBdd n fun i => sentCode (hsent j ah (x i) (y i)) :=
    logBdd_sentCode (small_hsent j ah hxb hy)
  have hv : PolyBdd n fun i =>
      logSum ![x i, y i, k i, el i, sentCode (hsent j ah (x i) (y i))] :=
    hxb.logSum_cons (hy.logSum_cons (hk.logSum_cons (hel.logSum_cons
      (hh.logSum_cons polyBdd_logSum_nil))))
  have h0 := ShortI.inst ((rk_specForm r j ah a).1.trans (by decide))
    ((rk_specForm r j ah a).2.trans (by decide)) (specForm_valid r j hah ha) hv
  exact ((h0.congr fun i => instNum_specForm r j ah a _ _ _ _ _).mp
    (short_node _ _ _ hk hel hx)).mp (short_hc j ah hxb hy)

/-- A search node with constant branches `b₁`, `b₂` does not play `a₀`. Variables
`(p, q, k)`. -/
def constForm (r : Bool) (ah b₁ b₂ a₀ : ℕ) : ArithmeticSemisentence 3 :=
  nodeAt (searchTag r) (hypCode ah) (4 * b₁) (#0 : ArithTerm 3) #2 (tNum (4 * b₂)) 🡒
    Semiformula.subst playsSemi ![#0, #1, tNum a₀] 🡒 ⊥

lemma rk_constForm (r : Bool) (ah b₁ b₂ a₀ : ℕ) : RankLE (constForm r ah b₁ b₂ a₀) 4 3 :=
  rk_imp ((rk_nodeAt _ _ _ _ _ _).mono (by decide) (by decide))
    (rk_imp (rk_playsA _) (rk_bot _ _))

lemma constForm_valid (r : Bool) (ah : ℕ) {b₁ b₂ a₀ : ℕ} (h1 : a₀ ≠ b₁) (h2 : a₀ ≠ b₂)
    (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 3 → V) :
    V ⊧/e (constForm r ah b₁ b₂ a₀) := by
  simp only [constForm, evalb_imp, eval_nodeAt, evalb_subst3, playsSemi_eval, evalb_bot,
    tNum_valb, valb_bvar]
  rintro ⟨r2, r1, x0, hdec⟩ hplays
  rw [cast_four_mul, cast_four_mul] at hdec
  rcases playsV_search_const (tagOf_searchTag r) hdec hplays with h | h
  · exact h1 (by exact_mod_cast h)
  · exact h2 (by exact_mod_cast h)

lemma instNum_constForm (r : Bool) (ah b₁ b₂ a₀ x y k : ℕ) :
    instNum (constForm r ah b₁ b₂ a₀) ![x, y, k] =
      (nodeAt (searchTag r) (hypCode ah) (4 * b₁) (bnum x) (bnum k) (bnum (4 * b₂)) 🡒
        playsSentCode x y a₀ 🡒 ⊥) := by
  simp only [constForm, instNum_imp, instNum_nodeAt, instNum_playsSemi, instNum_bot,
    numSub_bvar, numSub_tNum]
  rfl

theorem short_const (r : Bool) (ah : ℕ) {b₁ b₂ a₀ : ℕ} (h1 : a₀ ≠ b₁)
    (h2 : a₀ ≠ b₂) {k x y : ι → ℕ} (hk : LogBdd n k) (hy : LogBdd n y)
    (hx : ∀ i, x i = nodeCode (searchTag r) (hypCode ah) (4 * b₁) (k i) (4 * b₂)) :
    ShortI n fun i => playsSentCode (x i) (y i) a₀ 🡒 ⊥ := by
  have hel : LogBdd n fun _ : ι => 4 * b₂ := LogBdd.const _
  have hxb : LogBdd n x := (logBdd_nodeCode _ _ _ hk hel).mono fun i => (hx i).le
  have hv : PolyBdd n fun i => logSum ![x i, y i, k i] :=
    hxb.logSum_cons (hy.logSum_cons (hk.logSum_cons polyBdd_logSum_nil))
  have h0 := ShortI.inst ((rk_constForm r ah b₁ b₂ a₀).1.trans (by decide))
    ((rk_constForm r ah b₁ b₂ a₀).2.trans (by decide)) (constForm_valid r ah h1 h2) hv
  exact (h0.congr fun i => instNum_constForm r ah b₁ b₂ a₀ _ _ _).mp
    (short_node _ _ _ hk hel hx)

/-- A `𝗣𝗔`-search node whose `then` branch is the constant `b₁` and which plays `a₀ ≠ b₁` has a
budget that does not prove `⊥`. Variables `(p, q, k, el)`. -/
def efqForm (ah b₁ a₀ : ℕ) : ArithmeticSemisentence 4 :=
  nodeAt (searchTag false) (hypCode ah) (4 * b₁) (#0 : ArithTerm 4) #2 #3 🡒
    Semiformula.subst playsSemi ![#0, #1, tNum a₀] 🡒 ∼ boxAt false #2 (bnumAux (sentCode ⊥))

lemma rk_efqForm (ah b₁ a₀ : ℕ) : RankLE (efqForm ah b₁ a₀) 4 3 :=
  rk_imp ((rk_nodeAt _ _ _ _ _ _).mono (by decide) (by decide))
    (rk_imp (rk_playsA _) ((rk_neg (rk_boxAt _ _ _)).mono (by decide) (by decide)))

lemma efqForm_valid (ah : ℕ) {b₁ a₀ : ℕ} (h1 : a₀ ≠ b₁) (V : Type) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 4 → V) : V ⊧/e (efqForm ah b₁ a₀) := by
  simp only [efqForm, evalb_imp, evalb_neg, eval_nodeAt, evalb_subst3, playsSemi_eval,
    eval_boxAt, bnumAux_val, tNum_valb, Semiterm.val_bvar]
  rintro ⟨r2, r1, x0, hdec⟩ hplays hbot
  rw [cast_four_mul] at hdec
  have h := playsV_search_allbox (tagOf_searchTag false) hdec (fun x => boxCoreV_efq hbot)
    hplays
  exact h1 (by exact_mod_cast h)

lemma instNum_efqForm (ah b₁ a₀ x y k el : ℕ) :
    instNum (efqForm ah b₁ a₀) ![x, y, k, el] =
      (nodeAt (searchTag false) (hypCode ah) (4 * b₁) (bnum x) (bnum k) (bnum el) 🡒
        playsSentCode x y a₀ 🡒 ∼ boxPA k ⊥) := by
  simp only [efqForm, instNum_imp, instNum_neg, instNum_nodeAt, instNum_playsSemi,
    instNum_boxAt, numSub_bvar, numSub_tNum, numSub_bnumAux]
  rfl

theorem short_efq (ah : ℕ) {b₁ a₀ : ℕ} (h1 : a₀ ≠ b₁)
    {k el x y : ι → ℕ} (hk : LogBdd n k) (hel : LogBdd n el) (hy : LogBdd n y)
    (hx : ∀ i, x i = nodeCode (searchTag false) (hypCode ah) (4 * b₁) (k i) (el i)) :
    ShortI n fun i => playsSentCode (x i) (y i) a₀ 🡒 ∼ boxPA (k i) ⊥ := by
  have hxb : LogBdd n x := (logBdd_nodeCode _ _ _ hk hel).mono fun i => (hx i).le
  have hv : PolyBdd n fun i => logSum ![x i, y i, k i, el i] :=
    hxb.logSum_cons (hy.logSum_cons (hk.logSum_cons (hel.logSum_cons polyBdd_logSum_nil)))
  have h0 := ShortI.inst ((rk_efqForm ah b₁ a₀).1.trans (by decide))
    ((rk_efqForm ah b₁ a₀).2.trans (by decide)) (efqForm_valid ah h1) hv
  exact (h0.congr fun i => instNum_efqForm ah b₁ a₀ _ _ _ _).mp
    (short_node _ _ _ hk hel hx)

/-- A search node `p` whose `else` branch `el` is a search node with `then` branch the constant
`a`: no proof within budget of the first hypothesis and a proof within budget of the second give
`Plays(p, q, a)`. Variables `(p, q, k, k', el, el', hC, hD)`. -/
noncomputable def twoForm (r₁ r₂ j : Bool) (ahC ahD thC a : ℕ) : ArithmeticSemisentence 8 :=
  nodeAt (searchTag r₁) (hypK j ahC) thC (#0 : ArithTerm 8) #2 #4 🡒
    nodeAt (searchTag r₂) (hypK j ahD) (4 * a) (#4 : ArithTerm 8) #3 #5 🡒
    hcAt j ahC (tNum PLAYS_TAIL_CODE) #0 #1 #6 🡒
    hcAt j ahD (tNum PLAYS_TAIL_CODE) #0 #1 #7 🡒
    (boxAt r₁ #2 #6 🡒 ⊥) 🡒 boxAt r₂ #3 #7 🡒 Semiformula.subst playsSemi ![#0, #1, tNum a]

lemma rk_twoForm (r₁ r₂ j : Bool) (ahC ahD thC a : ℕ) :
    RankLE (twoForm r₁ r₂ j ahC ahD thC a) 3 4 :=
  rk_imp ((rk_nodeAt _ _ _ _ _ _).mono (by decide) (by decide))
    (rk_imp ((rk_nodeAt _ _ _ _ _ _).mono (by decide) (by decide))
      (rk_imp ((rk_hcAt _ _ _ _ _ _).mono (by decide) le_rfl)
        (rk_imp ((rk_hcAt _ _ _ _ _ _).mono (by decide) le_rfl)
          (rk_imp (rk_imp ((rk_boxAt _ _ _).mono (by decide) (by decide)) (rk_bot _ _))
            (rk_imp ((rk_boxAt _ _ _).mono (by decide) (by decide)) (rk_playsA _))))))

lemma twoForm_valid (r₁ r₂ j : Bool) {ahC ahD a : ℕ} (thC : ℕ) (hC : ahC < 3) (hD : ahD < 3)
    (ha : a < 3) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 8 → V) :
    V ⊧/e (twoForm r₁ r₂ j ahC ahD thC a) := by
  simp only [twoForm, evalb_imp, eval_nodeAt, eval_hcAt, evalb_subst3, evalb_bot,
    playsSemi_eval, eval_boxAt, tNum_valb, Semiterm.val_bvar]
  rintro ⟨r2, r1, x0, hdec⟩ ⟨s2, s1, y0, hdec'⟩ hhC hhD hnbx hbx
  rw [hhC] at hnbx
  rw [hhD] at hbx
  exact playsV_of_notBox_boxK j (tagOf_searchTag r₁) (tagOf_searchTag r₂) ahC ahD a hC hD ha
    hdec hdec' (cast_four_mul a) hnbx hbx

lemma instNum_twoForm (r₁ r₂ j : Bool) (ahC ahD thC a x y k k' el el' hC hD : ℕ) :
    instNum (twoForm r₁ r₂ j ahC ahD thC a) ![x, y, k, k', el, el', hC, hD] =
      (nodeAt (searchTag r₁) (hypK j ahC) thC (bnum x) (bnum k) (bnum el) 🡒
        nodeAt (searchTag r₂) (hypK j ahD) (4 * a) (bnum el) (bnum k') (bnum el') 🡒
        hcAt j ahC (bnum PLAYS_TAIL_CODE) (bnum x) (bnum y) (bnum hC) 🡒
        hcAt j ahD (bnum PLAYS_TAIL_CODE) (bnum x) (bnum y) (bnum hD) 🡒
        (boxAt r₁ (bnum k) (bnum hC) 🡒 ⊥) 🡒 boxAt r₂ (bnum k') (bnum hD) 🡒
        playsSentCode x y a) := by
  simp only [twoForm, instNum_imp, instNum_nodeAt, instNum_hcAt, instNum_boxAt,
    instNum_playsSemi, instNum_bot, numSub_bvar, numSub_tNum]
  rfl

/-- **Two-search specification at numerals.** -/
theorem short_two (r₁ r₂ j : Bool) {ahC ahD a : ℕ} (thC : ℕ)
    (hC : ahC < 3) (hD : ahD < 3) (ha : a < 3) {k k' el el' x y : ι → ℕ} (hk : LogBdd n k)
    (hk' : LogBdd n k') (hel' : LogBdd n el') (hy : LogBdd n y)
    (hx : ∀ i, x i = nodeCode (searchTag r₁) (hypK j ahC) thC (k i) (el i))
    (hel : ∀ i, el i = nodeCode (searchTag r₂) (hypK j ahD) (4 * a) (k' i) (el' i)) :
    ShortI n fun i =>
      (boxOf r₁ (k i) (hsent j ahC (x i) (y i)) 🡒 ⊥) 🡒
        boxOf r₂ (k' i) (hsent j ahD (x i) (y i)) 🡒 playsSentCode (x i) (y i) a := by
  have helb : LogBdd n el := (logBdd_nodeCode _ _ _ hk' hel').mono fun i => (hel i).le
  have hxb : LogBdd n x := (logBdd_nodeCode _ _ _ hk helb).mono fun i => (hx i).le
  have hhC : LogBdd n fun i => sentCode (hsent j ahC (x i) (y i)) :=
    logBdd_sentCode (small_hsent j ahC hxb hy)
  have hhD : LogBdd n fun i => sentCode (hsent j ahD (x i) (y i)) :=
    logBdd_sentCode (small_hsent j ahD hxb hy)
  have hv : PolyBdd n fun i => logSum ![x i, y i, k i, k' i, el i, el' i,
      sentCode (hsent j ahC (x i) (y i)), sentCode (hsent j ahD (x i) (y i))] :=
    hxb.logSum_cons (hy.logSum_cons (hk.logSum_cons (hk'.logSum_cons (helb.logSum_cons
      (hel'.logSum_cons (hhC.logSum_cons (hhD.logSum_cons polyBdd_logSum_nil)))))))
  have h0 := ShortI.inst ((rk_twoForm r₁ r₂ j ahC ahD thC a).1.trans (by decide))
    ((rk_twoForm r₁ r₂ j ahC ahD thC a).2.trans (by decide))
    (twoForm_valid r₁ r₂ j thC hC hD ha) hv
  exact ((((h0.congr fun i => instNum_twoForm r₁ r₂ j ahC ahD thC a _ _ _ _ _ _ _ _).mp
    (short_node _ _ _ hk helb hx)).mp (short_node _ _ _ hk' hel' hel)).mp
    (short_hc j ahC hxb hy)).mp (short_hc j ahD hxb hy)

lemma instNum_and {m : ℕ} (φ ψ : ArithmeticSemisentence m) (v : Fin m → ℕ) :
    instNum (φ ⋏ ψ) v = instNum φ v ⋏ instNum ψ v := by
  simp [instNum, Semiformula.subst]

/-- `Plays(#0, #1, a)` and `Plays(#1, #0, a)`. -/
def plA (a : ℕ) : ArithmeticSemisentence 2 := Semiformula.subst playsSemi ![#0, #1, tNum a]
def plB (a : ℕ) : ArithmeticSemisentence 2 := Semiformula.subst playsSemi ![#1, #0, tNum a]

lemma instNum_plA (a x y : ℕ) : instNum (plA a) ![x, y] = playsSentCode x y a := by
  simp only [plA, instNum_playsSemi, numSub_bvar, numSub_tNum]
  rfl

lemma instNum_plB (a x y : ℕ) : instNum (plB a) ![x, y] = playsSentCode y x a := by
  simp only [plB, instNum_playsSemi, numSub_bvar, numSub_tNum]
  rfl

/-- The outcome `(a, a)` implies each player's move and follows from both, in polylogarithmic
length. -/
theorem short_conj (a : ℕ) {x y : ι → ℕ} (hx : LogBdd n x) (hy : LogBdd n y) :
    (ShortI n fun i => (playsSentCode (x i) (y i) a ⋏ playsSentCode (y i) (x i) a) 🡒
      playsSentCode (x i) (y i) a) ∧
    (ShortI n fun i => (playsSentCode (x i) (y i) a ⋏ playsSentCode (y i) (x i) a) 🡒
      playsSentCode (y i) (x i) a) ∧
    (ShortI n fun i => playsSentCode (x i) (y i) a 🡒 playsSentCode (y i) (x i) a 🡒
      (playsSentCode (x i) (y i) a ⋏ playsSentCode (y i) (x i) a)) := by
  have hv : PolyBdd n fun i => logSum ![x i, y i] :=
    hx.logSum_cons (hy.logSum_cons polyBdd_logSum_nil)
  have rA : RankLE (plA a) 4 4 := (rk_playsA _).mono (by decide) le_rfl
  have rB : RankLE (plB a) 4 4 := (rk_playsA _).mono (by decide) le_rfl
  have rX : RankLE (plA a ⋏ plB a) 4 4 := rk_and rA rB
  have r1 : RankLE ((plA a ⋏ plB a) 🡒 plA a) 4 4 := rk_imp rX rA
  have r2 : RankLE ((plA a ⋏ plB a) 🡒 plB a) 4 4 := rk_imp rX rB
  have r3 : RankLE (plA a 🡒 plB a 🡒 (plA a ⋏ plB a)) 4 4 := rk_imp rA (rk_imp rB rX)
  refine ⟨?_, ?_, ?_⟩
  · exact (ShortI.inst (r1.1.trans (by decide)) (r1.2.trans (by decide))
      (fun V _ _ e => by simp only [evalb_imp, evalb_and]; exact fun h => h.1) hv).congr
      fun i => by rw [instNum_imp, instNum_and, instNum_plA, instNum_plB]
  · exact (ShortI.inst (r2.1.trans (by decide)) (r2.2.trans (by decide))
      (fun V _ _ e => by simp only [evalb_imp, evalb_and]; exact fun h => h.2) hv).congr
      fun i => by rw [instNum_imp, instNum_and, instNum_plA, instNum_plB]
  · exact (ShortI.inst (r3.1.trans (by decide)) (r3.2.trans (by decide))
      (fun V _ _ e => by simp only [evalb_imp, evalb_and]; exact fun h1 h2 => ⟨h1, h2⟩)
      hv).congr
      fun i => by rw [instNum_imp, instNum_imp, instNum_and, instNum_plA, instNum_plB]

end Specs

/-! ### 7. The agents -/

section Agents

lemma code_dupocPA (k : ℕ) :
    encodeProg3 (dupocPA k) = nodeCode (searchTag false) (hypCode 0) (4 * 0) k (4 * 1) := rfl

lemma code_eupodPA (k : ℕ) :
    encodeProg3 (eupodPA k) = nodeCode (searchTag false) (hypCode 1) (4 * 1) k (4 * 2) := rfl

lemma code_naiveCDEPA (k : ℕ) :
    encodeProg3 (naiveCDEPA k) =
      nodeCode (searchTag false) (hypCode 0) (4 * 0) k (encodeProg3 (eupodPA k)) := rfl

lemma code_stratifiedCDEPA (k : ℕ) :
    encodeProg3 (stratifiedCDEPA k) =
      nodeCode (searchTag true) (hypCode 0) (4 * 0) k (encodeProg3 (eupodPA k)) := rfl

lemma code_outcomeCDEPA (k : ℕ) :
    encodeProg3 (outcomeCDEPA k) = nodeCode (searchTag true) (hypK true 0) (4 * 0) k
      (nodeCode (searchTag false) (hypK true 1) (4 * 1) k (4 * 2)) := rfl

lemma logBdd_of_log2_le {f : ℕ → ℕ} (h : ∃ C D, ∀ k, Nat.log2 (f k) ≤ C + D * Nat.log2 k) :
    LogBdd Nat.log2 f := by
  obtain ⟨C, D, h⟩ := h
  exact ((PolyBdd.const C).add ((PolyBdd.const D).mul PolyBdd.scale)).mono h

lemma logBdd_dupocPA : LogBdd Nat.log2 fun k => encodeProg3 (dupocPA k) :=
  logBdd_of_log2_le log2_encodeProg3_dupoc

lemma logBdd_eupodPA : LogBdd Nat.log2 fun k => encodeProg3 (eupodPA k) :=
  logBdd_of_log2_le log2_encodeProg3_eupod

lemma logBdd_naiveCDEPA : LogBdd Nat.log2 fun k => encodeProg3 (naiveCDEPA k) :=
  logBdd_of_log2_le log2_encodeProg3_naiveCDE

lemma logBdd_stratifiedCDEPA : LogBdd Nat.log2 fun k => encodeProg3 (stratifiedCDEPA k) :=
  logBdd_of_log2_le log2_encodeProg3_stratifiedCDE

lemma logBdd_outcomeCDEPA : LogBdd Nat.log2 fun k => encodeProg3 (outcomeCDEPA k) :=
  (logBdd_nodeCode _ _ _ logBdd_id (logBdd_nodeCode (searchTag false) (hypK true 1) (4 * 1)
    logBdd_id (LogBdd.const (4 * 2)))).mono fun k => (code_outcomeCDEPA k).le

/-- The family `k ↦ playsSent (P k) (Q k) a` of sentences of polylogarithmic size. -/
def playsFam (P Q : ℕ → Prog3) (a : Action3)
    (hP : LogBdd Nat.log2 fun k => encodeProg3 (P k))
    (hQ : LogBdd Nat.log2 fun k => encodeProg3 (Q k)) : rankLang.logFam.Sent :=
  ⟨fun k => ⟨playsSent (P k) (Q k) a, (bpRank_playsSent _ _ _).trans (by decide)⟩, by
    show PolyBdd Nat.log2 _
    exact small_playsCode hP hQ (encodeAction3 a)⟩

/-- The family `k ↦ playsSent (P k) (Q k) a ⋏ playsSent (Q k) (P k) a`: the outcome of the match
of `P k` and `Q k` is `(a, a)`. -/
def outcomeFam (P Q : ℕ → Prog3) (a : Action3)
    (hP : LogBdd Nat.log2 fun k => encodeProg3 (P k))
    (hQ : LogBdd Nat.log2 fun k => encodeProg3 (Q k)) : rankLang.logFam.Sent :=
  ⟨fun k => ⟨playsSent (P k) (Q k) a ⋏ playsSent (Q k) (P k) a, by
      rw [bpRank_and]
      exact max_le ((bpRank_playsSent _ _ _).trans (by decide))
        ((bpRank_playsSent _ _ _).trans (by decide))⟩, by
    show PolyBdd Nat.log2 _
    exact small_hsent true (encodeAction3 a) hP hQ⟩

/-- **Critch–Dennis–Russell Open Problem 10 over `𝗣𝗔`.** For all large `k`, the stratified
`CDEBot(k)` (an `𝗜𝚺₁` search for the opponent's cooperation, then a `𝗣𝗔` search for its
defection) cooperates with `DUPOC(k)` and with itself, defects with `EUPOD(k)`, and is
unexploitable. -/
theorem stratifiedCDEPA_solves_open_problem_10 (hnec : InnerNecHyp) :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (stratifiedCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (stratifiedCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (stratifiedCDEPA k) (stratifiedCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (stratifiedCDEPA k) opp = .C → runProg3 opp (stratifiedCDEPA k) = .C) ∧
        (runProg3 (stratifiedCDEPA k) opp = .D → runProg3 opp (stratifiedCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (stratifiedCDEPA k) opp)
          (runProg3 opp (stratifiedCDEPA k))).1) := by
  have hk : LogBdd Nat.log2 fun k : ℕ => k := logBdd_id
  have hc : ∀ c : ℕ, LogBdd Nat.log2 fun _ : ℕ => c := fun c => LogBdd.const c
  let P := boxPair hnec
  let A := playsFam stratifiedCDEPA dupocPA .C logBdd_stratifiedCDEPA logBdd_dupocPA
  let B := playsFam dupocPA stratifiedCDEPA .C logBdd_dupocPA logBdd_stratifiedCDEPA
  let Cf := playsFam eupodPA stratifiedCDEPA .C logBdd_eupodPA logBdd_stratifiedCDEPA
  let Dc := playsFam stratifiedCDEPA eupodPA .D logBdd_stratifiedCDEPA logBdd_eupodPA
  let De := playsFam eupodPA stratifiedCDEPA .D logBdd_eupodPA logBdd_stratifiedCDEPA
  let Cs := playsFam stratifiedCDEPA stratifiedCDEPA .C logBdd_stratifiedCDEPA
    logBdd_stratifiedCDEPA
  have hcde₁ : P.H₀.Thm (rankLang.logFam.imp (P.S₀.box _ logBdd_id B) A) :=
    thm_of_shortI true (short_spec true false (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (el := fun k => encodeProg3 (eupodPA k))
      (x := fun k => encodeProg3 (stratifiedCDEPA k)) (y := fun k => encodeProg3 (dupocPA k))
      hk logBdd_eupodPA logBdd_dupocPA code_stratifiedCDEPA)
  have hdup₁ : P.H₀.Thm (rankLang.logFam.imp (P.S.box _ logBdd_id A) B) :=
    thm_of_shortI true (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 1)
      (x := fun k => encodeProg3 (dupocPA k)) (y := fun k => encodeProg3 (stratifiedCDEPA k))
      hk (hc _) logBdd_stratifiedCDEPA code_dupocPA)
  have hnotC₂ : P.H₀.Thm (rankLang.logFam.neg Cf) :=
    thm_of_shortI true (short_const false 1 (b₁ := 1) (b₂ := 2) (a₀ := 0) (by decide)
      (by decide) (k := fun k => k) (x := fun k => encodeProg3 (eupodPA k))
      (y := fun k => encodeProg3 (stratifiedCDEPA k)) hk logBdd_stratifiedCDEPA code_eupodPA)
  have hcde₂ : P.H.Thm (rankLang.logFam.imp (rankLang.logFam.neg (P.S₀.box _ logBdd_id Cf))
      (rankLang.logFam.imp (P.S.box _ logBdd_id De) Dc)) :=
    thm_of_shortI false (short_two true false false (ahC := 0) (ahD := 1) (a := 1) (4 * 0)
      (by decide) (by decide) (by decide) (k := fun k => k) (k' := fun k => k)
      (el := fun k => encodeProg3 (eupodPA k)) (el' := fun _ => 4 * 2)
      (x := fun k => encodeProg3 (stratifiedCDEPA k)) (y := fun k => encodeProg3 (eupodPA k))
      hk hk (hc _) logBdd_eupodPA code_stratifiedCDEPA code_eupodPA)
  have heup₂ : P.H.Thm (rankLang.logFam.imp (P.S.box _ logBdd_id Dc) De) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 2)
      (x := fun k => encodeProg3 (eupodPA k)) (y := fun k => encodeProg3 (stratifiedCDEPA k))
      hk (hc _) logBdd_stratifiedCDEPA code_eupodPA)
  have hself₃ : P.H₀.Thm (rankLang.logFam.imp (P.S₀.box _ logBdd_id Cs) Cs) :=
    thm_of_shortI true (short_spec true false (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (el := fun k => encodeProg3 (eupodPA k))
      (x := fun k => encodeProg3 (stratifiedCDEPA k))
      (y := fun k => encodeProg3 (stratifiedCDEPA k))
      hk logBdd_eupodPA logBdd_stratifiedCDEPA code_stratifiedCDEPA)
  obtain ⟨k_hat, h⟩ := P.stratified_cde (boxSystem_consistent hnec true) A B hcde₁ hdup₁
    Cf Dc De hnotC₂ hcde₂ heup₂ Cs hself₃
  refine ⟨k_hat, fun k hk => ?_⟩
  obtain ⟨⟨hB, hA⟩, ⟨hC, hDe, hDc⟩, hCs⟩ := h k hk
  have hB' : proofSearchISigma1 k (playsSent (dupocPA k) (stratifiedCDEPA k) .C) = true := hB
  have hA' : proofSearchPA k (playsSent (stratifiedCDEPA k) (dupocPA k) .C) = true := hA
  have hC' : proofSearchISigma1 k (playsSent (eupodPA k) (stratifiedCDEPA k) .C) = false :=
    Bool.eq_false_iff.mpr hC
  have hDe' : proofSearchPA k (playsSent (eupodPA k) (stratifiedCDEPA k) .D) = true := hDe
  have hDc' : proofSearchPA k (playsSent (stratifiedCDEPA k) (eupodPA k) .D) = true := hDc
  have hCs' : proofSearchISigma1 k (playsSent (stratifiedCDEPA k) (stratifiedCDEPA k) .C) =
      true := hCs
  refine ⟨?_, ?_, ?_, stratifiedCDEPA_unexploitable k⟩
  · simp only [outcomePA, runProg3_stratifiedCDEPA, runProg3_dupocPA, hB', hA', ↓reduceIte]
  · simp only [outcomePA, runProg3_stratifiedCDEPA, runProg3_eupodPA, hC', hDe', hDc',
      Bool.false_eq_true, ↓reduceIte]
  · simp only [outcomePA, runProg3_stratifiedCDEPA, hCs', ↓reduceIte]

/-- **Open Problem 10 for the outcome-searching `CDEBot`.** For all large `k`, the `CDEBot(k)`
that searches `𝗜𝚺₁` for a proof of the outcome `(C, C)` and then `𝗣𝗔` for a proof of the outcome
`(D, D)` cooperates with `DUPOC(k)` and with itself, defects with `EUPOD(k)`, and is
unexploitable. -/
theorem outcomeCDEPA_solves_open_problem_10 (hnec : InnerNecHyp) :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (outcomeCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (outcomeCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (outcomeCDEPA k) (outcomeCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (outcomeCDEPA k) opp = .C → runProg3 opp (outcomeCDEPA k) = .C) ∧
        (runProg3 (outcomeCDEPA k) opp = .D → runProg3 opp (outcomeCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (outcomeCDEPA k) opp)
          (runProg3 opp (outcomeCDEPA k))).1) := by
  have hk : LogBdd Nat.log2 fun k : ℕ => k := logBdd_id
  have hc : ∀ c : ℕ, LogBdd Nat.log2 fun _ : ℕ => c := fun c => LogBdd.const c
  have hO := logBdd_outcomeCDEPA
  let O : ℕ → ℕ := fun k => encodeProg3 (outcomeCDEPA k)
  let Du : ℕ → ℕ := fun k => encodeProg3 (dupocPA k)
  let Eu : ℕ → ℕ := fun k => encodeProg3 (eupodPA k)
  let P := boxPair hnec
  let A := playsFam outcomeCDEPA dupocPA .C hO logBdd_dupocPA
  let B := playsFam dupocPA outcomeCDEPA .C logBdd_dupocPA hO
  let X := outcomeFam outcomeCDEPA dupocPA .C hO logBdd_dupocPA
  let Cf := playsFam eupodPA outcomeCDEPA .C logBdd_eupodPA hO
  let Dc := playsFam outcomeCDEPA eupodPA .D hO logBdd_eupodPA
  let De := playsFam eupodPA outcomeCDEPA .D logBdd_eupodPA hO
  let XC := outcomeFam outcomeCDEPA eupodPA .C hO logBdd_eupodPA
  let XD := outcomeFam outcomeCDEPA eupodPA .D hO logBdd_eupodPA
  let As := playsFam outcomeCDEPA outcomeCDEPA .C hO hO
  let Xs := outcomeFam outcomeCDEPA outcomeCDEPA .C hO hO
  have hel : LogBdd Nat.log2 fun k : ℕ =>
      nodeCode (searchTag false) (hypK true 1) (4 * 1) k (4 * 2) :=
    logBdd_nodeCode _ _ _ hk (hc _)
  -- Against `DUPOC(k)`.
  have hXA₁ : P.H₀.Thm (rankLang.logFam.imp X A) :=
    thm_of_shortI true (short_conj 0 (x := O) (y := Du) hO logBdd_dupocPA).1
  have hAX₁ : P.H₀.Thm (rankLang.logFam.imp A (rankLang.logFam.imp B X)) :=
    thm_of_shortI true (short_conj 0 (x := O) (y := Du) hO logBdd_dupocPA).2.2
  have hcde₁ : P.H₀.Thm (rankLang.logFam.imp (P.S₀.box _ logBdd_id X) A) :=
    thm_of_shortI true (short_spec true true (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (x := O) (y := Du) hk hel logBdd_dupocPA code_outcomeCDEPA)
  have hdup₁ : P.H₀.Thm (rankLang.logFam.imp (P.S.box _ logBdd_id A) B) :=
    thm_of_shortI true (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 1) (x := Du) (y := O) hk (hc _) hO code_dupocPA)
  -- Against `EUPOD(k)`.
  have hnotCf : P.H₀.Thm (rankLang.logFam.neg Cf) :=
    thm_of_shortI true (short_const false 1 (b₁ := 1) (b₂ := 2) (a₀ := 0) (by decide)
      (by decide) (k := fun k => k) (x := Eu) (y := O) hk hO code_eupodPA)
  have hXCf : P.H₀.Thm (rankLang.logFam.imp XC Cf) :=
    thm_of_shortI true (short_conj 0 (x := O) (y := Eu) hO logBdd_eupodPA).2.1
  have hnotC₂ : P.H₀.Thm (rankLang.logFam.neg XC) := P.H₀.comp hXCf hnotCf
  have hXD₂ : P.H.Thm (rankLang.logFam.imp XD Dc) :=
    thm_of_shortI false (short_conj 1 (x := O) (y := Eu) hO logBdd_eupodPA).1
  have hDX₂ : P.H.Thm (rankLang.logFam.imp Dc (rankLang.logFam.imp De XD)) :=
    thm_of_shortI false (short_conj 1 (x := O) (y := Eu) hO logBdd_eupodPA).2.2
  have hcde₂ : P.H.Thm (rankLang.logFam.imp (rankLang.logFam.neg (P.S₀.box _ logBdd_id XC))
      (rankLang.logFam.imp (P.S.box _ logBdd_id XD) Dc)) :=
    thm_of_shortI false (short_two true false true (ahC := 0) (ahD := 1) (a := 1) (4 * 0)
      (by decide) (by decide) (by decide) (k := fun k => k) (k' := fun k => k)
      (el' := fun _ => 4 * 2) (x := O) (y := Eu)
      hk hk (hc _) logBdd_eupodPA code_outcomeCDEPA (fun _ => rfl))
  have heup₂ : P.H.Thm (rankLang.logFam.imp (P.S.box _ logBdd_id Dc) De) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 2) (x := Eu) (y := O) hk (hc _) hO code_eupodPA)
  -- Against itself.
  have hspec₃ : P.H₀.Thm (rankLang.logFam.imp (P.S₀.box _ logBdd_id Xs) As) :=
    thm_of_shortI true (short_spec true true (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (x := O) (y := O) hk hel hO code_outcomeCDEPA)
  have hAX₃ : P.H₀.Thm (rankLang.logFam.imp As (rankLang.logFam.imp As Xs)) :=
    thm_of_shortI true (short_conj 0 (x := O) (y := O) hO hO).2.2
  have hself₃ : P.H₀.Thm (rankLang.logFam.imp (P.S₀.box _ logBdd_id Xs) Xs) :=
    P.H₀.mp_under (P.H₀.comp hspec₃ hAX₃) hspec₃
  obtain ⟨k_hat, h⟩ := P.outcome_cde (boxSystem_consistent hnec true) A B X hXA₁ hAX₁ hcde₁
    hdup₁ XC XD Dc De hnotC₂ hXD₂ hDX₂ hcde₂ heup₂ Xs hself₃
  refine ⟨k_hat, fun k hk => ?_⟩
  obtain ⟨⟨hX, hA⟩, ⟨hC, hXD, hDc⟩, hXs⟩ := h k hk
  have hX' : proofSearchISigma1 k
      (playsSent (outcomeCDEPA k) (dupocPA k) .C ⋏ playsSent (dupocPA k) (outcomeCDEPA k) .C) =
      true := hX
  have hA' : proofSearchPA k (playsSent (outcomeCDEPA k) (dupocPA k) .C) = true := hA
  have hC' : proofSearchISigma1 k
      (playsSent (outcomeCDEPA k) (eupodPA k) .C ⋏ playsSent (eupodPA k) (outcomeCDEPA k) .C) =
      false := Bool.eq_false_iff.mpr hC
  have hXD' : proofSearchPA k
      (playsSent (outcomeCDEPA k) (eupodPA k) .D ⋏ playsSent (eupodPA k) (outcomeCDEPA k) .D) =
      true := hXD
  have hDc' : proofSearchPA k (playsSent (outcomeCDEPA k) (eupodPA k) .D) = true := hDc
  have hXs' : proofSearchISigma1 k
      (playsSent (outcomeCDEPA k) (outcomeCDEPA k) .C ⋏
        playsSent (outcomeCDEPA k) (outcomeCDEPA k) .C) = true := hXs
  refine ⟨?_, ?_, ?_, outcomeCDEPA_unexploitable k⟩
  · simp only [outcomePA, runProg3_outcomeCDEPA, runProg3_dupocPA, hX', hA', ↓reduceIte]
  · simp only [outcomePA, runProg3_outcomeCDEPA, runProg3_eupodPA, hC', hXD', hDc',
      Bool.false_eq_true, ↓reduceIte]
  · simp only [outcomePA, runProg3_outcomeCDEPA, hXs', ↓reduceIte]

/-- `DUPOC(k)` cooperates with itself for all large `k`. -/
theorem dupocPA_self_cooperates (hnec : InnerNecHyp) :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (dupocPA k) (dupocPA k) = (.C, .C) := by
  let S := boxSystem hnec false
  let A := playsFam dupocPA dupocPA .C logBdd_dupocPA logBdd_dupocPA
  have h : (S.hilbert Filter.atTop Nat.log2).Thm
      (rankLang.logFam.imp (S.box _ logBdd_id A) A) :=
    thm_of_shortI false (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 1)
      (x := fun k => encodeProg3 (dupocPA k)) (y := fun k => encodeProg3 (dupocPA k))
      logBdd_id (LogBdd.const _) logBdd_dupocPA code_dupocPA)
  obtain ⟨k_hat, hk⟩ := Filter.eventually_atTop.mp (S.lob_self A h)
  refine ⟨k_hat, fun k hkk => ?_⟩
  have hA : proofSearchPA k (playsSent (dupocPA k) (dupocPA k) .C) = true := hk k hkk
  simp only [outcomePA, runProg3_dupocPA, hA, ↓reduceIte]

/-- `EUPOD(k)` defects against itself for all large `k`. -/
theorem eupodPA_self_defects (hnec : InnerNecHyp) :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (eupodPA k) (eupodPA k) = (.D, .D) := by
  let S := boxSystem hnec false
  let A := playsFam eupodPA eupodPA .D logBdd_eupodPA logBdd_eupodPA
  have h : (S.hilbert Filter.atTop Nat.log2).Thm
      (rankLang.logFam.imp (S.box _ logBdd_id A) A) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 2)
      (x := fun k => encodeProg3 (eupodPA k)) (y := fun k => encodeProg3 (eupodPA k))
      logBdd_id (LogBdd.const _) logBdd_eupodPA code_eupodPA)
  obtain ⟨k_hat, hk⟩ := Filter.eventually_atTop.mp (S.lob_self A h)
  refine ⟨k_hat, fun k hkk => ?_⟩
  have hA : proofSearchPA k (playsSent (eupodPA k) (eupodPA k) .D) = true := hk k hkk
  simp only [outcomePA, runProg3_eupodPA, hA, ↓reduceIte]

lemma code_cupodPA (k : ℕ) :
    encodeProg3 (cupodPA k) = nodeCode (searchTag false) (hypCode 1) (4 * 1) k (4 * 0) := rfl

lemma logBdd_cupodPA : LogBdd Nat.log2 fun k => encodeProg3 (cupodPA k) :=
  (logBdd_nodeCode _ _ _ logBdd_id (LogBdd.const _)).mono fun k => (code_cupodPA k).le

/-- **Critch–Dennis–Russell Theorem 3.4 over `𝗣𝗔` (`cupodPA_self_defects`).** Two `CUPOD(k)`
agents mutually defect `(D, D)` for all large `k`. -/
theorem cupodPA_self_defects (hnec : InnerNecHyp) :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (cupodPA k) (cupodPA k) = (.D, .D) := by
  let S := boxSystem hnec false
  let A := playsFam cupodPA cupodPA .D logBdd_cupodPA logBdd_cupodPA
  have h : (S.hilbert Filter.atTop Nat.log2).Thm
      (rankLang.logFam.imp (S.box _ logBdd_id A) A) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := fun k => k) (el := fun _ => 4 * 0)
      (x := fun k => encodeProg3 (cupodPA k)) (y := fun k => encodeProg3 (cupodPA k))
      logBdd_id (LogBdd.const _) logBdd_cupodPA code_cupodPA)
  obtain ⟨k_hat, hk⟩ := Filter.eventually_atTop.mp (S.lob_self A h)
  refine ⟨k_hat, fun k hkk => ?_⟩
  have hA : proofSearchPA k (playsSent (cupodPA k) (cupodPA k) .D) = true := hk k hkk
  simp only [outcomePA, runProg3_cupodPA, hA, ↓reduceIte]

/-- **The equal-budget single-theory `CDEBot` consistency reduction.** If `EUPOD(k)` defects
against `naiveCDEPA k`, then `𝗣𝗔` proves `∼ boxPA k ⊥` in length `k` plus a polylogarithmic
term. -/
theorem naiveCDEPA_con_of_eupodD :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      runProg3 (eupodPA k) (naiveCDEPA k) = .D →
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = true := by
  obtain ⟨g, hg, h⟩ := short_efq 0 (b₁ := 0) (a₀ := 1) (by decide) (n := Nat.log2)
    (k := fun k => k) (el := fun k => encodeProg3 (eupodPA k))
    (x := fun k => encodeProg3 (naiveCDEPA k)) (y := fun k => encodeProg3 (eupodPA k))
    logBdd_id logBdd_eupodPA logBdd_eupodPA code_naiveCDEPA
  refine ⟨fun k => g k + 1, hg.add (PolyBdd.const 1), fun k hD => ?_⟩
  rw [runProg3_eupodPA] at hD
  have hfound : proofSearchPA k (playsSent (naiveCDEPA k) (eupodPA k) .D) = true := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hD
    exact absurd hD (by decide)
  exact proofSearchPA_mono (by show g k + k + 1 ≤ k + (g k + 1); omega)
    (proofSearchPA_mp (proofSearchISigma1_sound_pa (h k)) hfound)

/-- **Pudlák's Polynomial Bounded-Consistency Property for `𝗣𝗔` (Pudlák 1986, Theorem 5.5):**
`𝗣𝗔` proves its own bounded consistency `∼ boxPA m ⊥` in proof length polynomial in `m`. -/
def PudlakConPA : Prop :=
  ∃ c d : ℕ, ∀ m : ℕ, proofSearchPA (c * (m + 1) ^ d) (∼ boxPA m ⊥) = true

/-- Package `boxSystem hnec false` (`𝗣𝗔`) as a `PudlakSizedSystem rankLang` under `PudlakConPA`. -/
noncomputable def pudlakBoxSystem (hnec : InnerNecHyp) (hPudlak : PudlakConPA) :
    PudlakSizedSystem rankLang where
  toSizedSystem := boxSystem hnec false
  con_poly := by
    obtain ⟨c, d, h⟩ := hPudlak
    have hm_log : LogBdd (fun m : ℕ => m) (fun m => m) := PolyBdd.scale.logBdd
    have hbx : PolyBdd (fun m : ℕ => m) fun m => sentTokLen (boxPA m ⊥) :=
      small_boxOf false (a := fun m => m) (σ := fun _ => ⊥) hm_log (PolyBdd.const _)
    obtain ⟨C, D, hC⟩ : PolyBdd (fun m : ℕ => m) fun m =>
        C_ax_quad * (sentTokLen (boxPA m ⊥) + 1) ^ 2 + c * (m + 1) ^ d + 1 :=
      ((hbx.poly C_ax_quad 2).add (PolyBdd.scale.poly c d)).add (PolyBdd.const 1)
    exact ⟨C, D, fun m => proofSearchPA_mono (hC m)
      (proofSearchPA_mp (proofSearchPA_neg_to_imp_bot_quad _) (h m))⟩

lemma code_stagNode (x : ℕ × ℕ) :
    encodeProg3 (staggeredCDEPA (fun _ => x.2) x.1) =
      nodeCode (searchTag false) (hypCode 0) (4 * 0) x.2 (encodeProg3 (eupodPA x.1)) := rfl

lemma code_stagOutNode (x : ℕ × ℕ) :
    encodeProg3 (staggeredOutcomeCDEPA (fun _ => x.2) x.1) =
      nodeCode (searchTag false) (hypK true 0) (4 * 0) x.2
        (nodeCode (searchTag false) (hypK true 1) (4 * 1) x.1 (4 * 2)) := rfl

/-- `(k, b)`-indexed family `playsSent (P x) (Q x) a` of size polynomial in `pairLogScale x`. -/
def playsPairFam (P Q : ℕ × ℕ → Prog3) (a : Action3)
    (hP : LogBdd pairLogScale fun x => encodeProg3 (P x))
    (hQ : LogBdd pairLogScale fun x => encodeProg3 (Q x)) : rankLang.pairFam.Sent :=
  ⟨fun x => ⟨playsSent (P x) (Q x) a, (bpRank_playsSent _ _ _).trans (by decide)⟩, by
    show PolyBdd pairLogScale _
    exact small_playsCode hP hQ (encodeAction3 a)⟩

/-- `(k, b)`-indexed joint-outcome family `playsSent (P x) (Q x) a ⋏ playsSent (Q x) (P x) a`. -/
def outcomePairFam (P Q : ℕ × ℕ → Prog3) (a : Action3)
    (hP : LogBdd pairLogScale fun x => encodeProg3 (P x))
    (hQ : LogBdd pairLogScale fun x => encodeProg3 (Q x)) : rankLang.pairFam.Sent :=
  ⟨fun x => ⟨playsSent (P x) (Q x) a ⋏ playsSent (Q x) (P x) a, by
      rw [bpRank_and]
      exact max_le ((bpRank_playsSent _ _ _).trans (by decide))
        ((bpRank_playsSent _ _ _).trans (by decide))⟩, by
    show PolyBdd pairLogScale _
    exact small_hsent true (encodeAction3 a) hP hQ⟩

/-- **Single-Theory Open Problem 10 over `𝗣𝗔` (`staggeredCDEPA_solves_open_problem_10`).**
Under `InnerNecHyp` and `PudlakConPA`, there exist a uniform primitive-recursive polylogarithmic
monomial schedule `b1 : ℕ → ℕ` (`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence
`PolyBdd Nat.log2 b1`) and `k_hat : ℕ` such that for all `k ≥ k_hat`, the pure single-checker
`staggeredCDEPA b1 k` reaches `(C, C)` with `dupocPA k`, `(D, D)` with `eupodPA k`, and `(C, C)`
with itself, and is unexploitable against every `opp : Prog3`. -/
theorem staggeredCDEPA_solves_open_problem_10 (hnec : InnerNecHyp) (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        outcomePA (staggeredCDEPA b1 k) (dupocPA k) = (.C, .C) ∧
        outcomePA (staggeredCDEPA b1 k) (eupodPA k) = (.D, .D) ∧
        outcomePA (staggeredCDEPA b1 k) (staggeredCDEPA b1 k) = (.C, .C) ∧
        (∀ opp : Prog3,
          (runProg3 (staggeredCDEPA b1 k) opp = .C →
            runProg3 opp (staggeredCDEPA b1 k) = .C) ∧
          (runProg3 (staggeredCDEPA b1 k) opp = .D →
            runProg3 opp (staggeredCDEPA b1 k) = .D) ∧
          0 ≤ (epdPayoff (runProg3 (staggeredCDEPA b1 k) opp)
            (runProg3 opp (staggeredCDEPA b1 k))).1) := by
  let Stag : ℕ × ℕ → Prog3 := fun x => staggeredCDEPA (fun _ => x.2) x.1
  let Dup : ℕ × ℕ → Prog3 := fun x => dupocPA x.1
  let Eup : ℕ × ℕ → Prog3 := fun x => eupodPA x.1
  have hk : LogBdd pairLogScale Prod.fst :=
    PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_right _ _
  have hb : LogBdd pairLogScale Prod.snd :=
    PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _
  have hc : ∀ c : ℕ, LogBdd pairLogScale fun _ : ℕ × ℕ => c := fun c => LogBdd.const c
  have hDup : LogBdd pairLogScale fun x => encodeProg3 (Dup x) :=
    logBdd_dupocPA.comap Prod.fst fun _ => Nat.le_add_right _ _
  have hEup : LogBdd pairLogScale fun x => encodeProg3 (Eup x) :=
    logBdd_eupodPA.comap Prod.fst fun _ => Nat.le_add_right _ _
  have hStag : LogBdd pairLogScale fun x => encodeProg3 (Stag x) :=
    (logBdd_nodeCode _ _ _ hb hEup).mono fun x => (code_stagNode x).le
  let P := pudlakBoxSystem hnec hPudlak
  let H₂ := P.hilbert (Filter.comap Prod.fst Filter.atTop) pairLogScale
  let A := playsPairFam Stag Dup .C hStag hDup
  let B := playsPairFam Dup Stag .C hDup hStag
  let Cf := playsPairFam Eup Stag .C hEup hStag
  let Dc := playsPairFam Stag Eup .D hStag hEup
  let De := playsPairFam Eup Stag .D hEup hStag
  let Cs := playsPairFam Stag Stag .C hStag hStag
  have hcde₁ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.snd hb B) A) :=
    thm_of_shortI false (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.snd) (el := fun x => encodeProg3 (Eup x))
      (x := fun x => encodeProg3 (Stag x)) (y := fun x => encodeProg3 (Dup x))
      hb hEup hDup code_stagNode)
  have hdup₁ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.fst hk A) B) :=
    thm_of_shortI false (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.fst) (el := fun _ => 4 * 1)
      (x := fun x => encodeProg3 (Dup x)) (y := fun x => encodeProg3 (Stag x))
      hk (hc _) hStag fun x => code_dupocPA x.1)
  have hnotC₂ : H₂.Thm (rankLang.pairFam.neg Cf) :=
    thm_of_shortI false (short_const false 1 (b₁ := 1) (b₂ := 2) (a₀ := 0) (by decide) (by decide)
      (k := Prod.fst) (x := fun x => encodeProg3 (Eup x)) (y := fun x => encodeProg3 (Stag x))
      hk hStag fun x => code_eupodPA x.1)
  have hcde₂ : H₂.Thm (rankLang.pairFam.imp (rankLang.pairFam.neg (P.box Prod.snd hb Cf))
      (rankLang.pairFam.imp (P.box Prod.fst hk De) Dc)) :=
    thm_of_shortI false (short_two false false false (ahC := 0) (ahD := 1) (a := 1) (4 * 0)
      (by decide) (by decide) (by decide) (k := Prod.snd) (k' := Prod.fst)
      (el := fun x => encodeProg3 (Eup x)) (el' := fun _ => 4 * 2)
      (x := fun x => encodeProg3 (Stag x)) (y := fun x => encodeProg3 (Eup x))
      hb hk (hc _) hEup code_stagNode fun x => code_eupodPA x.1)
  have heup₂ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.fst hk Dc) De) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := Prod.fst) (el := fun _ => 4 * 2)
      (x := fun x => encodeProg3 (Eup x)) (y := fun x => encodeProg3 (Stag x))
      hk (hc _) hStag fun x => code_eupodPA x.1)
  have hself₃ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.snd hb Cs) Cs) :=
    thm_of_shortI false (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.snd) (el := fun x => encodeProg3 (Eup x))
      (x := fun x => encodeProg3 (Stag x)) (y := fun x => encodeProg3 (Stag x))
      hb hEup hStag code_stagNode)
  obtain ⟨b1, hD, hb1, k_hat, h⟩ := P.staggered_cde (boxSystem_consistent hnec false) hk hb
    A B hcde₁ hdup₁ Cf Dc De hnotC₂ hcde₂ heup₂ Cs hself₃
  refine ⟨b1, hD, hb1, k_hat, fun k hkk => ?_⟩
  obtain ⟨⟨hB, hA⟩, ⟨hC, hDe, hDc⟩, hCs⟩ := h k hkk
  have hB' : proofSearchPA (b1 k) (playsSent (dupocPA k) (staggeredCDEPA b1 k) .C) = true := hB
  have hA' : proofSearchPA k (playsSent (staggeredCDEPA b1 k) (dupocPA k) .C) = true := hA
  have hC' : proofSearchPA (b1 k) (playsSent (eupodPA k) (staggeredCDEPA b1 k) .C) = false :=
    Bool.eq_false_iff.mpr hC
  have hDe' : proofSearchPA k (playsSent (eupodPA k) (staggeredCDEPA b1 k) .D) = true := hDe
  have hDc' : proofSearchPA k (playsSent (staggeredCDEPA b1 k) (eupodPA k) .D) = true := hDc
  have hCs' : proofSearchPA (b1 k)
      (playsSent (staggeredCDEPA b1 k) (staggeredCDEPA b1 k) .C) = true := hCs
  refine ⟨?_, ?_, ?_, staggeredCDEPA_unexploitable b1 k⟩
  · simp only [outcomePA, runProg3_staggeredCDEPA, runProg3_dupocPA, hB', hA', ↓reduceIte]
  · simp only [outcomePA, runProg3_staggeredCDEPA, runProg3_eupodPA, hC', hDe', hDc',
      Bool.false_eq_true, ↓reduceIte]
  · simp only [outcomePA, runProg3_staggeredCDEPA, hCs', ↓reduceIte]

/-- **Single-Theory Open Problem 10 for the Outcome-Searching `CDEBot` over `𝗣𝗔`
(`staggeredOutcomeCDEPA_solves_open_problem_10`).** -/
theorem staggeredOutcomeCDEPA_solves_open_problem_10
    (hnec : InnerNecHyp) (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        outcomePA (staggeredOutcomeCDEPA b1 k) (dupocPA k) = (.C, .C) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (eupodPA k) = (.D, .D) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (staggeredOutcomeCDEPA b1 k) = (.C, .C) ∧
        (∀ opp : Prog3,
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .C →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .C) ∧
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .D →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .D) ∧
          0 ≤ (epdPayoff (runProg3 (staggeredOutcomeCDEPA b1 k) opp)
            (runProg3 opp (staggeredOutcomeCDEPA b1 k))).1) := by
  let StagO : ℕ × ℕ → Prog3 := fun x => staggeredOutcomeCDEPA (fun _ => x.2) x.1
  let Dup : ℕ × ℕ → Prog3 := fun x => dupocPA x.1
  let Eup : ℕ × ℕ → Prog3 := fun x => eupodPA x.1
  have hk : LogBdd pairLogScale Prod.fst :=
    PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_right _ _
  have hb : LogBdd pairLogScale Prod.snd :=
    PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _
  have hc : ∀ c : ℕ, LogBdd pairLogScale fun _ : ℕ × ℕ => c := fun c => LogBdd.const c
  have hel : LogBdd pairLogScale fun x : ℕ × ℕ =>
      nodeCode (searchTag false) (hypK true 1) (4 * 1) x.1 (4 * 2) :=
    logBdd_nodeCode _ _ _ hk (hc _)
  have hDup : LogBdd pairLogScale fun x => encodeProg3 (Dup x) :=
    logBdd_dupocPA.comap Prod.fst fun _ => Nat.le_add_right _ _
  have hEup : LogBdd pairLogScale fun x => encodeProg3 (Eup x) :=
    logBdd_eupodPA.comap Prod.fst fun _ => Nat.le_add_right _ _
  have hSO : LogBdd pairLogScale fun x => encodeProg3 (StagO x) :=
    (logBdd_nodeCode _ _ _ hb hel).mono fun x => (code_stagOutNode x).le
  let SO : ℕ × ℕ → ℕ := fun x => encodeProg3 (StagO x)
  let Du : ℕ × ℕ → ℕ := fun x => encodeProg3 (Dup x)
  let Eu : ℕ × ℕ → ℕ := fun x => encodeProg3 (Eup x)
  let P := pudlakBoxSystem hnec hPudlak
  let H₂ := P.hilbert (Filter.comap Prod.fst Filter.atTop) pairLogScale
  let A := playsPairFam StagO Dup .C hSO hDup
  let B := playsPairFam Dup StagO .C hDup hSO
  let X := outcomePairFam StagO Dup .C hSO hDup
  let Cf := playsPairFam Eup StagO .C hEup hSO
  let Dc := playsPairFam StagO Eup .D hSO hEup
  let De := playsPairFam Eup StagO .D hEup hSO
  let XC := outcomePairFam StagO Eup .C hSO hEup
  let XD := outcomePairFam StagO Eup .D hSO hEup
  let As := playsPairFam StagO StagO .C hSO hSO
  let Xs := outcomePairFam StagO StagO .C hSO hSO
  have hXA₁ : H₂.Thm (rankLang.pairFam.imp X A) :=
    thm_of_shortI false (short_conj 0 (x := SO) (y := Du) hSO hDup).1
  have hAX₁ : H₂.Thm (rankLang.pairFam.imp A (rankLang.pairFam.imp B X)) :=
    thm_of_shortI false (short_conj 0 (x := SO) (y := Du) hSO hDup).2.2
  have hcde₁ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.snd hb X) A) :=
    thm_of_shortI false (short_spec false true (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.snd) (x := SO) (y := Du) hb hel hDup code_stagOutNode)
  have hdup₁ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.fst hk A) B) :=
    thm_of_shortI false (short_spec false false (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.fst) (el := fun _ => 4 * 1) (x := Du) (y := SO) hk (hc _) hSO
      fun x => code_dupocPA x.1)
  have hnotCf : H₂.Thm (rankLang.pairFam.neg Cf) :=
    thm_of_shortI false (short_const false 1 (b₁ := 1) (b₂ := 2) (a₀ := 0) (by decide)
      (by decide) (k := Prod.fst) (x := Eu) (y := SO) hk hSO fun x => code_eupodPA x.1)
  have hXCf : H₂.Thm (rankLang.pairFam.imp XC Cf) :=
    thm_of_shortI false (short_conj 0 (x := SO) (y := Eu) hSO hEup).2.1
  have hnotC₂ : H₂.Thm (rankLang.pairFam.neg XC) := H₂.comp hXCf hnotCf
  have hXD₂ : H₂.Thm (rankLang.pairFam.imp XD Dc) :=
    thm_of_shortI false (short_conj 1 (x := SO) (y := Eu) hSO hEup).1
  have hDX₂ : H₂.Thm (rankLang.pairFam.imp Dc (rankLang.pairFam.imp De XD)) :=
    thm_of_shortI false (short_conj 1 (x := SO) (y := Eu) hSO hEup).2.2
  have hcde₂ : H₂.Thm (rankLang.pairFam.imp (rankLang.pairFam.neg (P.box Prod.snd hb XC))
      (rankLang.pairFam.imp (P.box Prod.fst hk XD) Dc)) :=
    thm_of_shortI false (short_two false false true (ahC := 0) (ahD := 1) (a := 1) (4 * 0)
      (by decide) (by decide) (by decide) (k := Prod.snd) (k' := Prod.fst)
      (el' := fun _ => 4 * 2) (x := SO) (y := Eu)
      hb hk (hc _) hEup code_stagOutNode fun _ => rfl)
  have heup₂ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.fst hk Dc) De) :=
    thm_of_shortI false (short_spec false false (ah := 1) (a := 1) (by decide) (by decide)
      (k := Prod.fst) (el := fun _ => 4 * 2) (x := Eu) (y := SO) hk (hc _) hSO
      fun x => code_eupodPA x.1)
  have hspec₃ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.snd hb Xs) As) :=
    thm_of_shortI false (short_spec false true (ah := 0) (a := 0) (by decide) (by decide)
      (k := Prod.snd) (x := SO) (y := SO) hb hel hSO code_stagOutNode)
  have hAX₃ : H₂.Thm (rankLang.pairFam.imp As (rankLang.pairFam.imp As Xs)) :=
    thm_of_shortI false (short_conj 0 (x := SO) (y := SO) hSO hSO).2.2
  have hself₃ : H₂.Thm (rankLang.pairFam.imp (P.box Prod.snd hb Xs) Xs) :=
    H₂.mp_under (H₂.comp hspec₃ hAX₃) hspec₃
  obtain ⟨b1, hD, hb1, k_hat, h⟩ := P.staggered_outcome_cde (boxSystem_consistent hnec false) hk hb
    A B X hXA₁ hAX₁ hcde₁ hdup₁ XC XD Dc De hnotC₂ hXD₂ hDX₂ hcde₂ heup₂ Xs hself₃
  refine ⟨b1, hD, hb1, k_hat, fun k hkk => ?_⟩
  obtain ⟨⟨hX, hA⟩, ⟨hC, hXD, hDc⟩, hXs⟩ := h k hkk
  have hX' : proofSearchPA (b1 k)
      (playsSent (staggeredOutcomeCDEPA b1 k) (dupocPA k) .C ⋏
        playsSent (dupocPA k) (staggeredOutcomeCDEPA b1 k) .C) = true := hX
  have hA' : proofSearchPA k (playsSent (staggeredOutcomeCDEPA b1 k) (dupocPA k) .C) = true := hA
  have hC' : proofSearchPA (b1 k)
      (playsSent (staggeredOutcomeCDEPA b1 k) (eupodPA k) .C ⋏
        playsSent (eupodPA k) (staggeredOutcomeCDEPA b1 k) .C) = false := Bool.eq_false_iff.mpr hC
  have hXD' : proofSearchPA k
      (playsSent (staggeredOutcomeCDEPA b1 k) (eupodPA k) .D ⋏
        playsSent (eupodPA k) (staggeredOutcomeCDEPA b1 k) .D) = true := hXD
  have hDc' : proofSearchPA k
      (playsSent (staggeredOutcomeCDEPA b1 k) (eupodPA k) .D) = true := hDc
  have hXs' : proofSearchPA (b1 k)
      (playsSent (staggeredOutcomeCDEPA b1 k) (staggeredOutcomeCDEPA b1 k) .C ⋏
        playsSent (staggeredOutcomeCDEPA b1 k) (staggeredOutcomeCDEPA b1 k) .C) = true := hXs
  refine ⟨?_, ?_, ?_, staggeredOutcomeCDEPA_unexploitable b1 k⟩
  · simp only [outcomePA, runProg3_staggeredOutcomeCDEPA, runProg3_dupocPA, hX', hA', ↓reduceIte]
  · simp only [outcomePA, runProg3_staggeredOutcomeCDEPA, runProg3_eupodPA, hC', hXD', hDc',
      Bool.false_eq_true, ↓reduceIte]
  · simp only [outcomePA, runProg3_staggeredOutcomeCDEPA, hXs', ↓reduceIte]

end Agents

end SOA.Agency.OpenSource.CDEBotPA
