import SOA.Logic.ArithPA.PolySigma1.CodeGraphs
import SOA.Agency.OpenSource.CDEBot

set_option autoImplicit false

/-!
# Open-source programs and their arithmetized execution

Three-action open-source programs (`Prog3`) with bounded proof search in `𝗣𝗔` and `𝗜𝚺₁`, the
arithmetic sentence `playsSent p q a` ("`p` plays `a` against `q`"), and what `𝗜𝚺₁` proves about it.

* §0–1 `bPair`: bit-interleaving pairing on `ℕ`, its `Σ₁` graph `bPairSemi`, and the `𝗜𝚺₁` step
  sentences `isigma1_bPair_zero`, `isigma1_bPair_step`.
* §2 `AgentRef`, `HypTemplate`, `Prog3`, their injective codes, `Primcodable` instances, and the
  agents `dupocPA`, `eupodPA`, `naiveCDEPA`, `stratifiedCDEPA`.
* §3 `playsBody`: an execution table whose rows either record the Gödel number of an instantiated
  hypothesis or perform one program step. `playsWrap` passes the formula the code of its own body,
  so a hypothesis `Plays(opp, self, a)` denotes `playsSent` itself. `bpRank (playsSent p q a) ≤ 4`.
* §4 `runProg3`, and adequacy: `ℕ ⊧ playsSent p q a ↔ runProg3 p q = a`.
* §5 Model-theoretic branch lemmas over `𝗜𝚺₁` (`playsV_of_box`, `playsV_search_const`,
  `playsV_search_allbox`, `playsV_of_notBox_box`) and search-node semisentence rank helpers.
-/

namespace SOA.Agency.OpenSource.CDEBotPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open SOA.Logic.ArithPA SOA.Agency.OpenSource.CDEBot

/-! ### 0. Pure `ℕ` Bit-Interleaving Pairing (`bPair`, `bUnpair`) -/

section BitPairNat

/-- Computable bit-interleaving pairing function on `ℕ`:
interleaves binary digits of `a` (even positions) and `b` (odd positions). -/
def bPair (a b : ℕ) : ℕ :=
  if h : a = 0 ∧ b = 0 then 0
  else 4 * bPair (a / 2) (b / 2) + 2 * (b % 2) + (a % 2)
termination_by a + b
decreasing_by omega

/-- Computable inverse of `bPair`. -/
def bUnpair (z : ℕ) : ℕ × ℕ :=
  if h : z = 0 then (0, 0)
  else
    let p := bUnpair (z / 4)
    (2 * p.1 + (z % 2), 2 * p.2 + ((z / 2) % 2))
termination_by z
decreasing_by omega

@[simp] theorem bPair_zero_zero : bPair 0 0 = 0 := by
  rw [bPair]; simp

theorem bPair_step (a b : ℕ) {r s : ℕ} (hr : r < 2) (hs : s < 2) :
    bPair (2 * a + r) (2 * b + s) = 4 * bPair a b + 2 * s + r := by
  rw [bPair]
  split_ifs with h
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst ha hb hr0 hs0
    simp
  · have hda : (2 * a + r) / 2 = a := by omega
    have hma : (2 * a + r) % 2 = r := by omega
    have hdb : (2 * b + s) / 2 = b := by omega
    have hmb : (2 * b + s) % 2 = s := by omega
    rw [hda, hma, hdb, hmb]

@[simp] theorem bUnpair_zero : bUnpair 0 = (0, 0) := by
  rw [bUnpair]; simp

theorem bUnpair_step (z : ℕ) {r s : ℕ} (hr : r < 2) (hs : s < 2) :
    bUnpair (4 * z + 2 * s + r) = (2 * (bUnpair z).1 + r, 2 * (bUnpair z).2 + s) := by
  rw [bUnpair]
  split_ifs with h
  · have hz : z = 0 := by omega
    have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hz hr0 hs0
    simp
  · have hd4 : (4 * z + 2 * s + r) / 4 = z := by omega
    have hm2 : (4 * z + 2 * s + r) % 2 = r := by omega
    have hd2m : ((4 * z + 2 * s + r) / 2) % 2 = s := by omega
    rw [hd4, hm2, hd2m]

@[simp] theorem bUnpair_bPair (a b : ℕ) : bUnpair (bPair a b) = (a, b) := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hstep : bPair a b = 4 * bPair (a / 2) (b / 2) + 2 * (b % 2) + (a % 2) := by
        rw [bPair]; simp [h0]
      rw [hstep, bUnpair_step _ (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))]
      have hlt : a / 2 + b / 2 < n := by omega
      rw [ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      exact Prod.ext (by omega) (by omega)

@[simp] theorem bPair_bUnpair (z : ℕ) : bPair (bUnpair z).1 (bUnpair z).2 = z := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases hz : z = 0
    · subst hz; simp
    · have hdecomp : z = 4 * (z / 4) + 2 * ((z / 2) % 2) + (z % 2) := by omega
      have hstep : bUnpair z =
          (2 * (bUnpair (z / 4)).1 + z % 2, 2 * (bUnpair (z / 4)).2 + (z / 2) % 2) := by
        conv_lhs => rw [hdecomp]
        exact bUnpair_step (z / 4) (Nat.mod_lt z (by decide)) (Nat.mod_lt (z / 2) (by decide))
      rw [hstep, bPair_step _ _ (Nat.mod_lt z (by decide)) (Nat.mod_lt (z / 2) (by decide)),
        ih (z / 4) (by omega)]
      omega

theorem bPair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : bPair a₁ b₁ = bPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg bUnpair h
  rw [bUnpair_bPair, bUnpair_bPair] at this
  exact Prod.mk.inj this

theorem le_bPair_left (a b : ℕ) : a ≤ bPair a b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [bPair]; simp only [h0, ↓reduceDIte]
      have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega

theorem le_bPair_right (a b : ℕ) : b ≤ bPair a b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [bPair]; simp only [h0, ↓reduceDIte]
      have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega

theorem bPair_lt_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    bPair a b < 2 ^ (2 * k) := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; simp
  | succ k ih =>
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [pow_succ] at hb; omega
    have hih := ih ha' hb'
    have hstep : bPair a b = 4 * bPair (a / 2) (b / 2) + 2 * (b % 2) + (a % 2) := by
      have h1 := bPair_step (a / 2) (b / 2) (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))
      have hae : 2 * (a / 2) + a % 2 = a := by omega
      have hbe : 2 * (b / 2) + b % 2 = b := by omega
      rw [hae, hbe] at h1
      exact h1
    rw [hstep, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    omega

theorem bPair_le (a b : ℕ) : bPair a b ≤ 4 * (max a b) ^ 2 := by
  by_cases hm : max a b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  · set m := max a b
    have ha : a < 2 ^ (Nat.log2 m + 1) :=
      Nat.lt_of_le_of_lt (le_max_left a b) (Nat.lt_log2_self)
    have hb : b < 2 ^ (Nat.log2 m + 1) :=
      Nat.lt_of_le_of_lt (le_max_right a b) (Nat.lt_log2_self)
    have hlt := bPair_lt_pow ha hb
    have hpow : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
    have hpow2 : 2 ^ (2 * (Nat.log2 m + 1)) = 4 * (2 ^ Nat.log2 m) ^ 2 := by
      rw [show 2 * (Nat.log2 m + 1) = Nat.log2 m * 2 + 2 by omega, pow_add, pow_mul]
      ring
    have hsq : (2 ^ Nat.log2 m) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hpow 2
    omega

theorem log2_bPair_le (a b : ℕ) :
    Nat.log2 (bPair a b) ≤ 2 * max (Nat.log2 a) (Nat.log2 b) + 1 := by
  set k := max (Nat.log2 a) (Nat.log2 b) + 1
  have ha : a < 2 ^ k := by
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
    omega
  have hb : b < 2 ^ k := by
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
    omega
  have hlt := bPair_lt_pow ha hb
  by_cases hz : bPair a b = 0
  · simp [hz]
  · have := (Nat.log2_lt hz).mpr hlt
    omega

end BitPairNat

/-! ### 1. Arithmetized Bit-Interleaving Pairing (`bPairBodyAST`, `bPairSemi`, `𝗜𝚺₁` Step Axioms) -/

section BPairArith

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Step body of `bPairBodyAST` at loop index `#0 = i` (outer context:
`#1 = c, #2 = d, #3 = L, #4 = a, #5 = b, #6 = z`). -/
def bPairStepD0 : SmallD0 7 :=
  let c : ArithTerm 7 := #1
  let d : ArithTerm 7 := #2
  let idx0 : ArithTerm 7 := tMul (tNum 3) #0
  SmallD0.letBeta c d idx0 <|
  -- #0 = a0, #1 = i, #2 = c, #3 = d
  SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 3) #1) tOne) <|
  -- #0 = b0, #1 = a0, #2 = i, #3 = c, #4 = d
  SmallD0.letBeta #3 #4 (tAdd (tMul (tNum 3) #2) (tNum 2)) <|
  -- #0 = z0, #1 = b0, #2 = a0, #3 = i, #4 = c, #5 = d
  SmallD0.letBeta #4 #5 (tMul (tNum 3) (tAdd #3 tOne)) <|
  -- #0 = a1, #1 = z0, #2 = b0, #3 = a0, #4 = i, #5 = c, #6 = d
  SmallD0.letBeta #5 #6 (tAdd (tMul (tNum 3) (tAdd #4 tOne)) tOne) <|
  -- #0 = b1, #1 = a1, #2 = z0, #3 = b0, #4 = a0, #5 = i, #6 = c, #7 = d
  SmallD0.letBeta #6 #7 (tAdd (tMul (tNum 3) (tAdd #5 tOne)) (tNum 2)) <|
  -- #0 = z1, #1 = b1, #2 = a1, #3 = z0, #4 = b0, #5 = a0
  SmallD0.bex (tNum 2) <|
  -- #0 = r, #1 = z1, #2 = b1, #3 = a1, #4 = z0, #5 = b0, #6 = a0
  SmallD0.bex (tNum 2) <|
  -- #0 = s, #1 = r, #2 = z1, #3 = b1, #4 = a1, #5 = z0, #6 = b0, #7 = a0
  SmallD0.conj [
    .eq #7 (tAdd (tMul (tNum 2) #4) #1),
    .eq #6 (tAdd (tMul (tNum 2) #3) #0),
    .eq #5 (tAdd (tAdd (tMul (tNum 4) #2) (tMul (tNum 2) #0)) #1)
  ]

lemma noBall_bPairStepD0 : bPairStepD0.noBall = true := rfl

/-- `SmallD0` body for `bPair`: `#0 = c, #1 = d, #2 = L, #3 = a, #4 = b, #5 = z`. -/
def bPairBodyAST : SmallD0 6 :=
  SmallD0.conj [
    SmallD0.letBeta #0 #1 tZero (.eq #0 #4),
    SmallD0.letBeta #0 #1 tOne (.eq #0 #5),
    SmallD0.letBeta #0 #1 (tNum 2) (.eq #0 #6),
    SmallD0.letBeta #0 #1 (tMul (tNum 3) #2) (.eq #0 tZero),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) tOne) (.eq #0 tZero),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) (tNum 2)) (.eq #0 tZero),
    .ballSmall #2 bPairStepD0
  ]

theorem bPairBodyAST_noNestedBall : bPairBodyAST.noNestedBall = true := rfl

/-- Core `Σ₁` semisentence for `bPair`: `∃ L d c, bPairBodyAST`. -/
def bPairCore : ArithmeticSemisentence 3 :=
  ∃¹ (∃¹ (∃¹ bPairBodyAST.toForm))

/-- Single-occurrence wrapped `Σ₁` semisentence for `bPair(a, b) = z`. -/
def bPairSemi : ArithmeticSemisentence 3 :=
  wrapParams3 bPairCore

theorem bpRanks_bPairCore : sigRank bPairCore ≤ 1 ∧ piRank bPairCore ≤ 2 := by
  have h0 : bpRanks bPairBodyAST.toForm = (0, 0) :=
    (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm _)
  simp only [bPairCore, sigRank, piRank]
  dsimp only [bpRanks]
  simp only [h0]
  split_ifs <;> omega

theorem bpRanks_bPairSemi : sigRank bPairSemi ≤ 1 ∧ piRank bPairSemi ≤ 2 :=
  bpRanks_wrapParams3 bpRanks_bPairCore

theorem bpRank_bPairSemi : bpRank bPairSemi ≤ 2 := by
  have h := bpRanks_bPairSemi
  simp only [bpRank]; omega

/-- Semantic witness predicate for `bPairBodyAST` in any model `V` of `𝗜𝚺₀`. -/
def BPairBodyV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d L a b z : V) : Prop :=
  beta c d 0 = a ∧
  beta c d 1 = b ∧
  beta c d 2 = z ∧
  beta c d (3 * L) = 0 ∧
  beta c d (3 * L + 1) = 0 ∧
  beta c d (3 * L + 2) = 0 ∧
  ∀ i < L, ∃ r < (2 : V), ∃ s < (2 : V),
    beta c d (3 * i) = 2 * beta c d (3 * (i + 1)) + r ∧
    beta c d (3 * i + 1) = 2 * beta c d (3 * (i + 1) + 1) + s ∧
    beta c d (3 * i + 2) = 4 * beta c d (3 * (i + 1) + 2) + 2 * s + r

/-- Semantic relation for `bPairSemi` in any model `V` of `𝗜𝚺₀`. -/
def BPairRelV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (a b z : V) : Prop :=
  ∃ c d L : V, BPairBodyV c d L a b z

lemma bPairBodyAST_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d L a b z : V) :
    V ⊧/![c, d, L, a, b, z] bPairBodyAST.toForm ↔ BPairBodyV c d L a b z := by
  simp only [bPairBodyAST, bPairStepD0, SmallD0.conj, SmallD0.eval_and, SmallD0.eval_letBeta,
    SmallD0.eval_eq, SmallD0.eval_ballSmall, SmallD0.eval_bex,
    tZero_valb, tOne_valb, tNum_valb, tAdd_valb, tMul_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, BPairBodyV]

theorem bPairSemi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (a b z : V) :
    V ⊧/![a, b, z] bPairSemi ↔ BPairRelV a b z := by
  rw [bPairSemi, eval_wrapParams3]
  simp only [bPairCore, Semiformula.Evalb, Semiformula.eval_ex, BPairRelV]
  constructor
  · rintro ⟨L, d, c, h⟩
    have hv : (c :> d :> L :> ![a, b, z]) = ![c, d, L, a, b, z] := by
      funext i; fin_cases i <;> rfl
    rw [hv] at h
    exact ⟨c, d, L, (bPairBodyAST_eval c d L a b z).mp h⟩
  · rintro ⟨c, d, L, h⟩
    refine ⟨L, d, c, ?_⟩
    have hv : (c :> d :> L :> ![a, b, z]) = ![c, d, L, a, b, z] := by
      funext i; fin_cases i <;> rfl
    rw [hv]
    exact (bPairBodyAST_eval c d L a b z).mpr h

/-- `BPairRelV` is `𝚺₁`, with defining formula `bPairSemi`. -/
instance bPairRelV_definable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    𝚺ᴬ₁-Relation₃ (BPairRelV : V → V → V → Prop) :=
  ⟨.mkSigma (Rew.emb ▹ bPairSemi)
      (by simpa using hierarchy_sigma1_of_sigRank_le_one bPairSemi bpRanks_bPairSemi.1), by
    intro v
    have hv : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
    change _ ↔ BPairRelV (v 0) (v 1) (v 2)
    rw [← bPairSemi_eval, hv]
    simp⟩

lemma bPairBodyAST_evalBounded {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {c d L a b z : V} (h : BPairBodyV c d L a b z) :
    bPairBodyAST.EvalBounded L (c + 2) ![c, d, L, a, b, z] := by
  have hcW : c ≤ c + 2 := le_self_add
  have h2W : (2 : V) ≤ c + 2 + 1 := le_trans le_add_self le_self_add
  have hev := (bPairBodyAST_eval c d L a b z).mpr h
  simp only [bPairBodyAST, SmallD0.conj, SmallD0.eval_and] at hev
  simp only [bPairBodyAST, SmallD0.conj, SmallD0.EvalBounded]
  rcases hev with ⟨h0, h1, h2, h3, h4, h5, hL⟩
  refine ⟨SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h0,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h1,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h2,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h3,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h4,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => trivial) h5,
    ⟨by simp, fun i hi => ?_⟩⟩
  have hi' := (SmallD0.eval_ballSmall _ _ _).mp hL i hi
  refine SmallD0.evalBounded_of_eval_of_noBall _ noBall_bPairStepD0 ?_ hi'
  simp only [bPairStepD0]
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ hcW fun _ _ => ?_
  simp only [SmallD0.BexBoundsLe, SmallD0.conj, tNum_valb, Nat.cast_ofNat]
  exact ⟨h2W, fun _ _ => ⟨h2W, fun _ _ => ⟨trivial, trivial, trivial⟩⟩⟩

attribute [irreducible] bPairCore bPairSemi

section BPairTheory

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma mul_add_rem_inj {m q₁ q₂ r₁ r₂ : V}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m) (h : m * q₁ + r₁ = m * q₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · have hstep : q₁ + 1 ≤ q₂ := lt_iff_succ_le.mp hlt
      have hcontra : m * q₁ + r₁ < m * q₁ + r₁ := calc
        m * q₁ + r₁ < m * q₁ + m := add_lt_add_of_le_of_lt (le_refl _) hr₁
        _ = m * (q₁ + 1) := by rw [mul_add, mul_one]
        _ ≤ m * q₂ := mul_le_mul_left hstep
        _ ≤ m * q₂ + r₂ := le_self_add
        _ = m * q₁ + r₁ := h.symm
      exact (_root_.lt_irrefl _ hcontra).elim
    · exact heq
    · have hstep : q₂ + 1 ≤ q₁ := lt_iff_succ_le.mp hgt
      have hcontra : m * q₂ + r₂ < m * q₂ + r₂ := calc
        m * q₂ + r₂ < m * q₂ + m := add_lt_add_of_le_of_lt (le_refl _) hr₂
        _ = m * (q₂ + 1) := by rw [mul_add, mul_one]
        _ ≤ m * q₁ := mul_le_mul_left hstep
        _ ≤ m * q₁ + r₁ := le_self_add
        _ = m * q₂ + r₂ := h
      exact (_root_.lt_irrefl _ hcontra).elim
  subst hq
  exact ⟨rfl, add_left_cancel h⟩

private lemma two_mul_add_bit_inj {q₁ q₂ r₁ r₂ : V}
    (hr₁ : r₁ < 2) (hr₂ : r₂ < 2) (h : 2 * q₁ + r₁ = 2 * q₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ :=
  mul_add_rem_inj hr₁ hr₂ h

private lemma four_mul_add_bits_inj {q₁ q₂ r₁ s₁ r₂ s₂ : V}
    (hr₁ : r₁ < 2) (hs₁ : s₁ < 2) (hr₂ : r₂ < 2) (hs₂ : s₂ < 2)
    (h : 4 * q₁ + 2 * s₁ + r₁ = 4 * q₂ + 2 * s₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  have hlt1 : 2 * s₁ + r₁ < 4 := by
    have hs1' : s₁ ≤ 1 := le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hs₁)
    have hr1' : r₁ ≤ 1 := le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr₁)
    have hle : 2 * s₁ + r₁ ≤ 3 := by
      calc 2 * s₁ + r₁ ≤ 2 * 1 + 1 := add_le_add (mul_le_mul_left hs1') hr1'
        _ = 3 := by norm_num
    exact lt_of_le_of_lt hle (by norm_num)
  have hlt2 : 2 * s₂ + r₂ < 4 := by
    have hs2' : s₂ ≤ 1 := le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hs₂)
    have hr2' : r₂ ≤ 1 := le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr₂)
    have hle : 2 * s₂ + r₂ ≤ 3 := by
      calc 2 * s₂ + r₂ ≤ 2 * 1 + 1 := add_le_add (mul_le_mul_left hs2') hr2'
        _ = 3 := by norm_num
    exact lt_of_le_of_lt hle (by norm_num)
  have h' : 4 * q₁ + (2 * s₁ + r₁) = 4 * q₂ + (2 * s₂ + r₂) := by
    simpa [add_assoc] using h
  obtain ⟨hq, hrem⟩ := mul_add_rem_inj hlt1 hlt2 h'
  obtain ⟨hs, hr⟩ := two_mul_add_bit_inj hr₁ hr₂ hrem
  exact ⟨hq, hr, hs⟩

private lemma bPairBodyV_zero_tail {c d L a b z i₀ : V}
    (h : BPairBodyV c d L a b z) (hi₀ : i₀ ≤ L)
    (ha0 : beta c d (3 * i₀) = 0) (hb0 : beta c d (3 * i₀ + 1) = 0) :
    beta c d (3 * i₀ + 2) = 0 := by
  have hfwd : ∀ k : V, i₀ + k ≤ L →
      beta c d (3 * (i₀ + k)) = 0 ∧ beta c d (3 * (i₀ + k) + 1) = 0 := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using ⟨ha0, hb0⟩
    | succ k ih =>
      intro hle
      have hlt : i₀ + k < L := lt_iff_succ_le.mpr (by simpa [add_assoc] using hle)
      obtain ⟨ha, hb⟩ := ih (le_of_lt hlt)
      obtain ⟨r, _, s, _, hA, hB, _⟩ := h.2.2.2.2.2.2 (i₀ + k) hlt
      rw [ha] at hA; rw [hb] at hB
      have hA0 : 2 * beta c d (3 * (i₀ + k + 1)) = 0 := (add_eq_zero.mp hA.symm).1
      have hB0 : 2 * beta c d (3 * (i₀ + k + 1) + 1) = 0 := (add_eq_zero.mp hB.symm).1
      have ha' : beta c d (3 * (i₀ + (k + 1))) = 0 := by
        rw [show i₀ + (k + 1) = i₀ + k + 1 by ring]
        exact (mul_eq_zero.mp hA0).resolve_left (by norm_num)
      have hb' : beta c d (3 * (i₀ + (k + 1)) + 1) = 0 := by
        rw [show i₀ + (k + 1) = i₀ + k + 1 by ring]
        exact (mul_eq_zero.mp hB0).resolve_left (by norm_num)
      exact ⟨ha', hb'⟩
  have hbwd : ∀ k : V, k ≤ L - i₀ → beta c d (3 * (L - k) + 2) = 0 := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using h.2.2.2.2.2.1
    | succ k ih =>
      intro hle
      have hk_lt : k < L - i₀ := lt_iff_succ_le.mpr hle
      have hih := ih (le_of_lt hk_lt)
      set j : V := L - (k + 1)
      have hj_succ : j + 1 = L - k := by
        have h1 : k + 1 ≤ L := le_trans hle (sub_le_self L i₀)
        have h2 : (L - (k + 1)) + (k + 1) = L := sub_add_self_of_le h1
        have h3 : (L - k) + k = L := sub_add_self_of_le (le_of_lt (lt_of_lt_of_le hk_lt (sub_le_self L i₀)))
        have h4 : (L - (k + 1) + 1) + k = (L - k) + k := by
          calc (L - (k + 1) + 1) + k = (L - (k + 1)) + (k + 1) := by ring
            _ = L := h2
            _ = (L - k) + k := h3.symm
        exact add_right_cancel h4
      have hj_lt : j < L := by
        have : j + 1 ≤ L := by rw [hj_succ]; exact sub_le_self L k
        exact lt_iff_succ_le.mpr this
      have hi₀_le_j : i₀ ≤ j := by
        have h1 : i₀ + (k + 1) ≤ L := by
          have := add_le_add (le_refl i₀) hle
          rwa [add_tsub_self_of_le hi₀] at this
        have h2 : j + (k + 1) = L := sub_add_self_of_le (le_trans hle (sub_le_self L i₀))
        exact le_of_add_le_add_right (a := k + 1) (by rw [h2]; exact h1)
      have hj_eq : i₀ + (j - i₀) = j := add_tsub_self_of_le hi₀_le_j
      obtain ⟨ha, hb⟩ := hfwd (j - i₀) (by rw [hj_eq]; exact le_of_lt hj_lt)
      rw [hj_eq] at ha hb
      obtain ⟨r, _, s, _, hA, hB, hZ⟩ := h.2.2.2.2.2.2 j hj_lt
      rw [ha] at hA; rw [hb] at hB
      have hr0 : r = 0 := (add_eq_zero.mp hA.symm).2
      have hs0 : s = 0 := (add_eq_zero.mp hB.symm).2
      rw [hj_succ, hih, hr0, hs0] at hZ
      simpa using hZ
  have := hbwd (L - i₀) (le_refl _)
  have hsub : L - (L - i₀) = i₀ := by
    have h1 : (L - (L - i₀)) + (L - i₀) = L := sub_add_self_of_le (sub_le_self L i₀)
    have h2 : i₀ + (L - i₀) = L := add_tsub_self_of_le hi₀
    exact add_right_cancel (h1.trans h2.symm)
  rwa [hsub] at this

private lemma bPairBodyV_zero_tail_z {c d L a b z i₀ : V}
    (h : BPairBodyV c d L a b z) (hi₀ : i₀ ≤ L)
    (hz0 : beta c d (3 * i₀ + 2) = 0) :
    beta c d (3 * i₀) = 0 ∧ beta c d (3 * i₀ + 1) = 0 := by
  have hfwd : ∀ k : V, i₀ + k ≤ L → beta c d (3 * (i₀ + k) + 2) = 0 := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using hz0
    | succ k ih =>
      intro hle
      have hlt : i₀ + k < L := lt_iff_succ_le.mpr (by simpa [add_assoc] using hle)
      have hz := ih (le_of_lt hlt)
      obtain ⟨r, _, s, _, _, _, hZ⟩ := h.2.2.2.2.2.2 (i₀ + k) hlt
      rw [hz] at hZ
      have h1 : 4 * beta c d (3 * (i₀ + k + 1) + 2) + 2 * s = 0 := (add_eq_zero.mp hZ.symm).1
      have h2 : 4 * beta c d (3 * (i₀ + k + 1) + 2) = 0 := (add_eq_zero.mp h1).1
      rw [show i₀ + (k + 1) = i₀ + k + 1 by ring]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hbwd : ∀ k : V, k ≤ L - i₀ →
      beta c d (3 * (L - k)) = 0 ∧ beta c d (3 * (L - k) + 1) = 0 := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    | succ k ih =>
      intro hle
      have hk_lt : k < L - i₀ := lt_iff_succ_le.mpr hle
      obtain ⟨ihA, ihB⟩ := ih (le_of_lt hk_lt)
      set j : V := L - (k + 1)
      have hj_succ : j + 1 = L - k := by
        have h1 : k + 1 ≤ L := le_trans hle (sub_le_self L i₀)
        have h2 : (L - (k + 1)) + (k + 1) = L := sub_add_self_of_le h1
        have h3 : (L - k) + k = L := sub_add_self_of_le (le_of_lt (lt_of_lt_of_le hk_lt (sub_le_self L i₀)))
        exact add_right_cancel (by
          calc (L - (k + 1) + 1) + k = (L - (k + 1)) + (k + 1) := by ring
            _ = L := h2
            _ = (L - k) + k := h3.symm)
      have hj_lt : j < L := lt_iff_succ_le.mpr (by rw [hj_succ]; exact sub_le_self L k)
      have hi₀_le_j : i₀ ≤ j := by
        have h1 : i₀ + (k + 1) ≤ L := by
          have := add_le_add (le_refl i₀) hle; rwa [add_tsub_self_of_le hi₀] at this
        have h2 : j + (k + 1) = L := sub_add_self_of_le (le_trans hle (sub_le_self L i₀))
        exact le_of_add_le_add_right (a := k + 1) (by rw [h2]; exact h1)
      have hj_eq : i₀ + (j - i₀) = j := add_tsub_self_of_le hi₀_le_j
      have hz := hfwd (j - i₀) (by rw [hj_eq]; exact le_of_lt hj_lt)
      rw [hj_eq] at hz
      obtain ⟨r, _, s, _, hA, hB, hZ⟩ := h.2.2.2.2.2.2 j hj_lt
      rw [hz] at hZ
      have hr0 : r = 0 := (add_eq_zero.mp hZ.symm).2
      have h1 : 4 * beta c d (3 * (j + 1) + 2) + 2 * s = 0 := (add_eq_zero.mp hZ.symm).1
      have hs0' : 2 * s = 0 := (add_eq_zero.mp h1).2
      have hs0 : s = 0 := (mul_eq_zero.mp hs0').resolve_left (by norm_num)
      rw [hj_succ, ihA, hr0] at hA
      rw [hj_succ, ihB, hs0] at hB
      exact ⟨by simpa using hA, by simpa using hB⟩
  have := hbwd (L - i₀) (le_refl _)
  have hsub : L - (L - i₀) = i₀ := by
    have h1 : (L - (L - i₀)) + (L - i₀) = L := sub_add_self_of_le (sub_le_self L i₀)
    have h2 : i₀ + (L - i₀) = L := add_tsub_self_of_le hi₀
    exact add_right_cancel (h1.trans h2.symm)
  rwa [hsub] at this

private lemma bPairBodyV_unique_le {c₁ d₁ L₁ c₂ d₂ L₂ a b z₁ z₂ : V}
    (hL : L₁ ≤ L₂) (h₁ : BPairBodyV c₁ d₁ L₁ a b z₁) (h₂ : BPairBodyV c₂ d₂ L₂ a b z₂) :
    z₁ = z₂ := by
  have hfwd : ∀ i : V, i ≤ L₁ →
      beta c₁ d₁ (3 * i) = beta c₂ d₂ (3 * i) ∧
      beta c₁ d₁ (3 * i + 1) = beta c₂ d₂ (3 * i + 1) := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm⟩
    | succ i ih =>
      intro hle
      have hi1 : i < L₁ := lt_iff_succ_le.mpr hle
      have hi2 : i < L₂ := lt_of_lt_of_le hi1 hL
      obtain ⟨hAeq, hBeq⟩ := ih (le_of_lt hi1)
      obtain ⟨r₁, hr₁, s₁, hs₁, hA₁, hB₁, _⟩ := h₁.2.2.2.2.2.2 i hi1
      obtain ⟨r₂, hr₂, s₂, hs₂, hA₂, hB₂, _⟩ := h₂.2.2.2.2.2.2 i hi2
      have hA' := (hA₁.symm.trans hAeq).trans hA₂
      have hB' := (hB₁.symm.trans hBeq).trans hB₂
      exact ⟨(two_mul_add_bit_inj hr₁ hr₂ hA').1, (two_mul_add_bit_inj hs₁ hs₂ hB').1⟩
  have hL1_eq := hfwd L₁ (le_refl L₁)
  have hz2_L1 : beta c₂ d₂ (3 * L₁ + 2) = 0 :=
    bPairBodyV_zero_tail h₂ hL (hL1_eq.1.symm.trans h₁.2.2.2.1) (hL1_eq.2.symm.trans h₁.2.2.2.2.1)
  have hbwd : ∀ k : V, k ≤ L₁ → beta c₁ d₁ (3 * (L₁ - k) + 2) = beta c₂ d₂ (3 * (L₁ - k) + 2) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using h₁.2.2.2.2.2.1.trans hz2_L1.symm
    | succ k ih =>
      intro hle
      have hk_lt : k < L₁ := lt_iff_succ_le.mpr hle
      have hih := ih (le_of_lt hk_lt)
      set j : V := L₁ - (k + 1)
      have hj_succ : j + 1 = L₁ - k := by
        have h1 : (L₁ - (k + 1)) + (k + 1) = L₁ := sub_add_self_of_le hle
        have h2 : (L₁ - k) + k = L₁ := sub_add_self_of_le (le_of_lt hk_lt)
        exact add_right_cancel (by
          calc (L₁ - (k + 1) + 1) + k = (L₁ - (k + 1)) + (k + 1) := by ring
            _ = L₁ := h1
            _ = (L₁ - k) + k := h2.symm)
      have hj_lt1 : j < L₁ := lt_iff_succ_le.mpr (by rw [hj_succ]; exact sub_le_self L₁ k)
      have hj_lt2 : j < L₂ := lt_of_lt_of_le hj_lt1 hL
      obtain ⟨hAeq, hBeq⟩ := hfwd j (le_of_lt hj_lt1)
      obtain ⟨r₁, hr₁, s₁, hs₁, hA₁, hB₁, hZ₁⟩ := h₁.2.2.2.2.2.2 j hj_lt1
      obtain ⟨r₂, hr₂, s₂, hs₂, hA₂, hB₂, hZ₂⟩ := h₂.2.2.2.2.2.2 j hj_lt2
      have hr : r₁ = r₂ := (two_mul_add_bit_inj hr₁ hr₂ ((hA₁.symm.trans hAeq).trans hA₂)).2
      have hs : s₁ = s₂ := (two_mul_add_bit_inj hs₁ hs₂ ((hB₁.symm.trans hBeq).trans hB₂)).2
      rw [hZ₁, hZ₂, hj_succ, hih, hr, hs]
  have h0 := hbwd L₁ (le_refl L₁)
  simp only [tsub_self, mul_zero, zero_add] at h0
  exact (h₁.2.2.1.symm.trans h0).trans h₂.2.2.1

/-- Uniqueness of `BPairRelV` output in `𝗜𝚺₁`. -/
theorem BPairRelV_unique {a b z₁ z₂ : V}
    (h₁ : BPairRelV a b z₁) (h₂ : BPairRelV a b z₂) : z₁ = z₂ := by
  rcases h₁ with ⟨c₁, d₁, L₁, hb₁⟩
  rcases h₂ with ⟨c₂, d₂, L₂, hb₂⟩
  rcases le_total L₁ L₂ with hle | hle
  · exact bPairBodyV_unique_le hle hb₁ hb₂
  · exact (bPairBodyV_unique_le hle hb₂ hb₁).symm

private lemma bPairBodyV_inj_le {c₁ d₁ L₁ c₂ d₂ L₂ a₁ b₁ a₂ b₂ z : V}
    (hL : L₁ ≤ L₂) (h₁ : BPairBodyV c₁ d₁ L₁ a₁ b₁ z) (h₂ : BPairBodyV c₂ d₂ L₂ a₂ b₂ z) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hfwd : ∀ i : V, i ≤ L₁ → beta c₁ d₁ (3 * i + 2) = beta c₂ d₂ (3 * i + 2) := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using h₁.2.2.1.trans h₂.2.2.1.symm
    | succ i ih =>
      intro hle
      have hi1 : i < L₁ := lt_iff_succ_le.mpr hle
      have hi2 : i < L₂ := lt_of_lt_of_le hi1 hL
      have hZeq := ih (le_of_lt hi1)
      obtain ⟨r₁, hr₁, s₁, hs₁, _, _, hZ₁⟩ := h₁.2.2.2.2.2.2 i hi1
      obtain ⟨r₂, hr₂, s₂, hs₂, _, _, hZ₂⟩ := h₂.2.2.2.2.2.2 i hi2
      exact (four_mul_add_bits_inj hr₁ hs₁ hr₂ hs₂ ((hZ₁.symm.trans hZeq).trans hZ₂)).1
  have hz2_L1 : beta c₂ d₂ (3 * L₁ + 2) = 0 := (hfwd L₁ (le_refl L₁)).symm.trans h₁.2.2.2.2.2.1
  obtain ⟨ha2_L1, hb2_L1⟩ := bPairBodyV_zero_tail_z h₂ hL hz2_L1
  have hbwd : ∀ k : V, k ≤ L₁ →
      beta c₁ d₁ (3 * (L₁ - k)) = beta c₂ d₂ (3 * (L₁ - k)) ∧
      beta c₁ d₁ (3 * (L₁ - k) + 1) = beta c₂ d₂ (3 * (L₁ - k) + 1) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simpa using ⟨h₁.2.2.2.1.trans ha2_L1.symm, h₁.2.2.2.2.1.trans hb2_L1.symm⟩
    | succ k ih =>
      intro hle
      have hk_lt : k < L₁ := lt_iff_succ_le.mpr hle
      obtain ⟨ihA, ihB⟩ := ih (le_of_lt hk_lt)
      set j : V := L₁ - (k + 1)
      have hj_succ : j + 1 = L₁ - k := by
        have h1 : (L₁ - (k + 1)) + (k + 1) = L₁ := sub_add_self_of_le hle
        have h2 : (L₁ - k) + k = L₁ := sub_add_self_of_le (le_of_lt hk_lt)
        exact add_right_cancel (by
          calc (L₁ - (k + 1) + 1) + k = (L₁ - (k + 1)) + (k + 1) := by ring
            _ = L₁ := h1
            _ = (L₁ - k) + k := h2.symm)
      have hj_lt1 : j < L₁ := lt_iff_succ_le.mpr (by rw [hj_succ]; exact sub_le_self L₁ k)
      have hj_lt2 : j < L₂ := lt_of_lt_of_le hj_lt1 hL
      have hZeq := hfwd j (le_of_lt hj_lt1)
      obtain ⟨r₁, hr₁, s₁, hs₁, hA₁, hB₁, hZ₁⟩ := h₁.2.2.2.2.2.2 j hj_lt1
      obtain ⟨r₂, hr₂, s₂, hs₂, hA₂, hB₂, hZ₂⟩ := h₂.2.2.2.2.2.2 j hj_lt2
      obtain ⟨_, hr, hs⟩ := four_mul_add_bits_inj hr₁ hs₁ hr₂ hs₂ ((hZ₁.symm.trans hZeq).trans hZ₂)
      exact ⟨by rw [hA₁, hA₂, hj_succ, ihA, hr], by rw [hB₁, hB₂, hj_succ, ihB, hs]⟩
  have h0 := hbwd L₁ (le_refl L₁)
  simp only [tsub_self, mul_zero, zero_add] at h0
  exact ⟨(h₁.1.symm.trans h0.1).trans h₂.1, (h₁.2.1.symm.trans h0.2).trans h₂.2.1⟩

/-- Injectivity of `BPairRelV` in `𝗜𝚺₁`. -/
theorem BPairRelV_inj {a₁ b₁ a₂ b₂ z : V}
    (h₁ : BPairRelV a₁ b₁ z) (h₂ : BPairRelV a₂ b₂ z) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨c₁, d₁, L₁, hb₁⟩
  rcases h₂ with ⟨c₂, d₂, L₂, hb₂⟩
  rcases le_total L₁ L₂ with hle | hle
  · exact bPairBodyV_inj_le hle hb₁ hb₂
  · have h := bPairBodyV_inj_le hle hb₂ hb₁
    exact ⟨h.1.symm, h.2.symm⟩

/-- Both inputs of `BPairRelV` are `≤` the paired output in `𝗜𝚺₁`. -/
theorem BPairRelV_le {a b z : V} (h : BPairRelV a b z) : a ≤ z ∧ b ≤ z := by
  rcases h with ⟨c, d, L, hb⟩
  have hbwd : ∀ k : V, k ≤ L →
      beta c d (3 * (L - k)) ≤ beta c d (3 * (L - k) + 2) ∧
      beta c d (3 * (L - k) + 1) ≤ beta c d (3 * (L - k) + 2) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _; simp only [tsub_zero]
      rw [hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1]
      exact ⟨le_refl 0, le_refl 0⟩
    | succ k ih =>
      intro hle
      have hk_lt : k < L := lt_iff_succ_le.mpr hle
      obtain ⟨ihA, ihB⟩ := ih (le_of_lt hk_lt)
      set j : V := L - (k + 1)
      have hj_succ : j + 1 = L - k := by
        have h1 : (L - (k + 1)) + (k + 1) = L := sub_add_self_of_le hle
        have h2 : (L - k) + k = L := sub_add_self_of_le (le_of_lt hk_lt)
        exact add_right_cancel (by
          calc (L - (k + 1) + 1) + k = (L - (k + 1)) + (k + 1) := by ring
            _ = L := h1
            _ = (L - k) + k := h2.symm)
      have hj_lt : j < L := lt_iff_succ_le.mpr (by rw [hj_succ]; exact sub_le_self L k)
      obtain ⟨r, _, s, _, hA, hB, hZ⟩ := hb.2.2.2.2.2.2 j hj_lt
      rw [hA, hB, hZ, hj_succ]
      have h24 : 2 * beta c d (3 * (L - k) + 2) ≤ 4 * beta c d (3 * (L - k) + 2) :=
        mul_le_mul_right (by norm_num)
      have hs2s : s ≤ 2 * s := by
        calc s = 1 * s := (one_mul s).symm
          _ ≤ 2 * s := mul_le_mul_right (by norm_num)
      refine ⟨?_, ?_⟩
      · calc 2 * beta c d (3 * (L - k)) + r
            ≤ 2 * beta c d (3 * (L - k) + 2) + r := add_le_add (mul_le_mul_left ihA) (le_refl r)
          _ ≤ 4 * beta c d (3 * (L - k) + 2) + r := add_le_add h24 (le_refl r)
          _ ≤ (4 * beta c d (3 * (L - k) + 2) + 2 * s) + r := add_le_add le_self_add (le_refl r)
      · calc 2 * beta c d (3 * (L - k) + 1) + s
            ≤ 2 * beta c d (3 * (L - k) + 2) + s := add_le_add (mul_le_mul_left ihB) (le_refl s)
          _ ≤ 4 * beta c d (3 * (L - k) + 2) + 2 * s := add_le_add h24 hs2s
          _ ≤ (4 * beta c d (3 * (L - k) + 2) + 2 * s) + r := le_self_add
  have h0 := hbwd L (le_refl L)
  simp only [tsub_self, mul_zero, zero_add] at h0
  rwa [hb.1, hb.2.1, hb.2.2.1] at h0

theorem BPairRelV_zero : BPairRelV (0 : V) 0 0 := by
  refine ⟨0, 1, 0, ?_⟩
  simp [BPairBodyV, beta]

theorem BPairRelV_step {a b z r s : V} (hr : r < 2) (hs : s < 2)
    (h : BPairRelV a b z) :
    BPairRelV (2 * a + r) (2 * b + s) (4 * z + 2 * s + r) := by
  rcases h with ⟨c₀, d₀, L, hb⟩
  obtain ⟨c, d, h0, h1, h2, hshift⟩ :=
    crt_beta_prepend3 c₀ d₀ L (2 * a + r) (2 * b + s) (4 * z + 2 * s + r)
  refine ⟨c, d, L + 1, h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · have hlt : 3 * L < 3 * (L + 1) := by
      rw [mul_add, mul_one]; exact lt_add_of_pos_right _ (by norm_num)
    have hidx : 3 * (L + 1) = 3 * L + 3 := by ring
    rw [hidx, hshift _ hlt]; exact hb.2.2.2.1
  · have hlt : 3 * L + 1 < 3 * (L + 1) := by
      rw [mul_add, mul_one]; exact add_lt_add_of_le_of_lt (le_refl _) (by norm_num)
    have hidx : 3 * (L + 1) + 1 = (3 * L + 1) + 3 := by ring
    rw [hidx, hshift _ hlt]; exact hb.2.2.2.2.1
  · have hlt : 3 * L + 2 < 3 * (L + 1) := by
      rw [mul_add, mul_one]; exact add_lt_add_of_le_of_lt (le_refl _) (by norm_num)
    have hidx : 3 * (L + 1) + 2 = (3 * L + 2) + 3 := by ring
    rw [hidx, hshift _ hlt]; exact hb.2.2.2.2.2.1
  · intro i hi
    rcases eq_zero_or_pos i with rfl | hipos
    · have h0lt : (0 : V) < 3 * (L + 1) := mul_pos (by norm_num) (by simp)
      have h1lt : (1 : V) < 3 * (L + 1) := by
        rw [mul_add, mul_one]; exact lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self
      have h2lt : (2 : V) < 3 * (L + 1) := by
        rw [mul_add, mul_one]; exact lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self
      refine ⟨r, hr, s, hs, ?_, ?_, ?_⟩
      · simp only [mul_zero, zero_add, mul_one, h0]
        have := hshift 0 h0lt; simp only [zero_add] at this
        rw [this, hb.1]
      · simp only [mul_zero, zero_add, mul_one, h1]
        have := hshift 1 h1lt; rw [show (1 : V) + 3 = 3 + 1 by ring] at this
        rw [this, hb.2.1]
      · simp only [mul_zero, zero_add, mul_one, h2]
        have := hshift 2 h2lt; rw [show (2 : V) + 3 = 3 + 2 by ring] at this
        rw [this, hb.2.2.1]
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos hipos
      have hjL : j < L := lt_of_add_lt_add_right (a := 1) hi
      have h3j0 : 3 * j < 3 * (L + 1) :=
        lt_trans (mul_lt_mul_of_pos_left hjL (by norm_num))
          (by rw [mul_add, mul_one]; exact lt_add_of_pos_right _ (by norm_num))
      have h3j1 : 3 * j + 1 < 3 * (L + 1) := by
        have hle : 3 * j + 3 ≤ 3 * L := by
          calc 3 * j + 3 = 3 * (j + 1) := by ring
            _ ≤ 3 * L := mul_le_mul_left (lt_iff_succ_le.mp hjL)
        exact lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl _) (by norm_num : (1 : V) < 3))
          (le_trans hle (by rw [mul_add, mul_one]; exact le_self_add))
      have h3j2 : 3 * j + 2 < 3 * (L + 1) := by
        have hle : 3 * j + 3 ≤ 3 * L := by
          calc 3 * j + 3 = 3 * (j + 1) := by ring
            _ ≤ 3 * L := mul_le_mul_left (lt_iff_succ_le.mp hjL)
        exact lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl _) (by norm_num : (2 : V) < 3))
          (le_trans hle (by rw [mul_add, mul_one]; exact le_self_add))
      have h3j10 : 3 * (j + 1) < 3 * (L + 1) := by
        have : j + 1 ≤ L := lt_iff_succ_le.mp hjL
        calc 3 * (j + 1) ≤ 3 * L := mul_le_mul_left this
          _ < 3 * L + 3 := lt_add_of_pos_right _ (by norm_num)
          _ = 3 * (L + 1) := by ring
      have h3j11 : 3 * (j + 1) + 1 < 3 * (L + 1) := by
        have : j + 1 ≤ L := lt_iff_succ_le.mp hjL
        calc 3 * (j + 1) + 1 ≤ 3 * L + 1 := add_le_add (mul_le_mul_left this) (le_refl 1)
          _ < 3 * L + 3 := add_lt_add_of_le_of_lt (le_refl _) (by norm_num)
          _ = 3 * (L + 1) := by ring
      have h3j12 : 3 * (j + 1) + 2 < 3 * (L + 1) := by
        have : j + 1 ≤ L := lt_iff_succ_le.mp hjL
        calc 3 * (j + 1) + 2 ≤ 3 * L + 2 := add_le_add (mul_le_mul_left this) (le_refl 2)
          _ < 3 * L + 3 := add_lt_add_of_le_of_lt (le_refl _) (by norm_num)
          _ = 3 * (L + 1) := by ring
      obtain ⟨r', hr', s', hs', hA, hB, hZ⟩ := hb.2.2.2.2.2.2 j hjL
      refine ⟨r', hr', s', hs', ?_, ?_, ?_⟩
      · rw [show 3 * (j + 1) = 3 * j + 3 by ring,
          show 3 * (j + 1 + 1) = 3 * (j + 1) + 3 by ring,
          hshift _ h3j0, hshift _ h3j10]; exact hA
      · rw [show 3 * (j + 1) + 1 = (3 * j + 1) + 3 by ring,
          show 3 * (j + 1 + 1) + 1 = (3 * (j + 1) + 1) + 3 by ring,
          hshift _ h3j1, hshift _ h3j11]; exact hB
      · rw [show 3 * (j + 1) + 2 = (3 * j + 2) + 3 by ring,
          show 3 * (j + 1 + 1) + 2 = (3 * (j + 1) + 2) + 3 by ring,
          hshift _ h3j2, hshift _ h3j12]; exact hZ

/-- Existence of `BPairRelV` for all `a, b` in any model `V` of `𝗜𝚺₁`. -/
theorem BPairRelV_exists (a b : V) : ∃ z : V, BPairRelV a b z := by
  suffices h : ∀ s : V, ∀ a ≤ s, ∀ b ≤ s, a + b = s → ∃ z : V, BPairRelV a b z from
    h (a + b) a le_self_add b le_add_self rfl
  intro s
  induction s using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind s ih =>
    intro a _ b _ hs
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      exact ⟨0, BPairRelV_zero⟩
    · have hs_pos : 0 < s := by
        rcases eq_zero_or_pos s with rfl | hpos
        · exact (h0 (add_eq_zero.mp hs)).elim
        · exact hpos
      have hdiva : 2 * (a / 2) + a % 2 = a := div_add_mod a 2
      have hdivb : 2 * (b / 2) + b % 2 = b := div_add_mod b 2
      have hsum_lt : a / 2 + b / 2 < s := by
        have h2le : 2 * (a / 2 + b / 2) ≤ s := by
          calc 2 * (a / 2 + b / 2) = 2 * (a / 2) + 2 * (b / 2) := mul_add 2 _ _
            _ ≤ (2 * (a / 2) + a % 2) + (2 * (b / 2) + b % 2) :=
                add_le_add le_self_add le_self_add
            _ = a + b := by rw [hdiva, hdivb]
            _ = s := hs
        have hpos_or : a / 2 + b / 2 = 0 ∨ 0 < a / 2 + b / 2 := eq_zero_or_pos _
        rcases hpos_or with hzero | hpos
        · rwa [hzero]
        · calc a / 2 + b / 2 < (a / 2 + b / 2) + (a / 2 + b / 2) := lt_add_of_pos_right _ hpos
            _ = 2 * (a / 2 + b / 2) := by rw [two_mul]
            _ ≤ s := h2le
      obtain ⟨z', hz'⟩ := ih (a / 2 + b / 2) hsum_lt (a / 2) le_self_add (b / 2) le_add_self rfl
      have hstep := BPairRelV_step (mod_lt a (by norm_num)) (mod_lt b (by norm_num)) hz'
      rw [hdiva, hdivb] at hstep
      exact ⟨4 * z' + 2 * (b % 2) + a % 2, hstep⟩

end BPairTheory

/-- Exact standard-model characterization of `BPairRelV` on `ℕ`. -/
theorem BPairRelV_nat (a b z : ℕ) : BPairRelV (V := ℕ) a b z ↔ z = bPair a b := by
  have hex : BPairRelV (V := ℕ) a b (bPair a b) := by
    induction hn : a + b using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simpa using (BPairRelV_zero (V := ℕ))
      · have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
        have hst := BPairRelV_step (V := ℕ)
          (show (a % 2 : ℕ) < 2 by omega) (show (b % 2 : ℕ) < 2 by omega) hih
        have hbp : bPair a b = 4 * bPair (a / 2) (b / 2) + 2 * (b % 2) + (a % 2) := by
          rw [bPair]; simp [h0]
        have ha : 2 * (a / 2) + a % 2 = a := by omega
        have hb : 2 * (b / 2) + b % 2 = b := by omega
        simp only [foundation_ofNat_nat] at hst
        rwa [ha, hb, ← hbp] at hst
  exact ⟨fun h => BPairRelV_unique h hex, fun h => h ▸ hex⟩

/-- Standard lifting: `BPairRelV (a : V) (b : V) (bPair a b : V)` holds in every model of `𝗜𝚺₁`. -/
theorem BPairRelV_cast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : ℕ) :
    BPairRelV (V := V) (a : V) (b : V) (bPair a b : V) := by
  obtain ⟨c, d, L, hb⟩ := (BPairRelV_nat a b (bPair a b)).mpr rfl
  have hevNat := (bPairBodyAST_eval (V := ℕ) c d L a b (bPair a b)).mpr hb
  have hevV := (SmallD0.eval_cast_iff (V := V) bPairBodyAST ![c, d, L, a, b, bPair a b]).mpr hevNat
  have hvec : (fun i : Fin 6 => (![c, d, L, a, b, bPair a b] i : V)) =
      ![(c : V), (d : V), (L : V), (a : V), (b : V), (bPair a b : V)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, bPairBodyAST_eval] at hevV
  exact ⟨(c : V), (d : V), (L : V), hevV⟩

/-- `𝗜𝚺₁` base axiom for `bPairSemi(0, 0, 0)`. -/
theorem isigma1_bPair_zero :
    𝗜𝚺₁ ⊢ Semiformula.subst bPairSemi ![bnum 0, bnum 0, bnum 0] := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  change V ⊧/![] (Rew.subst ![bnum 0, bnum 0, bnum 0] ▹ bPairSemi)
  simp only [Semiformula.Evalb, Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar]
  have hv : (fun i : Fin 3 => Semiterm.val (M := V) ![] Empty.elim (![bnum 0, bnum 0, bnum 0] i)) =
      ![(0 : V), 0, 0] := by
    funext i; fin_cases i <;> exact bnumAux_val 0 ![] Empty.elim
  have hemp : (fun x : Empty => Semiterm.val (M := V) ![] Empty.elim
      ((Rew.subst ![bnum 0, bnum 0, bnum 0]) &x)) = Empty.elim := funext fun x => x.elim
  rw [hv, hemp]
  exact (bPairSemi_eval (V := V) 0 0 0).mpr BPairRelV_zero

/-- Closed universal step sentence for `bPairSemi` with bit pair `(r, s) : Fin 2 × Fin 2`:
`∀ a b z, bPairSemi(a, b, z) 🡒 bPairSemi(2*a + r, 2*b + s, 2*(2*z + s) + r)`. -/
def bPairStepSent (r s : Fin 2) : ArithmeticSentence :=
  let two : ArithTerm 3 := tAdd tOne tOne
  ∀¹ (∀¹ (∀¹ (
    (Semiformula.subst bPairSemi ![(#2 : ArithTerm 3), #1, #0]) 🡒
    (Semiformula.subst bPairSemi
      ![tAdd (tMul two #2) (tNum r.val),
        tAdd (tMul two #1) (tNum s.val),
        tAdd (tMul two (tAdd (tMul two #0) (tNum s.val))) (tNum r.val)]))))

theorem bpRank_bPairStepSent (r s : Fin 2) : bpRank (bPairStepSent r s) ≤ 3 := by
  have hb := bpRanks_bPairSemi
  have h1 : sigRank (Semiformula.subst bPairSemi ![(#2 : ArithTerm 3), #1, #0]) ≤ 1 ∧
      piRank (Semiformula.subst bPairSemi ![(#2 : ArithTerm 3), #1, #0]) ≤ 2 := by
    simpa [sigRank, piRank, Semiformula.subst, Rewriting.subst, bpRanks_rew] using hb
  have h2 : sigRank (Semiformula.subst bPairSemi
        ![tAdd (tMul (tAdd tOne tOne) (#2 : ArithTerm 3)) (tNum r.val),
          tAdd (tMul (tAdd tOne tOne) #1) (tNum s.val),
          tAdd (tMul (tAdd tOne tOne) (tAdd (tMul (tAdd tOne tOne) #0) (tNum s.val))) (tNum r.val)]) ≤ 1 ∧
      piRank (Semiformula.subst bPairSemi
        ![tAdd (tMul (tAdd tOne tOne) (#2 : ArithTerm 3)) (tNum r.val),
          tAdd (tMul (tAdd tOne tOne) #1) (tNum s.val),
          tAdd (tMul (tAdd tOne tOne) (tAdd (tMul (tAdd tOne tOne) #0) (tNum s.val))) (tNum r.val)]) ≤ 2 := by
    simpa [sigRank, piRank, Semiformula.subst, Rewriting.subst, bpRanks_rew] using hb
  have himp := bpRanks_imp_le (s := 2) (p := 2) ⟨h1.2, by omega⟩ ⟨by omega, h2.2⟩
  have ha1 := bpRanks_all_le (k := 2) (by decide) himp.2
  have ha2 := bpRanks_all_le (k := 2) (by decide) ha1.2
  have ha3 := bpRanks_all_le (k := 2) (by decide) ha2.2
  exact max_le ha3.1 (ha3.2.trans (by decide))

/-- `𝗜𝚺₁` binary step axiom for `bPairSemi`, enabling strict degree-1 `O(log₂ a + log₂ b)`
derivation of `bPairSemi(bnum a, bnum b, bnum (bPair a b))`. -/
theorem isigma1_bPair_step (r s : Fin 2) : 𝗜𝚺₁ ⊢ bPairStepSent r s := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  change V ⊧/![] (bPairStepSent r s)
  simp only [bPairStepSent, Semiformula.Evalb, Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply, Semiformula.subst, Rewriting.subst,
    Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar]
  intro a b z hpre
  have hemp : ∀ (v : Fin 3 → ArithTerm 3),
      (fun x : Empty => Semiterm.val (M := V) (z :> b :> a :> ![]) Empty.elim ((Rew.subst v) &x)) =
      Empty.elim := fun _ => funext fun x => x.elim
  have hv1 : (fun i : Fin 3 => Semiterm.val (M := V) (z :> b :> a :> ![]) Empty.elim
      (![(#2 : ArithTerm 3), #1, #0] i)) = ![a, b, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : BPairRelV a b z := by
    rw [hv1, hemp] at hpre
    exact (bPairSemi_eval (V := V) a b z).mp hpre
  have hhr : (r.val : V) < 2 := by exact_mod_cast r.isLt
  have hhs : (s.val : V) < 2 := by exact_mod_cast s.isLt
  have hstep := BPairRelV_step hhr hhs h1
  have hv2 : (fun i : Fin 3 => Semiterm.val (M := V) (z :> b :> a :> ![]) Empty.elim
      (![tAdd (tMul (tAdd tOne tOne) (#2 : ArithTerm 3)) (tNum r.val),
         tAdd (tMul (tAdd tOne tOne) #1) (tNum s.val),
         tAdd (tMul (tAdd tOne tOne) (tAdd (tMul (tAdd tOne tOne) #0) (tNum s.val))) (tNum r.val)] i)) =
      ![2 * a + (r.val : V), 2 * b + (s.val : V), 4 * z + 2 * (s.val : V) + (r.val : V)] := by
    funext i; fin_cases i
    · change (tAdd (tMul (tAdd tOne tOne) (#2 : ArithTerm 3)) (tNum r.val)).valb (z :> b :> a :> ![]) = _
      simp [one_add_one_eq_two]
    · change (tAdd (tMul (tAdd tOne tOne) (#1 : ArithTerm 3)) (tNum s.val)).valb (z :> b :> a :> ![]) = _
      simp [one_add_one_eq_two]
    · change (tAdd (tMul (tAdd tOne tOne) (tAdd (tMul (tAdd tOne tOne) (#0 : ArithTerm 3)) (tNum s.val))) (tNum r.val)).valb (z :> b :> a :> ![]) = _
      simp [one_add_one_eq_two]; ring
  rw [hv2, hemp]
  exact (bPairSemi_eval (V := V) _ _ _).mpr hstep

end BPairArith

/-! ### 2. Open-source program AST (`AgentRef`, `HypTemplate`, `Prog3`) and its coding -/

section Prog3AST

open Encodable Denumerable
open Nat.Partrec (Code)

/-- A player named inside a hypothesis: the program itself, its opponent, or a fixed program
given by its code. -/
inductive AgentRef : Type
  | self
  | opp
  | fixed (progCode : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Hypotheses a program may search a proof of: `Plays(player, opponent, act)` and its Boolean
combinations. -/
inductive HypTemplate : Type
  | plays (player opponent : AgentRef) (act : Action3)
  | not (h : HypTemplate)
  | and (h₁ h₂ : HypTemplate)
  deriving DecidableEq, Repr, Inhabited

namespace HypTemplate

/-- Disjunction, by De Morgan. -/
abbrev or (h₁ h₂ : HypTemplate) : HypTemplate := .not (.and (.not h₁) (.not h₂))

/-- Implication `h₁ → h₂`. -/
abbrev imp (h₁ h₂ : HypTemplate) : HypTemplate := .not (.and h₁ (.not h₂))

end HypTemplate

/-- Open-source three-action programs: constants, a test of the opponent's source for equality
with a fixed program, and bounded proof search in `𝗣𝗔` or in `𝗜𝚺₁`. -/
inductive Prog3 : Type
  | const (a : Action3)
  | eqOpp (target : Prog3) (th el : Prog3)
  | searchPA (k : ℕ) (hyp : HypTemplate) (th el : Prog3)
  | searchISigma1 (k : ℕ) (hyp : HypTemplate) (th el : Prog3)
  deriving DecidableEq, Repr, Inhabited

/-- `C ↦ 0, D ↦ 1, E ↦ 2`. -/
def encodeAction3 : Action3 → ℕ
  | .C => 0
  | .D => 1
  | .E => 2

def decodeAction3 : ℕ → Action3
  | 0 => .C
  | 1 => .D
  | _ => .E

@[simp] theorem decodeAction3_encode (a : Action3) : decodeAction3 (encodeAction3 a) = a := by
  cases a <;> rfl

theorem encodeAction3_lt (a : Action3) : encodeAction3 a < 3 := by
  cases a <;> decide

theorem encodeAction3_decode {n : ℕ} (h : n < 3) : encodeAction3 (decodeAction3 n) = n := by
  rcases n with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · omega

theorem encodeAction3_injective : Function.Injective encodeAction3 := fun a b h => by
  simpa using congrArg decodeAction3 h

/-- `self ↦ 0, opp ↦ 1, fixed c ↦ c + 2`. -/
def encodeAgentRef : AgentRef → ℕ
  | .self => 0
  | .opp => 1
  | .fixed c => c + 2

def decodeAgentRef : ℕ → AgentRef
  | 0 => .self
  | 1 => .opp
  | n + 2 => .fixed n

@[simp] theorem decodeAgentRef_encode (r : AgentRef) : decodeAgentRef (encodeAgentRef r) = r := by
  cases r <;> rfl

@[simp] theorem encodeAgentRef_decode (n : ℕ) : encodeAgentRef (decodeAgentRef n) = n := by
  rcases n with _ | _ | n <;> rfl

theorem encodeAgentRef_injective : Function.Injective encodeAgentRef := fun a b h => by
  simpa using congrArg decodeAgentRef h

/-- The program code an `AgentRef` denotes, given the codes of the program and its opponent. -/
def AgentRef.resolve (self opp : ℕ) : AgentRef → ℕ
  | .self => self
  | .opp => opp
  | .fixed c => c

/-- Injective code of a hypothesis; never `0`. -/
def encodeHyp : HypTemplate → ℕ
  | .plays r₁ r₂ a => bPair (encodeAction3 a + 1) (bPair (encodeAgentRef r₁) (encodeAgentRef r₂))
  | .not h => bPair 4 (encodeHyp h)
  | .and h₁ h₂ => bPair 5 (bPair (encodeHyp h₁) (encodeHyp h₂))

theorem encodeHyp_pos (h : HypTemplate) : 0 < encodeHyp h := by
  cases h with
  | plays r₁ r₂ a => exact lt_of_lt_of_le (Nat.succ_pos _) (le_bPair_left _ _)
  | not h => exact lt_of_lt_of_le (by decide) (le_bPair_left 4 _)
  | and h₁ h₂ => exact lt_of_lt_of_le (by decide) (le_bPair_left 5 _)

theorem encodeHyp_injective : Function.Injective encodeHyp := by
  intro h
  induction h with
  | plays r₁ r₂ a =>
    intro g heq
    cases g with
    | plays s₁ s₂ b =>
      obtain ⟨ha, hr⟩ := bPair_inj heq
      obtain ⟨h1, h2⟩ := bPair_inj hr
      rw [encodeAgentRef_injective h1, encodeAgentRef_injective h2,
        encodeAction3_injective (Nat.succ_injective ha)]
    | not g => have := (bPair_inj heq).1; have := encodeAction3_lt a; omega
    | and g₁ g₂ => have := (bPair_inj heq).1; have := encodeAction3_lt a; omega
  | not h ih =>
    intro g heq
    cases g with
    | plays s₁ s₂ b => have := (bPair_inj heq).1; have := encodeAction3_lt b; omega
    | not g => rw [ih (bPair_inj heq).2]
    | and g₁ g₂ => have := (bPair_inj heq).1; omega
  | and h₁ h₂ ih₁ ih₂ =>
    intro g heq
    cases g with
    | plays s₁ s₂ b => have := (bPair_inj heq).1; have := encodeAction3_lt b; omega
    | not g => have := (bPair_inj heq).1; omega
    | and g₁ g₂ =>
      obtain ⟨e1, e2⟩ := bPair_inj (bPair_inj heq).2
      rw [ih₁ e1, ih₂ e2]

/-- Injective code of a program. -/
def encodeProg3 : Prog3 → ℕ
  | .const a => 4 * encodeAction3 a
  | .eqOpp t th el => 4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1
  | .searchPA k hyp th el =>
      4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2
  | .searchISigma1 k hyp th el =>
      4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3

/-- Name a concrete program inside a hypothesis. -/
def AgentRef.prog (p : Prog3) : AgentRef := .fixed (encodeProg3 p)

theorem encodeProg3_injective : Function.Injective encodeProg3 := by
  intro p
  induction p with
  | const a =>
    intro p' heq
    cases p' <;> simp only [encodeProg3] at heq
    · exact congrArg Prog3.const (encodeAction3_injective (by omega))
    all_goals omega
  | eqOpp t th el iht ihth ihel =>
    intro p' heq
    cases p' <;> simp only [encodeProg3] at heq
    · omega
    · obtain ⟨h1, h2⟩ := bPair_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        (Nat.add_right_cancel heq))
      obtain ⟨h3, h4⟩ := bPair_inj h2
      rw [iht h1, ihth h3, ihel h4]
    all_goals omega
  | searchPA k hyp th el ihth ihel =>
    intro p' heq
    cases p' <;> simp only [encodeProg3] at heq
    · omega
    · omega
    · obtain ⟨h1, h2⟩ := bPair_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        (Nat.add_right_cancel heq))
      obtain ⟨h3, h4⟩ := bPair_inj h2
      obtain ⟨h5, h6⟩ := bPair_inj h4
      rw [h1, encodeHyp_injective h3, ihth h5, ihel h6]
    · omega
  | searchISigma1 k hyp th el ihth ihel =>
    intro p' heq
    cases p' <;> simp only [encodeProg3] at heq
    · omega
    · omega
    · omega
    · obtain ⟨h1, h2⟩ := bPair_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        (Nat.add_right_cancel heq))
      obtain ⟨h3, h4⟩ := bPair_inj h2
      obtain ⟨h5, h6⟩ := bPair_inj h4
      rw [h1, encodeHyp_injective h3, ihth h5, ihel h6]

/-! #### 2.1 Benchmark agents and the size of their codes -/

/-- `DUPOC(k)`: cooperate iff `𝗣𝗔` proves within `k` that the opponent cooperates back. -/
def dupocPA (k : ℕ) : Prog3 :=
  .searchPA k (.plays .opp .self .C) (.const .C) (.const .D)

/-- `EUPOD(k)`: defect iff `𝗣𝗔` proves within `k` that the opponent defects back; else encroach. -/
def eupodPA (k : ℕ) : Prog3 :=
  .searchPA k (.plays .opp .self .D) (.const .D) (.const .E)

/-- Single-theory `CDEBot(k)`: both searches in `𝗣𝗔`. -/
def naiveCDEPA (k : ℕ) : Prog3 :=
  .searchPA k (.plays .opp .self .C) (.const .C) (eupodPA k)

/-- Stratified `CDEBot(k)`: the cooperation search in `𝗜𝚺₁`, the defection search in `𝗣𝗔`. -/
def stratifiedCDEPA (k : ℕ) : Prog3 :=
  .searchISigma1 k (.plays .opp .self .C) (.const .C) (eupodPA k)

lemma log2_four_mul_add_le (x r : ℕ) (hr : r < 4) : Nat.log2 (4 * x + r) ≤ Nat.log2 x + 3 := by
  have hlt : 4 * x + r < 2 ^ (Nat.log2 x + 3) := by
    have hx : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    rw [show Nat.log2 x + 3 = (Nat.log2 x + 1) + 2 by omega, pow_add]
    omega
  by_cases h0 : 4 * x + r = 0
  · simp [h0]
  · have := (Nat.log2_lt h0).mpr hlt
    omega

/-- The code of a search node is linear in the bit lengths of its parts. -/
lemma log2_searchCode_le (k hc th el r : ℕ) (hr : r < 4) :
    Nat.log2 (4 * bPair k (bPair hc (bPair th el)) + r) ≤
      2 * Nat.log2 k + 4 * Nat.log2 hc + 8 * Nat.log2 th + 8 * Nat.log2 el + 10 := by
  have h1 := log2_four_mul_add_le (bPair k (bPair hc (bPair th el))) r hr
  have h2 := log2_bPair_le k (bPair hc (bPair th el))
  have h3 := log2_bPair_le hc (bPair th el)
  have h4 := log2_bPair_le th el
  omega

/-- Code-size constant shared by the four agents. -/
def agentCodeConst (hyp : HypTemplate) (th el : Prog3) : ℕ :=
  4 * Nat.log2 (encodeHyp hyp) + 8 * Nat.log2 (encodeProg3 th) + 8 * Nat.log2 (encodeProg3 el) + 10

lemma log2_encodeProg3_dupoc_le (k : ℕ) :
    Nat.log2 (encodeProg3 (dupocPA k)) ≤
      agentCodeConst (.plays .opp .self .C) (.const .C) (.const .D) + 2 * Nat.log2 k := by
  have := log2_searchCode_le k (encodeHyp (.plays .opp .self .C)) (encodeProg3 (.const .C))
    (encodeProg3 (.const .D)) 2 (by decide)
  simp only [dupocPA, encodeProg3, agentCodeConst] at this ⊢
  omega

lemma log2_encodeProg3_eupod_le (k : ℕ) :
    Nat.log2 (encodeProg3 (eupodPA k)) ≤
      agentCodeConst (.plays .opp .self .D) (.const .D) (.const .E) + 2 * Nat.log2 k := by
  have := log2_searchCode_le k (encodeHyp (.plays .opp .self .D)) (encodeProg3 (.const .D))
    (encodeProg3 (.const .E)) 2 (by decide)
  simp only [eupodPA, encodeProg3, agentCodeConst] at this ⊢
  omega

theorem log2_encodeProg3_dupoc :
    ∃ C D, ∀ k, Nat.log2 (encodeProg3 (dupocPA k)) ≤ C + D * Nat.log2 k :=
  ⟨_, 2, log2_encodeProg3_dupoc_le⟩

theorem log2_encodeProg3_eupod :
    ∃ C D, ∀ k, Nat.log2 (encodeProg3 (eupodPA k)) ≤ C + D * Nat.log2 k :=
  ⟨_, 2, log2_encodeProg3_eupod_le⟩

theorem log2_encodeProg3_naiveCDE :
    ∃ C D, ∀ k, Nat.log2 (encodeProg3 (naiveCDEPA k)) ≤ C + D * Nat.log2 k := by
  refine ⟨4 * Nat.log2 (encodeHyp (.plays .opp .self .C)) +
    8 * Nat.log2 (encodeProg3 (.const .C)) +
    8 * agentCodeConst (.plays .opp .self .D) (.const .D) (.const .E) + 10, 18, fun k => ?_⟩
  have h1 := log2_searchCode_le k (encodeHyp (.plays .opp .self .C)) (encodeProg3 (.const .C))
    (encodeProg3 (eupodPA k)) 2 (by decide)
  have h2 := log2_encodeProg3_eupod_le k
  simp only [naiveCDEPA, encodeProg3] at h1 ⊢
  omega

theorem log2_encodeProg3_stratifiedCDE :
    ∃ C D, ∀ k, Nat.log2 (encodeProg3 (stratifiedCDEPA k)) ≤ C + D * Nat.log2 k := by
  refine ⟨4 * Nat.log2 (encodeHyp (.plays .opp .self .C)) +
    8 * Nat.log2 (encodeProg3 (.const .C)) +
    8 * agentCodeConst (.plays .opp .self .D) (.const .D) (.const .E) + 10, 18, fun k => ?_⟩
  have h1 := log2_searchCode_le k (encodeHyp (.plays .opp .self .C)) (encodeProg3 (.const .C))
    (encodeProg3 (eupodPA k)) 3 (by decide)
  have h2 := log2_encodeProg3_eupod_le k
  simp only [stratifiedCDEPA, encodeProg3] at h1 ⊢
  omega

end Prog3AST

/-! #### 2.2 `Primcodable` instances -/

section Prog3Coding

open Encodable Denumerable
open Nat.Partrec (Code)

/-- A type that is a primitive recursive retract of `ℕ` is `Primcodable`. -/
@[instance_reducible] private def retractPrimcodable {α : Type} (pack : α → ℕ) (unpack : ℕ → α)
    (hk : ∀ a, unpack (pack a) = a) (hp : Primrec fun n => pack (unpack n)) : Primcodable α :=
  let e : Encodable α := ⟨pack, fun n => some (unpack n), fun a => congrArg some (hk a)⟩
  { __ := e, prim := Nat.Primrec.succ.comp (Primrec.nat_iff.mp hp) }

instance : Primcodable Action3 :=
  Primcodable.ofEquiv (Fin 3)
    { toFun := fun a => ⟨encodeAction3 a, encodeAction3_lt a⟩
      invFun := fun i => decodeAction3 i.val
      left_inv := decodeAction3_encode
      right_inv := fun i => by fin_cases i <;> rfl }

instance : Primcodable AgentRef :=
  Primcodable.ofEquiv ℕ
    { toFun := encodeAgentRef
      invFun := decodeAgentRef
      left_inv := decodeAgentRef_encode
      right_inv := encodeAgentRef_decode }

lemma encodeAction3_decode_eq_min (n : ℕ) : encodeAction3 (decodeAction3 n) = min n 2 := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · simp [decodeAction3, encodeAction3]

private def hypToCode : HypTemplate → Code
  | .plays r₁ r₂ a =>
      .rfind' (ofNat Code (Nat.pair (encodeAgentRef r₁)
        (Nat.pair (encodeAgentRef r₂) (encodeAction3 a))))
  | .not h => .comp .zero (hypToCode h)
  | .and h₁ h₂ => .pair (hypToCode h₁) (hypToCode h₂)

private def hypOfCode (c : Code) : HypTemplate :=
  c.recOn default default default default
    (fun _ _ s t => .and s t)
    (fun _ _ _ t => .not t)
    (fun _ _ _ _ => default)
    (fun c _ => .plays (decodeAgentRef (encode c).unpair.1)
      (decodeAgentRef (encode c).unpair.2.unpair.1) (decodeAction3 (encode c).unpair.2.unpair.2))

private theorem hypOfCode_toCode (h : HypTemplate) : hypOfCode (hypToCode h) = h := by
  induction h <;> simp_all [hypOfCode, hypToCode]

private theorem primrec_hypNormalize : Primrec fun c : Code => hypToCode (hypOfCode c) := by
  let base : Code := hypToCode default
  let f (c : Code) : Code :=
    c.recOn base base base base
      (fun _ _ s t => Code.pair s t)
      (fun _ _ _ t => Code.comp Code.zero t)
      (fun _ _ _ _ => base)
      (fun c _ => Code.rfind' (ofNat Code (Nat.pair (encode c).unpair.1
        (Nat.pair (encode c).unpair.2.unpair.1 (min (encode c).unpair.2.unpair.2 2)))))
  have hf : Primrec f := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac
  refine hf.of_eq fun c => ?_
  induction c with
  | rfind' c _ =>
    simp [f, hypOfCode, hypToCode, encodeAction3_decode_eq_min]
  | _ => simp_all [f, hypOfCode, hypToCode, base]

instance : Primcodable HypTemplate :=
  retractPrimcodable (fun h => encode (hypToCode h)) (fun n => hypOfCode (ofNat Code n))
    (by simp [hypOfCode_toCode])
    (Primrec.encode.comp (primrec_hypNormalize.comp (Primrec.ofNat Code)))

private def hypNorm (n : ℕ) : ℕ := encode (hypToCode (hypOfCode (ofNat Code n)))

private theorem primrec_hypNorm : Primrec hypNorm :=
  Primrec.encode.comp (primrec_hypNormalize.comp (Primrec.ofNat Code))

private def progToCode : Prog3 → Code
  | .const a => .rfind' (ofNat Code (encodeAction3 a))
  | .eqOpp t th el => .comp (progToCode t) (.pair (progToCode th) (progToCode el))
  | .searchPA k hyp th el =>
      .prec (ofNat Code (Nat.pair 0 (Nat.pair k (encode (hypToCode hyp)))))
        (.pair (progToCode th) (progToCode el))
  | .searchISigma1 k hyp th el =>
      .prec (ofNat Code (Nat.pair 1 (Nat.pair k (encode (hypToCode hyp)))))
        (.pair (progToCode th) (progToCode el))

/-- Fold a code into `(program, first child, second child)`; a `pair` node hands its two
children to the node above it. -/
private def progFold (c : Code) : Prog3 × Prog3 × Prog3 :=
  c.recOn (default, default, default) (default, default, default) (default, default, default)
    (default, default, default)
    (fun _ _ s t => (default, s.1, t.1))
    (fun _ _ s t => (.eqOpp s.1 t.2.1 t.2.2, default, default))
    (fun l _ _ t =>
      (if (encode l).unpair.1 = 0 then
        .searchPA (encode l).unpair.2.unpair.1
          (hypOfCode (ofNat Code (encode l).unpair.2.unpair.2)) t.2.1 t.2.2
      else
        .searchISigma1 (encode l).unpair.2.unpair.1
          (hypOfCode (ofNat Code (encode l).unpair.2.unpair.2)) t.2.1 t.2.2, default, default))
    (fun c _ => (.const (decodeAction3 (encode c)), default, default))

private theorem progFold_toCode (p : Prog3) : (progFold (progToCode p)).1 = p := by
  induction p <;> simp_all [progFold, progToCode, hypOfCode_toCode]

private theorem primrec_progNormalize :
    Primrec fun c : Code => progToCode (progFold c).1 := by
  let base : Code := progToCode default
  let g (c : Code) : Code × Code × Code :=
    c.recOn (base, base, base) (base, base, base) (base, base, base) (base, base, base)
      (fun _ _ s t => (base, s.1, t.1))
      (fun _ _ s t => (Code.comp s.1 (Code.pair t.2.1 t.2.2), base, base))
      (fun l _ _ t =>
        (Code.prec (ofNat Code (Nat.pair (if (encode l).unpair.1 = 0 then 0 else 1)
          (Nat.pair (encode l).unpair.2.unpair.1
            (hypNorm (encode l).unpair.2.unpair.2))))
          (Code.pair t.2.1 t.2.2), base, base))
      (fun c _ => (Code.rfind' (ofNat Code (min (encode c) 2)), base, base))
  have hg : Primrec g := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac [primrec_hypNorm]
  have heq : ∀ c, g c = (progToCode (progFold c).1, progToCode (progFold c).2.1,
      progToCode (progFold c).2.2) := by
    intro c
    induction c with
    | prec l r _ ih =>
      simp only [g, progFold] at ih ⊢
      split_ifs <;> simp_all [progToCode, base, hypNorm]
    | rfind' c _ => simp [g, progFold, progToCode, base, encodeAction3_decode_eq_min]
    | _ => simp_all [g, progFold, progToCode, base]
  exact (Primrec.fst.comp hg).of_eq fun c => by rw [heq]

instance : Primcodable Prog3 :=
  retractPrimcodable (fun p => encode (progToCode p)) (fun n => (progFold (ofNat Code n)).1)
    (by simp [progFold_toCode])
    (Primrec.encode.comp (primrec_progNormalize.comp (Primrec.ofNat Code)))

end Prog3Coding

/-! ### 3. Arithmetized execution `Plays(p, q, a)` -/

section RankCalculus

/-- `sigRank φ ≤ s` and `piRank φ ≤ p`. -/
def RankLE {n : ℕ} (φ : ArithmeticSemisentence n) (s p : ℕ) : Prop := sigRank φ ≤ s ∧ piRank φ ≤ p

lemma RankLE.mono {n : ℕ} {φ : ArithmeticSemisentence n} {s p s' p' : ℕ} (h : RankLE φ s p)
    (hs : s ≤ s') (hp : p ≤ p') : RankLE φ s' p' := ⟨h.1.trans hs, h.2.trans hp⟩

lemma rk_d0 {n : ℕ} (φ : SmallD0 n) (s p : ℕ) : RankLE φ.toForm s p := by
  have h0 : bpRanks φ.toForm = (0, 0) :=
    (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm _)
  simp [RankLE, sigRank, piRank, h0]

lemma rk_subst {k n : ℕ} {φ : ArithmeticSemisentence k} {s p : ℕ} (h : RankLE φ s p)
    (v : Fin k → ArithTerm n) : RankLE (Semiformula.subst φ v) s p := by
  simpa [RankLE, sigRank, piRank, bpRanks_subst] using h

lemma rk_and {n : ℕ} {φ ψ : ArithmeticSemisentence n} {s p : ℕ} (h₁ : RankLE φ s p)
    (h₂ : RankLE ψ s p) : RankLE (φ ⋏ ψ) s p := bpRanks_and_le h₁ h₂

lemma rk_or {n : ℕ} {φ ψ : ArithmeticSemisentence n} {s p : ℕ} (h₁ : RankLE φ s p)
    (h₂ : RankLE ψ s p) : RankLE (φ ⋎ ψ) s p := bpRanks_or_le h₁ h₂

lemma rk_neg {n : ℕ} {φ : ArithmeticSemisentence n} {s p : ℕ} (h : RankLE φ s p) :
    RankLE (∼φ) p s := by
  simpa [RankLE, sigRank, piRank, bpRanks_neg, and_comm] using h

lemma rk_ex {n : ℕ} {φ : ArithmeticSemisentence (n + 1)} {s p : ℕ} (hs : 1 ≤ s)
    (h : RankLE φ s p) : RankLE (∃¹ φ) s (s + 1) := bpRanks_exs_le hs h.1

lemma rk_all {n : ℕ} {φ : ArithmeticSemisentence (n + 1)} {s p : ℕ} (hp : 1 ≤ p)
    (h : RankLE φ s p) : RankLE (∀¹ φ) (p + 1) p := bpRanks_all_le hp h.2

lemma rk_forallBeta {n : ℕ} (c d idx : ArithTerm n) {body : ArithmeticSemisentence (n + 1)}
    {s : ℕ} (h : RankLE body s 2) : RankLE (forallBeta c d idx body) 3 2 :=
  bpRanks_forallBeta c d idx (by decide) h.2

end RankCalculus

section PlaysArith

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! #### 3.1 The code of `Plays(x, y, a)` as a function of the code of its own body -/

/-- Prepend constant tokens to a base-32 code (term level). -/
def tokAppT {n : ℕ} : List ℕ → ArithTerm n → ArithTerm n
  | [], t => t
  | k :: ks, t => tAdd (tNum k) (tMul (tNum 32) (tokAppT ks t))

/-- Prepend constant tokens to a base-32 code. -/
def tokApp : List ℕ → V → V
  | [], x => x
  | k :: ks, x => (k : V) + 32 * tokApp ks x

lemma tokAppT_valb {n : ℕ} (ks : List ℕ) (t : ArithTerm n) (e : Fin n → V) :
    (tokAppT ks t).valb e = tokApp ks (t.valb e) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [tokAppT, tokApp, ih]

/-- Token blocks of `playsWrap` between its four numeral slots. -/
def wrapToks₀ : List ℕ := [16, 16, 16, 16, 13, 9, 5]
def wrapToks₁ : List ℕ := [13, 9, 6, 5]
def wrapToks₂ : List ℕ := [13, 9, 6, 6, 5]
def wrapToks₃ : List ℕ := [13, 9, 6, 6, 6, 5]

/-- Internal Gödel number of `playsWrap(bnum T, bnum x, bnum y, bnum a)` when `T` is the code of
the body of `playsWrap`. -/
noncomputable def playsCodeV (T x y a : V) : V :=
  tokApp wrapToks₀ (bnumCodeV T + bnumPowV T *
    tokApp wrapToks₁ (bnumCodeV x + bnumPowV x *
      tokApp wrapToks₂ (bnumCodeV y + bnumPowV y *
        tokApp wrapToks₃ (bnumCodeV a + bnumPowV a * T))))

/-- `Σ₁` graph of `playsCodeV`; parameters `(T, x, y, a, code)`. -/
def playsCodeSemi : ArithmeticSemisentence 5 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (
    Semiformula.subst bnumCodeSemi ![(#8 : ArithTerm 13), #7, #6] ⋏
    (Semiformula.subst bnumCodeSemi ![(#9 : ArithTerm 13), #5, #4] ⋏
    (Semiformula.subst bnumCodeSemi ![(#10 : ArithTerm 13), #3, #2] ⋏
    (Semiformula.subst bnumCodeSemi ![(#11 : ArithTerm 13), #1, #0] ⋏
    SmallD0.toForm (.eq (#12 : ArithTerm 13)
      (tokAppT wrapToks₀ (tAdd #7 (tMul #6
        (tokAppT wrapToks₁ (tAdd #5 (tMul #4
          (tokAppT wrapToks₂ (tAdd #3 (tMul #2
            (tokAppT wrapToks₃ (tAdd #1 (tMul #0 #8))))))))))))))))))))))))

theorem playsCodeSemi_eval (T x y a code : V) :
    V ⊧/![T, x, y, a, code] playsCodeSemi ↔ code = playsCodeV T x y a := by
  simp only [playsCodeSemi, evalb_ex, evalb_and, evalb_subst3, SmallD0.eval_eq, bnumCodeSemi_eval,
    tokAppT_valb, tAdd_valb, tMul_valb, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, playsCodeV]
  constructor
  · rintro ⟨pa, ca, py, cy, px, cx, pT, cT, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩
    exact h
  · intro h
    exact ⟨_, _, _, _, _, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩

theorem rk_playsCodeSemi : RankLE playsCodeSemi 1 2 := by
  have hb : ∀ v : Fin 3 → ArithTerm 13, RankLE (Semiformula.subst bnumCodeSemi v) 1 2 :=
    fun v => rk_subst bpRanks_bnumCodeSemi v
  unfold playsCodeSemi
  iterate 8 refine rk_ex (le_refl 1) (p := 2) ?_
  exact rk_and (hb _) (rk_and (hb _) (rk_and (hb _) (rk_and (hb _) (rk_d0 _ _ _))))

attribute [irreducible] playsCodeSemi

/-! #### 3.2 Rows of the execution table -/

/-- Bounded-provability semisentence for `𝗜𝚺₁` (`true`) or `𝗣𝗔` (`false`). -/
def boxSemiOf (restrict : Bool) : ArithmeticSemisentence 2 :=
  if restrict then boxISigma1Semi else boxPASemi

lemma boxSemiOf_eval (restrict : Bool) (a x : V) :
    V ⊧/![a, x] (boxSemiOf restrict) ↔ BoxCoreV restrict a x := by
  cases restrict
  · simpa [boxSemiOf] using boxPASemi_eval a x
  · simpa [boxSemiOf] using boxISigma1Semi_eval a x

lemma rk_boxSemiOf (restrict : Bool) : RankLE (boxSemiOf restrict) 1 2 := by
  cases restrict
  · exact bpRanks_boxPASemi
  · exact bpRanks_boxISigma1Semi

def eqA {n : ℕ} (a b : ArithTerm n) : ArithmeticSemisentence n := (SmallD0.eq a b).toForm
def neqA {n : ℕ} (a b : ArithTerm n) : ArithmeticSemisentence n := (SmallD0.neq a b).toForm
def ltA {n : ℕ} (a b : ArithTerm n) : ArithmeticSemisentence n := (SmallD0.lt a b).toForm
def bpA {n : ℕ} (a b z : ArithTerm n) : ArithmeticSemisentence n :=
  Semiformula.subst bPairSemi ![a, b, z]
def b32A {n : ℕ} (x dual pw : ArithTerm n) : ArithmeticSemisentence n :=
  Semiformula.subst base32Semi ![x, dual, pw]
def pcA {n : ℕ} (T x y a code : ArithTerm n) : ArithmeticSemisentence n :=
  Semiformula.subst playsCodeSemi ![T, x, y, a, code]
def boxA {n : ℕ} (restrict : Bool) (k x : ArithTerm n) : ArithmeticSemisentence n :=
  Semiformula.subst (boxSemiOf restrict) ![k, x]
/-- `s` is the program code denoted by the agent reference coded `r`. -/
def resA {n : ℕ} (p q r s : ArithTerm n) : ArithmeticSemisentence n :=
  (SmallD0.or (.and (.eq r tZero) (.eq s p))
    (.or (.and (.eq r tOne) (.eq s q)) (.eq r (tAdd s (tNum 2))))).toForm

/-- The agent reference coded `r` denotes the program coded `s`. -/
def ResV (p q r s : V) : Prop := (r = 0 ∧ s = p) ∨ (r = 1 ∧ s = q) ∨ r = s + 2

/-- A proof-search row: the current program is `search k hyp th el`, row `p1` holds the code of
the instantiated hypothesis, and the next program is `th` or `el` according to provability. -/
def searchA {n : ℕ} (restrict : Bool) (tag : ArithTerm n)
    (i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 : ArithTerm n) : ArithmeticSemisentence n :=
  eqA hc tZero ⋏ (eqA cur (tAdd (tMul (tNum 4) w0) tag) ⋏ (bpA w1 w2 w0 ⋏ (bpA w3 w4 w2 ⋏
    (bpA w5 w6 w4 ⋏ (ltA p1 i ⋏ (eqA hc1 w3 ⋏
      ((boxA restrict w1 code1 ⋏ eqA nxt w5) ⋎ (∼ boxA restrict w1 code1 ⋏ eqA nxt w6))))))))

def SearchRowV (restrict : Bool) (tag i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 : V) : Prop :=
  hc = 0 ∧ cur = 4 * w0 + tag ∧ BPairRelV w1 w2 w0 ∧ BPairRelV w3 w4 w2 ∧ BPairRelV w5 w6 w4 ∧
    p1 < i ∧ hc1 = w3 ∧
    ((BoxCoreV restrict w1 code1 ∧ nxt = w5) ∨ (¬ BoxCoreV restrict w1 code1 ∧ nxt = w6))

/-- One row of the execution table. A row either records the code of an instantiated hypothesis
(`plays`, `not`, `and`; the program is unchanged) or performs one program step (`eqOpp`,
`searchPA`, `searchISigma1`; its hypothesis slot is `0`). -/
def rowBody {n : ℕ} (T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 :
    ArithTerm n) : ArithmeticSemisentence n :=
  (eqA nxt cur ⋏ (ltA w0 (tNum 3) ⋏ (bpA (tAdd w0 tOne) w1 hc ⋏ (bpA w2 w3 w1 ⋏
    (resA p q w2 w4 ⋏ (resA p q w3 w5 ⋏ pcA T w4 w5 w0 code)))))) ⋎
  ((eqA nxt cur ⋏ (ltA p1 i ⋏ (bpA (tNum 4) hc1 hc ⋏ b32A code1 code w0))) ⋎
  ((eqA nxt cur ⋏ (ltA p1 i ⋏ (ltA p2 i ⋏ (bpA (tNum 5) w0 hc ⋏ (bpA hc1 hc2 w0 ⋏
    (b32A code1 w1 w2 ⋏
      eqA code (tAdd (tNum 13) (tMul (tNum 32) (tAdd code1 (tMul w2 code2)))))))))) ⋎
  ((eqA hc tZero ⋏ (eqA cur (tAdd (tMul (tNum 4) w0) tOne) ⋏ (bpA w1 w2 w0 ⋏ (bpA w3 w4 w2 ⋏
    ((eqA q w1 ⋏ eqA nxt w3) ⋎ (neqA q w1 ⋏ eqA nxt w4)))))) ⋎
  (searchA false (tNum 2) i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 ⋎
   searchA true (tNum 3) i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1))))

def RowBodyV (T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 : V) : Prop :=
  (nxt = cur ∧ w0 < 3 ∧ BPairRelV (w0 + 1) w1 hc ∧ BPairRelV w2 w3 w1 ∧
    ResV p q w2 w4 ∧ ResV p q w3 w5 ∧ code = playsCodeV T w4 w5 w0) ∨
  (nxt = cur ∧ p1 < i ∧ BPairRelV 4 hc1 hc ∧ code = base32DualV code1 ∧ w0 = base32PowV code1) ∨
  (nxt = cur ∧ p1 < i ∧ p2 < i ∧ BPairRelV 5 w0 hc ∧ BPairRelV hc1 hc2 w0 ∧
    (w1 = base32DualV code1 ∧ w2 = base32PowV code1) ∧ code = 13 + 32 * (code1 + w2 * code2)) ∨
  (hc = 0 ∧ cur = 4 * w0 + 1 ∧ BPairRelV w1 w2 w0 ∧ BPairRelV w3 w4 w2 ∧
    ((q = w1 ∧ nxt = w3) ∨ (q ≠ w1 ∧ nxt = w4))) ∨
  SearchRowV false 2 i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 ∨
  SearchRowV true 3 i cur hc p1 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1

lemma eval_rowBody {n : ℕ}
    (T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 : ArithTerm n)
    (e : Fin n → V) :
    V ⊧/e (rowBody T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2) ↔
      RowBodyV (T.valb e) (p.valb e) (q.valb e) (i.valb e) (cur.valb e) (hc.valb e)
        (code.valb e) (p1.valb e) (p2.valb e) (w0.valb e) (w1.valb e) (w2.valb e) (w3.valb e)
        (w4.valb e) (w5.valb e) (w6.valb e) (nxt.valb e) (hc1.valb e) (code1.valb e)
        (hc2.valb e) (code2.valb e) := by
  simp only [rowBody, searchA, eqA, neqA, ltA, bpA, b32A, pcA, boxA, resA, evalb_or, evalb_and,
    evalb_neg, evalb_subst2, evalb_subst3, evalb_subst5, SmallD0.eval_eq, SmallD0.eval_neq,
    SmallD0.eval_lt, SmallD0.eval_or, SmallD0.eval_and, bPairSemi_eval, base32Semi_eval,
    playsCodeSemi_eval, boxSemiOf_eval, tZero_valb, tOne_valb, tNum_valb, tAdd_valb, tMul_valb,
    Nat.cast_ofNat, RowBodyV, SearchRowV, ResV]

lemma rk_rowBody {n : ℕ}
    (T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 : ArithTerm n) :
    RankLE (rowBody T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2)
      2 2 := by
  have hbp : ∀ a b z : ArithTerm n, RankLE (bpA a b z) 2 2 := fun a b z =>
    (rk_subst bpRanks_bPairSemi _).mono (by decide) (le_refl 2)
  have hb32 : ∀ a b z : ArithTerm n, RankLE (b32A a b z) 2 2 := fun a b z =>
    (rk_subst bpRanks_base32Semi _).mono (by decide) (le_refl 2)
  have hpc : ∀ a b c d f : ArithTerm n, RankLE (pcA a b c d f) 2 2 := fun a b c d f =>
    (rk_subst rk_playsCodeSemi _).mono (by decide) (le_refl 2)
  have hbox : ∀ (r : Bool) (a b : ArithTerm n), RankLE (boxA r a b) 2 2 := fun r a b =>
    (rk_subst (rk_boxSemiOf r) _).mono (by decide) (le_refl 2)
  have hnbox : ∀ (r : Bool) (a b : ArithTerm n), RankLE (∼ boxA r a b) 2 2 := fun r a b =>
    (rk_neg (rk_subst (rk_boxSemiOf r) _)).mono (le_refl 2) (by decide)
  have heq : ∀ a b : ArithTerm n, RankLE (eqA a b) 2 2 := fun a b => rk_d0 _ _ _
  have hneq : ∀ a b : ArithTerm n, RankLE (neqA a b) 2 2 := fun a b => rk_d0 _ _ _
  have hlt : ∀ a b : ArithTerm n, RankLE (ltA a b) 2 2 := fun a b => rk_d0 _ _ _
  unfold rowBody searchA
  repeat' first
    | apply rk_or
    | apply rk_and
    | apply hbp | apply hb32 | apply hpc | apply hnbox | apply hbox
    | apply heq | apply hneq | apply hlt

/-- Row `i` of the table `(c, d)`; free variables `(i, c, d, len, T, p, q, a)`. Columns:
`cur, hc, code, p1, p2, w0, …, w6`. -/
def playsRow : ArithmeticSemisentence 8 :=
  forallBeta #1 #2 (tMul (tNum 12) #0) <|
  forallBeta #2 #3 (tAdd (tMul (tNum 12) #1) tOne) <|
  forallBeta #3 #4 (tAdd (tMul (tNum 12) #2) (tNum 2)) <|
  forallBeta #4 #5 (tAdd (tMul (tNum 12) #3) (tNum 3)) <|
  forallBeta #5 #6 (tAdd (tMul (tNum 12) #4) (tNum 4)) <|
  forallBeta #6 #7 (tAdd (tMul (tNum 12) #5) (tNum 5)) <|
  forallBeta #7 #8 (tAdd (tMul (tNum 12) #6) (tNum 6)) <|
  forallBeta #8 #9 (tAdd (tMul (tNum 12) #7) (tNum 7)) <|
  forallBeta #9 #10 (tAdd (tMul (tNum 12) #8) (tNum 8)) <|
  forallBeta #10 #11 (tAdd (tMul (tNum 12) #9) (tNum 9)) <|
  forallBeta #11 #12 (tAdd (tMul (tNum 12) #10) (tNum 10)) <|
  forallBeta #12 #13 (tAdd (tMul (tNum 12) #11) (tNum 11)) <|
  forallBeta #13 #14 (tMul (tNum 12) (tAdd #12 tOne)) <|
  forallBeta #14 #15 (tAdd (tMul (tNum 12) #9) tOne) <|
  forallBeta #15 #16 (tAdd (tMul (tNum 12) #10) (tNum 2)) <|
  forallBeta #16 #17 (tAdd (tMul (tNum 12) #10) tOne) <|
  forallBeta #17 #18 (tAdd (tMul (tNum 12) #11) (tNum 2)) <|
  rowBody (n := 25) #21 #22 #23 #17 #16 #15 #14 #13 #12 #11 #10 #9 #8 #7 #6 #5 #4 #3 #2 #1 #0

/-- Row `i` of the table `(c, d)` is a legal step for the root program `p` against `q`. -/
def RowOKV (c d i T p q : V) : Prop :=
  RowBodyV T p q i (beta c d (12 * i)) (beta c d (12 * i + 1)) (beta c d (12 * i + 2))
    (beta c d (12 * i + 3)) (beta c d (12 * i + 4)) (beta c d (12 * i + 5))
    (beta c d (12 * i + 6)) (beta c d (12 * i + 7)) (beta c d (12 * i + 8))
    (beta c d (12 * i + 9)) (beta c d (12 * i + 10)) (beta c d (12 * i + 11))
    (beta c d (12 * (i + 1)))
    (beta c d (12 * beta c d (12 * i + 3) + 1)) (beta c d (12 * beta c d (12 * i + 3) + 2))
    (beta c d (12 * beta c d (12 * i + 4) + 1)) (beta c d (12 * beta c d (12 * i + 4) + 2))

lemma playsRow_eval (i c d len T p q a : V) :
    V ⊧/![i, c, d, len, T, p, q, a] playsRow ↔ RowOKV c d i T p q := by
  simp only [playsRow, eval_forallBeta, eval_rowBody, tOne_valb, tNum_valb, tAdd_valb, tMul_valb,
    valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, RowOKV]

lemma rk_playsRow : RankLE playsRow 3 2 := by
  unfold playsRow
  iterate 16 refine (rk_forallBeta _ _ _ (s := 3) ?_)
  exact rk_forallBeta _ _ _ (rk_rowBody ..)

/-! #### 3.3 `playsBody`, `playsWrap`, `playsSemi`, `playsSent` -/

/-- Table boundary conditions; free variables `(c, d, len, T, p, q, a)`. -/
def playsHeadD0 : SmallD0 7 :=
  SmallD0.conj [
    SmallD0.letBeta #0 #1 tZero (.eq #0 #5),
    SmallD0.letBeta #0 #1 (tMul (tNum 12) #2) (.eq #0 (tMul (tNum 4) #7)),
    .lt #6 (tNum 3)]

/-- `Plays(p, q, a)` relative to the code `T` of this very formula: there is a table whose first
program is `p`, whose rows are legal steps, and whose last program is the constant `a`. -/
def playsBody : ArithmeticSemisentence 4 :=
  ∃¹ (∃¹ (∃¹ (playsHeadD0.toForm ⋏ (∀¹ ((SmallD0.nlt #0 #3).toForm ⋎ playsRow)))))

/-- Semantics of `playsBody` in a model of `𝗜𝚺₁`. -/
def PlaysV (T p q a : V) : Prop :=
  ∃ c d len : V, (beta c d 0 = p ∧ beta c d (12 * len) = 4 * a ∧ a < 3) ∧
    ∀ i < len, RowOKV c d i T p q

theorem playsBody_eval (T p q a : V) : V ⊧/![T, p, q, a] playsBody ↔ PlaysV T p q a := by
  simp only [playsBody, evalb_ex, evalb_and, evalb_all, evalb_or, playsRow_eval, playsHeadD0,
    SmallD0.conj, SmallD0.eval_and, SmallD0.eval_letBeta, SmallD0.eval_eq, SmallD0.eval_lt,
    SmallD0.eval_nlt, tZero_valb, tNum_valb, tMul_valb, valb_bvar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, PlaysV]
  constructor
  · rintro ⟨len, d, c, h, hrow⟩
    exact ⟨c, d, len, h, fun i hi => (hrow i).resolve_left (not_not.mpr hi)⟩
  · rintro ⟨c, d, len, h, hrow⟩
    exact ⟨len, d, c, h, fun i => (em (i < len)).elim (fun hi => Or.inr (hrow i hi)) Or.inl⟩

theorem rk_playsBody : RankLE playsBody 3 4 := by
  unfold playsBody
  have hrow : RankLE ((SmallD0.nlt (#0 : ArithTerm 8) #3).toForm ⋎ playsRow) 3 2 :=
    rk_or (rk_d0 _ _ _) rk_playsRow
  have hall := rk_all (by decide : 1 ≤ 2) hrow
  have hbody := rk_and (rk_d0 playsHeadD0 3 2) hall
  have e1 := (rk_ex (by decide : 1 ≤ 3) hbody)
  have e2 := (rk_ex (by decide : 1 ≤ 3) e1)
  exact rk_ex (by decide : 1 ≤ 3) e2

attribute [irreducible] playsBody

/-- Wrap a four-parameter body so that each parameter occurs exactly once, before the body. -/
def playsWrapOf (B : ArithmeticSemisentence 4) : ArithmeticSemisentence 4 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (
    (SmallD0.eq (#0 : ArithTerm 8) #4).toForm ⋏ ((SmallD0.eq (#1 : ArithTerm 8) #5).toForm ⋏
    ((SmallD0.eq (#2 : ArithTerm 8) #6).toForm ⋏ ((SmallD0.eq (#3 : ArithTerm 8) #7).toForm ⋏
    (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3] ▹ B))))))))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma playsWrapOf_eval (B : ArithmeticSemisentence 4) (T p q a : V) :
    V ⊧/![T, p, q, a] (playsWrapOf B) ↔ V ⊧/![T, p, q, a] B := by
  have hsub : ∀ e : Fin 8 → V, V ⊧/e (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3] ▹ B) ↔
      V ⊧/![e 0, e 1, e 2, e 3] B := fun e =>
    evalb_subst4 B #0 #1 #2 #3 e
  simp only [playsWrapOf, evalb_ex, evalb_and, SmallD0.eval_eq, hsub, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨u3, u2, u1, u0, rfl, rfl, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨a, q, p, T, rfl, rfl, rfl, rfl, h⟩

lemma rk_playsWrapOf {B : ArithmeticSemisentence 4} (h : RankLE B 3 4) :
    RankLE (playsWrapOf B) 3 4 := by
  have hB : RankLE (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3] ▹ B) 3 4 := rk_subst h _
  unfold playsWrapOf
  iterate 4 refine rk_ex (by decide : 1 ≤ 3) (p := 4) ?_
  exact rk_and (rk_d0 _ _ _) (rk_and (rk_d0 _ _ _) (rk_and (rk_d0 _ _ _)
    (rk_and (rk_d0 _ _ _) hB)))

/-- `Plays` with the code of its own body as first parameter: `(T, p, q, a)`. -/
def playsWrap : ArithmeticSemisentence 4 := playsWrapOf playsBody

/-- Gödel number of the body of `playsWrap`. -/
def PLAYS_TAIL_CODE : ℕ := encodeTokens (toksOfForm playsBody)

/-- `Plays(p, q, a)` as a formula in `(p, q, a)`. -/
def playsSemi : ArithmeticSemisentence 3 :=
  Semiformula.subst playsWrap ![bnumAt 3 PLAYS_TAIL_CODE, #0, #1, #2]

/-- The sentence `Plays(x, y, a)` for program codes `x`, `y` and action code `a`. -/
def playsSentCode (x y a : ℕ) : ArithmeticSentence :=
  Semiformula.subst playsWrap ![bnum PLAYS_TAIL_CODE, bnum x, bnum y, bnum a]

/-- The sentence "`p` plays `a` against `q`". -/
def playsSent (p q : Prog3) (a : Action3) : ArithmeticSentence :=
  playsSentCode (encodeProg3 p) (encodeProg3 q) (encodeAction3 a)

theorem playsWrap_eval (T p q a : V) : V ⊧/![T, p, q, a] playsWrap ↔ PlaysV T p q a := by
  rw [playsWrap, playsWrapOf_eval, playsBody_eval]

theorem playsSemi_eval (p q a : V) :
    V ⊧/![p, q, a] playsSemi ↔ PlaysV (PLAYS_TAIL_CODE : V) p q a := by
  rw [playsSemi, evalb_subst4, ← playsWrap_eval]
  have h : (bnumAt 3 PLAYS_TAIL_CODE : ArithTerm 3).valb ![p, q, a] = (PLAYS_TAIL_CODE : V) :=
    bnumAux_val _ _ _
  rw [h]
  rfl

theorem rk_playsWrap : RankLE playsWrap 3 4 := rk_playsWrapOf rk_playsBody

theorem bpRank_playsSentCode (x y a : ℕ) : bpRank (playsSentCode x y a) ≤ 4 := by
  have h := rk_subst rk_playsWrap ![bnum PLAYS_TAIL_CODE, bnum x, bnum y, bnum a]
  exact max_le (h.1.trans (by decide)) h.2

theorem bpRank_playsSent (p q : Prog3) (a : Action3) : bpRank (playsSent p q a) ≤ 4 :=
  bpRank_playsSentCode _ _ _

theorem rk_playsSemi : RankLE playsSemi 3 4 := rk_subst rk_playsWrap _

end PlaysArith

/-! ### 4. Programs as functions, and standard-model adequacy -/

section CodeNat

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma toksOfTerm_bnumAux {n : ℕ} (k : ℕ) :
    toksOfTerm (bnumAux k : ClosedSemiterm ℒₒᵣ n) = toksOfTerm (bnum k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnum, bnumAux_zero, toksOfTerm]
    | 1 => simp [bnum, bnumAux_one, toksOfTerm]
    | k + 2 =>
      have ihq := ih (k / 2 + 1) (by omega)
      unfold bnum at ihq ⊢
      conv_lhs => rw [bnumAux]
      conv_rhs => rw [bnumAux]
      split_ifs <;> simp [toksOfTerm, ihq]

/-- Token list of an instance of `playsWrapOf B`: four numerals at fixed positions, then the
tokens of `B` itself. -/
theorem toksOfForm_playsWrapOf (B : ArithmeticSemisentence 4) (t₀ t₁ t₂ t₃ : ℕ) :
    toksOfForm (Semiformula.subst (playsWrapOf B) ![bnum t₀, bnum t₁, bnum t₂, bnum t₃]) =
      wrapToks₀ ++ (toksOfTerm (bnum t₀) ++ (wrapToks₁ ++ (toksOfTerm (bnum t₁) ++
        (wrapToks₂ ++ (toksOfTerm (bnum t₂) ++ (wrapToks₃ ++ (toksOfTerm (bnum t₃) ++
          toksOfForm B))))))) := by
  have hcomp : ((Rew.subst ![bnum t₀, bnum t₁, bnum t₂, bnum t₃]).q.q.q.q).comp
      (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3]) = Rew.id := by
    refine Rew.ext _ _ (fun x => ?_) (fun x => x.elim)
    fin_cases x <;> simp [Rew.comp_app, Rew.q]
  have hB : (Rew.subst ![bnum t₀, bnum t₁, bnum t₂, bnum t₃]).q.q.q.q ▹
      (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3] ▹ B) = B := by
    rw [← TransitiveRewriting.comp_app, hcomp]; simp
  unfold playsWrapOf
  generalize (Rew.subst ![(#0 : ArithTerm 8), #1, #2, #3] ▹ B) = X at hB
  simp only [Rew.q, bnum] at hB
  simp [Semiformula.subst, Rewriting.subst, SmallD0.toForm, toksOfForm, toksOfTerm,
    toksOfBvar, Rew.q, bnum, rew_bnumAux, toksOfTerm_bnumAux, wrapToks₀, wrapToks₁, wrapToks₂,
    wrapToks₃, TOK_EXS, TOK_AND, TOK_EQ, TOK_BVAR0, TOK_BVARS]
  exact congrArg toksOfForm hB

lemma tokApp_nat (ks ys : List ℕ) :
    tokApp (V := ℕ) ks (encodeTokens ys) = encodeTokens (ks ++ ys) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [tokApp, ih, List.cons_append, encodeTokens, TOK_BASE, foundation_ofNat_nat,
      Arithmetic.natCast_nat]

lemma bnumApp_nat (n : ℕ) (ys : List ℕ) :
    bnumCodeV (V := ℕ) n + bnumPowV (V := ℕ) n * encodeTokens ys =
      encodeTokens (toksOfTerm (bnum n) ++ ys) := by
  rw [bnumCodeV_nat, bnumPowV_nat, encodeTokens_append]; rfl

/-- On `ℕ`, `playsCodeV` at the code of `playsBody` is the Gödel number of `playsSentCode`. -/
theorem playsCodeV_nat (x y a : ℕ) :
    playsCodeV (V := ℕ) PLAYS_TAIL_CODE x y a = sentCode (playsSentCode x y a) := by
  simp only [sentCode, playsSentCode, playsWrap, toksOfForm_playsWrapOf, playsCodeV]
  simp only [PLAYS_TAIL_CODE, bnumApp_nat, tokApp_nat]

theorem sentTokLen_playsSentCode (x y a : ℕ) :
    sentTokLen (playsSentCode x y a) =
      22 + (toksOfTerm (bnum PLAYS_TAIL_CODE)).length + (toksOfTerm (bnum x)).length +
        (toksOfTerm (bnum y)).length + (toksOfTerm (bnum a)).length +
        (toksOfForm playsBody).length := by
  simp only [sentTokLen, playsSentCode, playsWrap, toksOfForm_playsWrapOf, List.length_append,
    wrapToks₀, wrapToks₁, wrapToks₂, wrapToks₃, List.length_cons, List.length_nil]
  omega

lemma base32DualV_sentCode (σ : ArithmeticSentence) :
    base32DualV (V := ℕ) (sentCode σ) = sentCode (∼σ) := by
  have h := substBnumVecV_neg (V := ℕ) σ ![]
  rw [substBnumVecV_closed, substBnumVecV_closed] at h
  simpa using h

lemma base32PowV_sentCode (σ : ArithmeticSentence) :
    base32PowV (V := ℕ) (sentCode σ) = 32 ^ sentTokLen σ := by
  have h := codeImpV_nat σ ⊤
  rw [codeImpV, base32DualV_sentCode] at h
  have h1 : sentCode (σ 🡒 ⊤) = 14 + 32 * (sentCode (∼σ) + 32 ^ sentTokLen σ * 7) := by
    show encodeTokens (toksOfForm (σ 🡒 ⊤)) =
      14 + 32 * (encodeTokens (toksOfForm (∼σ)) + 32 ^ (toksOfForm σ).length * 7)
    rw [toksOfForm_imp, toksOfForm_neg]
    simp only [encodeTokens, encodeTokens_append, List.length_map, toksOfForm, TOK_OR, TOK_BASE,
      TOK_VERUM]
  have h2 : sentCode (⊤ : ArithmeticSentence) = 7 := rfl
  rw [h1, h2] at h
  simp only [foundation_ofNat_nat] at h
  omega

lemma sentCode_and (σ τ : ArithmeticSentence) :
    sentCode (σ ⋏ τ) = 13 + 32 * (sentCode σ + 32 ^ sentTokLen σ * sentCode τ) := by
  simp only [sentCode, sentTokLen, toksOfForm, encodeTokens, encodeTokens_append, TOK_AND,
    TOK_BASE]

lemma boxCoreV_nat_iff (restrict : Bool) (k : ℕ) (σ : ArithmeticSentence) :
    BoxCoreV (V := ℕ) restrict k (sentCode σ) ↔
      (if restrict then proofSearchISigma1 k σ else proofSearchPA k σ) = true := by
  have hv : ∀ θ : ArithmeticSemisentence 2,
      (ℕ↓[ℒₒᵣ] ⊧ Semiformula.subst θ ![bnum k, bnum (sentCode σ)]) ↔ ℕ ⊧/![k, sentCode σ] θ := by
    intro θ
    change (ℕ ⊧/![] (Semiformula.subst θ ![bnum k, bnum (sentCode σ)])) ↔ _
    rw [evalb_subst2]
    have e1 : (bnum k).valb (![] : Fin 0 → ℕ) = k := by simp [Semiterm.valb]
    have e2 : (bnum (sentCode σ)).valb (![] : Fin 0 → ℕ) = sentCode σ := by simp [Semiterm.valb]
    rw [e1, e2]
  cases restrict
  · rw [← boxPASemi_eval, ← hv]; exact models_boxPA_iff k σ
  · rw [← boxISigma1Semi_eval, ← hv]; exact models_boxISigma1_iff k σ

end CodeNat

section Run

/-- The sentence a hypothesis denotes for a program coded `self` playing against `opp`. -/
def instHypCode (self opp : ℕ) : HypTemplate → ArithmeticSentence
  | .plays r₁ r₂ a => playsSentCode (r₁.resolve self opp) (r₂.resolve self opp) (encodeAction3 a)
  | .not h => ∼ instHypCode self opp h
  | .and h₁ h₂ => instHypCode self opp h₁ ⋏ instHypCode self opp h₂

/-- The sentence a hypothesis denotes for `self` playing against `opp`. -/
def instHyp (h : HypTemplate) (self opp : Prog3) : ArithmeticSentence :=
  instHypCode (encodeProg3 self) (encodeProg3 opp) h

theorem instHyp_plays_opp_self (self opp : Prog3) (a : Action3) :
    instHyp (.plays .opp .self a) self opp = playsSent opp self a := rfl

theorem instHyp_not (h : HypTemplate) (self opp : Prog3) :
    instHyp (.not h) self opp = ∼ instHyp h self opp := rfl

theorem instHyp_and (h₁ h₂ : HypTemplate) (self opp : Prog3) :
    instHyp (.and h₁ h₂) self opp = instHyp h₁ self opp ⋏ instHyp h₂ self opp := rfl

theorem instHyp_or (h₁ h₂ : HypTemplate) (self opp : Prog3) :
    instHyp (.or h₁ h₂) self opp = instHyp h₁ self opp ⋎ instHyp h₂ self opp := by
  simp [instHyp, instHypCode]

theorem instHyp_imp (h₁ h₂ : HypTemplate) (self opp : Prog3) :
    instHyp (.imp h₁ h₂) self opp = (instHyp h₁ self opp 🡒 instHyp h₂ self opp) := by
  simp [instHyp, instHypCode, Semiformula.imp_eq]

/-- Run the sub-program `cur` of `root` against `q`. Hypotheses are instantiated at the root
program, so every search of `root` reasons about `root` itself. -/
def runAux (root q : Prog3) : Prog3 → Action3
  | .const a => a
  | .eqOpp t th el => if q = t then runAux root q th else runAux root q el
  | .searchPA k hyp th el =>
      if proofSearchPA k (instHyp hyp root q) then runAux root q th else runAux root q el
  | .searchISigma1 k hyp th el =>
      if proofSearchISigma1 k (instHyp hyp root q) then runAux root q th else runAux root q el

/-- The action `p` plays against `q`. -/
def runProg3 (p q : Prog3) : Action3 := runAux p q p

/-- The pair of actions of a match. -/
def outcomePA (p q : Prog3) : Action3 × Action3 := (runProg3 p q, runProg3 q p)

theorem outcomePA_dupoc_zero : outcomePA (dupocPA 0) (dupocPA 0) = (.D, .D) := by
  simp [outcomePA, runProg3, runAux, dupocPA]

theorem outcomePA_eupod_zero : outcomePA (eupodPA 0) (eupodPA 0) = (.E, .E) := by
  simp [outcomePA, runProg3, runAux, eupodPA]

theorem outcomePA_stratifiedCDE_dupoc_zero :
    outcomePA (stratifiedCDEPA 0) (dupocPA 0) = (.E, .D) := by
  have h : ∀ σ, proofSearchISigma1 0 σ = false := fun _ => rfl
  simp [outcomePA, runProg3, runAux, stratifiedCDEPA, eupodPA, dupocPA, h]

end Run

section Adequacy

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma resV_nat_iff (p q r s : ℕ) :
    ResV (V := ℕ) p q r s ↔ s = (decodeAgentRef r).resolve p q := by
  simp only [ResV, foundation_ofNat_nat]
  rcases r with _ | _ | r
  · simp [decodeAgentRef, AgentRef.resolve]
  · simp [decodeAgentRef, AgentRef.resolve]
  · simp only [decodeAgentRef, AgentRef.resolve]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | h) <;> omega
    · intro h; right; right; omega

/-- `RowBodyV` on `ℕ`, with pairing as a function. -/
lemma rowBodyV_nat_iff
    (T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 : ℕ) :
    RowBodyV (V := ℕ) T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 ↔
      (nxt = cur ∧ w0 < 3 ∧ hc = bPair (w0 + 1) w1 ∧ w1 = bPair w2 w3 ∧
        ResV p q w2 w4 ∧ ResV p q w3 w5 ∧ code = playsCodeV T w4 w5 w0) ∨
      (nxt = cur ∧ p1 < i ∧ hc = bPair 4 hc1 ∧ code = base32DualV code1 ∧
        w0 = base32PowV code1) ∨
      (nxt = cur ∧ p1 < i ∧ p2 < i ∧ hc = bPair 5 w0 ∧ w0 = bPair hc1 hc2 ∧
        (w1 = base32DualV code1 ∧ w2 = base32PowV code1) ∧
        code = 13 + 32 * (code1 + w2 * code2)) ∨
      (hc = 0 ∧ cur = 4 * w0 + 1 ∧ w0 = bPair w1 w2 ∧ w2 = bPair w3 w4 ∧
        ((q = w1 ∧ nxt = w3) ∨ (q ≠ w1 ∧ nxt = w4))) ∨
      (hc = 0 ∧ cur = 4 * w0 + 2 ∧ w0 = bPair w1 w2 ∧ w2 = bPair w3 w4 ∧ w4 = bPair w5 w6 ∧
        p1 < i ∧ hc1 = w3 ∧
        ((BoxCoreV false w1 code1 ∧ nxt = w5) ∨ (¬ BoxCoreV false w1 code1 ∧ nxt = w6))) ∨
      (hc = 0 ∧ cur = 4 * w0 + 3 ∧ w0 = bPair w1 w2 ∧ w2 = bPair w3 w4 ∧ w4 = bPair w5 w6 ∧
        p1 < i ∧ hc1 = w3 ∧
        ((BoxCoreV true w1 code1 ∧ nxt = w5) ∨ (¬ BoxCoreV true w1 code1 ∧ nxt = w6))) := by
  simp only [RowBodyV, SearchRowV, BPairRelV_nat, foundation_ofNat_nat]

/-! #### 4.1 From a run to a table -/

/-- A table row, as a function of the column index. -/
abbrev Row := ℕ → ℕ

def cstRow (x : ℕ) : Row := fun j => if j = 0 then x else 0

def mkRow (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) : Row := fun j =>
  match j with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
  | _ => 0

def tabGet (all : List Row) (j : ℕ) : Row := all.getD j (cstRow 0)

lemma tabGet_append_lt (done more : List Row) {j : ℕ} (h : j < done.length) :
    tabGet (done ++ more) j = tabGet done j := by
  simp [tabGet, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma tabGet_append_len (done : List Row) (r : Row) (more : List Row) :
    tabGet (done ++ r :: more) done.length = r := by
  simp [tabGet, List.getD_eq_getElem?_getD]

lemma tabGet_append_len_succ (done : List Row) (r s : Row) (more : List Row) :
    tabGet (done ++ r :: s :: more) (done.length + 1) = s := by
  simp [tabGet, List.getD_eq_getElem?_getD]

/-- Row `i` of a list of rows is a legal step. -/
def RowAt (T p q : ℕ) (all : List Row) (i : ℕ) : Prop :=
  RowBodyV (V := ℕ) T p q i (tabGet all i 0) (tabGet all i 1) (tabGet all i 2) (tabGet all i 3)
    (tabGet all i 4) (tabGet all i 5) (tabGet all i 6) (tabGet all i 7) (tabGet all i 8)
    (tabGet all i 9) (tabGet all i 10) (tabGet all i 11) (tabGet all (i + 1) 0)
    (tabGet all (tabGet all i 3) 1) (tabGet all (tabGet all i 3) 2)
    (tabGet all (tabGet all i 4) 1) (tabGet all (tabGet all i 4) 2)

/-- `done` is a legal partial table starting at `p0` whose current program is `x`. -/
def ValidTab (T p q p0 : ℕ) (done : List Row) (x : ℕ) : Prop :=
  tabGet (done ++ [cstRow x]) 0 0 = p0 ∧
  ∀ i < done.length, tabGet done i 3 ≤ i ∧ tabGet done i 4 ≤ i ∧
    RowAt T p q (done ++ [cstRow x]) i

lemma validTab_snoc {T p q p0 : ℕ} {done : List Row} {x : ℕ} (h : ValidTab T p q p0 done x)
    (r : Row) (x' : ℕ) (hr0 : r 0 = x) (h3 : r 3 ≤ done.length) (h4 : r 4 ≤ done.length)
    (hrow : RowAt T p q (done ++ [r, cstRow x']) done.length) :
    ValidTab T p q p0 (done ++ [r]) x' := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← h.1]
    cases done with
    | nil => simp [tabGet, hr0, cstRow]
    | cons a as => simp [tabGet]
  · rw [List.length_append, List.length_singleton] at hi
    rw [List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · obtain ⟨a3, a4, ha⟩ := h.2 i hlt
      have e1 : ∀ j < done.length, tabGet (done ++ ([r] ++ [cstRow x'])) j = tabGet done j :=
        fun j hj => tabGet_append_lt _ _ hj
      have e2 : ∀ j < done.length, tabGet (done ++ [cstRow x]) j = tabGet done j :=
        fun j hj => tabGet_append_lt _ _ hj
      have hn : tabGet (done ++ ([r] ++ [cstRow x'])) (i + 1) 0 =
          tabGet (done ++ [cstRow x]) (i + 1) 0 := by
        rcases Nat.lt_or_ge (i + 1) done.length with hlt' | hge
        · rw [e1 _ hlt', e2 _ hlt']
        · have hi1 : i + 1 = done.length := by omega
          rw [hi1]
          simp [tabGet_append_len, hr0, cstRow]
      refine ⟨by rw [tabGet_append_lt _ _ hlt]; exact a3,
        by rw [tabGet_append_lt _ _ hlt]; exact a4, ?_⟩
      unfold RowAt at ha ⊢
      rw [e2 i hlt, e2 _ (lt_of_le_of_lt a3 hlt), e2 _ (lt_of_le_of_lt a4 hlt)] at ha
      rw [e1 i hlt, e1 _ (lt_of_le_of_lt a3 hlt), e1 _ (lt_of_le_of_lt a4 hlt), hn]
      exact ha
    · exact ⟨by rw [tabGet_append_len]; exact h3, by rw [tabGet_append_len]; exact h4, hrow⟩

/-- `RowAt` for the row being appended, in terms of that row. -/
lemma rowAt_snoc_iff (T p q : ℕ) (done : List Row) (r : Row) (x' : ℕ) :
    RowAt T p q (done ++ [r, cstRow x']) done.length ↔
      RowBodyV (V := ℕ) T p q done.length (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8)
        (r 9) (r 10) (r 11) x'
        (tabGet (done ++ [r, cstRow x']) (r 3) 1) (tabGet (done ++ [r, cstRow x']) (r 3) 2)
        (tabGet (done ++ [r, cstRow x']) (r 4) 1) (tabGet (done ++ [r, cstRow x']) (r 4) 2) := by
  unfold RowAt
  rw [tabGet_append_len, tabGet_append_len_succ]
  simp [cstRow]

variable (p q : ℕ)

/-- Rows recording the code of the instantiated hypothesis `h`. -/
lemma hyp_rows (p0 : ℕ) (h : HypTemplate) : ∀ (done : List Row) (x : ℕ),
    ValidTab PLAYS_TAIL_CODE p q p0 done x →
    ∃ more : List Row, ValidTab PLAYS_TAIL_CODE p q p0 (done ++ more) x ∧
      ∃ j, j < (done ++ more).length ∧ tabGet (done ++ more) j 1 = encodeHyp h ∧
        tabGet (done ++ more) j 2 = sentCode (instHypCode p q h) := by
  induction h with
  | plays r₁ r₂ a =>
    intro done x hv
    let r : Row := mkRow x (encodeHyp (.plays r₁ r₂ a))
      (sentCode (instHypCode p q (.plays r₁ r₂ a))) 0 0 (encodeAction3 a)
      (bPair (encodeAgentRef r₁) (encodeAgentRef r₂)) (encodeAgentRef r₁) (encodeAgentRef r₂)
      (r₁.resolve p q) (r₂.resolve p q) 0
    refine ⟨[r], validTab_snoc hv r x rfl (Nat.zero_le _) (Nat.zero_le _) ?_,
      done.length, by simp, by rw [tabGet_append_len]; rfl, by rw [tabGet_append_len]; rfl⟩
    rw [rowAt_snoc_iff, rowBodyV_nat_iff]
    refine Or.inl ⟨rfl, encodeAction3_lt a, rfl, rfl, ?_, ?_, ?_⟩
    · exact (resV_nat_iff _ _ _ _).mpr (by simp [r, mkRow])
    · exact (resV_nat_iff _ _ _ _).mpr (by simp [r, mkRow])
    · exact (playsCodeV_nat _ _ _).symm
  | not h ih =>
    intro done x hv
    obtain ⟨more, hv1, j, hj, hj1, hj2⟩ := ih done x hv
    let r : Row := mkRow x (encodeHyp (.not h)) (sentCode (instHypCode p q (.not h))) j 0
      (base32PowV (V := ℕ) (sentCode (instHypCode p q h))) 0 0 0 0 0 0
    have hjr : tabGet (done ++ more ++ [r, cstRow x]) j = tabGet (done ++ more) j :=
      tabGet_append_lt _ _ hj
    refine ⟨more ++ [r], ?_, (done ++ more).length, by simp, ?_, ?_⟩
    · rw [← List.append_assoc]
      refine validTab_snoc hv1 r x rfl (le_of_lt hj) (Nat.zero_le _) ?_
      rw [rowAt_snoc_iff, rowBodyV_nat_iff]
      refine Or.inr (Or.inl ⟨rfl, hj, ?_, ?_, ?_⟩)
      · show encodeHyp (.not h) = bPair 4 (tabGet _ j 1)
        rw [hjr, hj1]; rfl
      · show sentCode (instHypCode p q (.not h)) = base32DualV (tabGet _ j 2)
        rw [hjr, hj2, base32DualV_sentCode]; rfl
      · show base32PowV (V := ℕ) (sentCode (instHypCode p q h)) = base32PowV (tabGet _ j 2)
        rw [hjr, hj2]
    · rw [← List.append_assoc, tabGet_append_len]; rfl
    · rw [← List.append_assoc, tabGet_append_len]; rfl
  | and h₁ h₂ ih₁ ih₂ =>
    intro done x hv
    obtain ⟨m₁, hv1, j₁, hj₁, a1, a2⟩ := ih₁ done x hv
    obtain ⟨m₂, hv2, j₂, hj₂, b1, b2⟩ := ih₂ (done ++ m₁) x hv1
    have hj₁' : j₁ < (done ++ m₁ ++ m₂).length := by
      rw [List.length_append]; exact Nat.lt_add_right _ hj₁
    have a1' : tabGet (done ++ m₁ ++ m₂) j₁ 1 = encodeHyp h₁ := by
      rw [tabGet_append_lt _ _ hj₁]; exact a1
    have a2' : tabGet (done ++ m₁ ++ m₂) j₁ 2 = sentCode (instHypCode p q h₁) := by
      rw [tabGet_append_lt _ _ hj₁]; exact a2
    let r : Row := mkRow x (encodeHyp (.and h₁ h₂)) (sentCode (instHypCode p q (.and h₁ h₂)))
      j₁ j₂ (bPair (encodeHyp h₁) (encodeHyp h₂))
      (base32DualV (V := ℕ) (sentCode (instHypCode p q h₁)))
      (base32PowV (V := ℕ) (sentCode (instHypCode p q h₁))) 0 0 0 0
    have e₁ : tabGet (done ++ m₁ ++ m₂ ++ [r, cstRow x]) j₁ = tabGet (done ++ m₁ ++ m₂) j₁ :=
      tabGet_append_lt _ _ hj₁'
    have e₂ : tabGet (done ++ m₁ ++ m₂ ++ [r, cstRow x]) j₂ = tabGet (done ++ m₁ ++ m₂) j₂ :=
      tabGet_append_lt _ _ hj₂
    refine ⟨m₁ ++ m₂ ++ [r], ?_, (done ++ m₁ ++ m₂).length, by simp, ?_, ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc]
      refine validTab_snoc hv2 r x rfl (le_of_lt hj₁') (le_of_lt hj₂) ?_
      rw [rowAt_snoc_iff, rowBodyV_nat_iff]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, hj₁', hj₂, rfl, ?_, ⟨?_, ?_⟩, ?_⟩))
      · show bPair (encodeHyp h₁) (encodeHyp h₂) = bPair (tabGet _ j₁ 1) (tabGet _ j₂ 1)
        rw [e₁, e₂, a1', b1]
      · show base32DualV (V := ℕ) (sentCode (instHypCode p q h₁)) = base32DualV (tabGet _ j₁ 2)
        rw [e₁, a2']
      · show base32PowV (V := ℕ) (sentCode (instHypCode p q h₁)) = base32PowV (tabGet _ j₁ 2)
        rw [e₁, a2']
      · show sentCode (instHypCode p q (.and h₁ h₂)) =
          13 + 32 * (tabGet _ j₁ 2 + base32PowV (V := ℕ) (sentCode (instHypCode p q h₁)) *
            tabGet _ j₂ 2)
        rw [e₁, e₂, a2', b2, base32PowV_sentCode]
        exact sentCode_and _ _
    · rw [← List.append_assoc, ← List.append_assoc, tabGet_append_len]; rfl
    · rw [← List.append_assoc, ← List.append_assoc, tabGet_append_len]; rfl

/-- Rows executing the sub-program `P` of `root` against `Q`. -/
lemma prog_rows (root Q : Prog3) (p0 : ℕ) (P : Prog3) : ∀ (done : List Row),
    ValidTab PLAYS_TAIL_CODE (encodeProg3 root) (encodeProg3 Q) p0 done (encodeProg3 P) →
    ∃ more : List Row, ValidTab PLAYS_TAIL_CODE (encodeProg3 root) (encodeProg3 Q) p0
      (done ++ more) (4 * encodeAction3 (runAux root Q P)) := by
  induction P with
  | const a => intro done hv; exact ⟨[], by simpa [runAux, encodeProg3] using hv⟩
  | eqOpp t th el _ ihth ihel =>
    intro done hv
    let x' : ℕ := if Q = t then encodeProg3 th else encodeProg3 el
    let r : Row := mkRow (encodeProg3 (.eqOpp t th el)) 0 0 0 0
      (bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el))) (encodeProg3 t)
      (bPair (encodeProg3 th) (encodeProg3 el)) (encodeProg3 th) (encodeProg3 el) 0 0
    have hv' : ValidTab PLAYS_TAIL_CODE (encodeProg3 root) (encodeProg3 Q) p0 (done ++ [r]) x' := by
      refine validTab_snoc hv r x' rfl (Nat.zero_le _) (Nat.zero_le _) ?_
      rw [rowAt_snoc_iff, rowBodyV_nat_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ?_⟩)))
      by_cases hQ : Q = t
      · exact Or.inl ⟨by rw [hQ]; rfl, by simp [x', hQ, r, mkRow]⟩
      · exact Or.inr ⟨fun h => hQ (encodeProg3_injective h), by simp [x', hQ, r, mkRow]⟩
    by_cases hQ : Q = t
    · obtain ⟨more, hm⟩ := ihth (done ++ [r]) (by simpa [x', hQ] using hv')
      exact ⟨r :: more, by simpa [runAux, hQ] using hm⟩
    · obtain ⟨more, hm⟩ := ihel (done ++ [r]) (by simpa [x', hQ] using hv')
      exact ⟨r :: more, by simpa [runAux, hQ] using hm⟩
  | searchPA k hyp th el ihth ihel =>
    intro done hv
    obtain ⟨m, hv1, j, hj, hj1, hj2⟩ :=
      hyp_rows (encodeProg3 root) (encodeProg3 Q) p0 hyp done _ hv
    let b : Bool := proofSearchPA k (instHyp hyp root Q)
    let x' : ℕ := if b then encodeProg3 th else encodeProg3 el
    let r : Row := mkRow (encodeProg3 (.searchPA k hyp th el)) 0 0 j 0
      (bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el)))) k
      (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) (encodeHyp hyp)
      (bPair (encodeProg3 th) (encodeProg3 el)) (encodeProg3 th) (encodeProg3 el)
    have hjr : tabGet (done ++ m ++ [r, cstRow x']) j = tabGet (done ++ m) j :=
      tabGet_append_lt _ _ hj
    have hbox : BoxCoreV (V := ℕ) false k (tabGet (done ++ m ++ [r, cstRow x']) j 2) ↔
        b = true := by
      rw [hjr, hj2]; exact boxCoreV_nat_iff false k _
    have hv' : ValidTab PLAYS_TAIL_CODE (encodeProg3 root) (encodeProg3 Q) p0
        (done ++ m ++ [r]) x' := by
      refine validTab_snoc hv1 r x' rfl (le_of_lt hj) (Nat.zero_le _) ?_
      rw [rowAt_snoc_iff, rowBodyV_nat_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, rfl, rfl, rfl, hj, ?_, ?_⟩))))
      · show tabGet _ j 1 = encodeHyp hyp
        rw [hjr, hj1]
      · show (BoxCoreV (V := ℕ) false k (tabGet _ j 2) ∧ x' = encodeProg3 th) ∨
          (¬ BoxCoreV (V := ℕ) false k (tabGet _ j 2) ∧ x' = encodeProg3 el)
        rw [hbox]
        cases hb : b
        · exact Or.inr ⟨by simp, by simp [x', hb]⟩
        · exact Or.inl ⟨rfl, by simp [x', hb]⟩
    cases hb : b
    · obtain ⟨more, hm⟩ := ihel (done ++ m ++ [r]) (by simpa [x', hb] using hv')
      refine ⟨m ++ r :: more, ?_⟩
      have : runAux root Q (.searchPA k hyp th el) = runAux root Q el := by
        simp only [runAux]; rw [show proofSearchPA k (instHyp hyp root Q) = false from hb]; rfl
      simpa [this] using hm
    · obtain ⟨more, hm⟩ := ihth (done ++ m ++ [r]) (by simpa [x', hb] using hv')
      refine ⟨m ++ r :: more, ?_⟩
      have : runAux root Q (.searchPA k hyp th el) = runAux root Q th := by
        simp only [runAux]; rw [show proofSearchPA k (instHyp hyp root Q) = true from hb]; rfl
      simpa [this] using hm
  | searchISigma1 k hyp th el ihth ihel =>
    intro done hv
    obtain ⟨m, hv1, j, hj, hj1, hj2⟩ :=
      hyp_rows (encodeProg3 root) (encodeProg3 Q) p0 hyp done _ hv
    let b : Bool := proofSearchISigma1 k (instHyp hyp root Q)
    let x' : ℕ := if b then encodeProg3 th else encodeProg3 el
    let r : Row := mkRow (encodeProg3 (.searchISigma1 k hyp th el)) 0 0 j 0
      (bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el)))) k
      (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) (encodeHyp hyp)
      (bPair (encodeProg3 th) (encodeProg3 el)) (encodeProg3 th) (encodeProg3 el)
    have hjr : tabGet (done ++ m ++ [r, cstRow x']) j = tabGet (done ++ m) j :=
      tabGet_append_lt _ _ hj
    have hbox : BoxCoreV (V := ℕ) true k (tabGet (done ++ m ++ [r, cstRow x']) j 2) ↔
        b = true := by
      rw [hjr, hj2]; exact boxCoreV_nat_iff true k _
    have hv' : ValidTab PLAYS_TAIL_CODE (encodeProg3 root) (encodeProg3 Q) p0
        (done ++ m ++ [r]) x' := by
      refine validTab_snoc hv1 r x' rfl (le_of_lt hj) (Nat.zero_le _) ?_
      rw [rowAt_snoc_iff, rowBodyV_nat_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, rfl, rfl, rfl, rfl, hj, ?_, ?_⟩))))
      · show tabGet _ j 1 = encodeHyp hyp
        rw [hjr, hj1]
      · show (BoxCoreV (V := ℕ) true k (tabGet _ j 2) ∧ x' = encodeProg3 th) ∨
          (¬ BoxCoreV (V := ℕ) true k (tabGet _ j 2) ∧ x' = encodeProg3 el)
        rw [hbox]
        cases hb : b
        · exact Or.inr ⟨by simp, by simp [x', hb]⟩
        · exact Or.inl ⟨rfl, by simp [x', hb]⟩
    cases hb : b
    · obtain ⟨more, hm⟩ := ihel (done ++ m ++ [r]) (by simpa [x', hb] using hv')
      refine ⟨m ++ r :: more, ?_⟩
      have : runAux root Q (.searchISigma1 k hyp th el) = runAux root Q el := by
        simp only [runAux]
        rw [show proofSearchISigma1 k (instHyp hyp root Q) = false from hb]; rfl
      simpa [this] using hm
    · obtain ⟨more, hm⟩ := ihth (done ++ m ++ [r]) (by simpa [x', hb] using hv')
      refine ⟨m ++ r :: more, ?_⟩
      have : runAux root Q (.searchISigma1 k hyp th el) = runAux root Q th := by
        simp only [runAux]
        rw [show proofSearchISigma1 k (instHyp hyp root Q) = true from hb]; rfl
      simpa [this] using hm

/-- A run of `P` against `Q` yields an execution table. -/
theorem playsV_of_run (P Q : Prog3) :
    PlaysV (V := ℕ) PLAYS_TAIL_CODE (encodeProg3 P) (encodeProg3 Q)
      (encodeAction3 (runProg3 P Q)) := by
  have hv0 : ValidTab PLAYS_TAIL_CODE (encodeProg3 P) (encodeProg3 Q) (encodeProg3 P) []
      (encodeProg3 P) := ⟨by simp [tabGet, cstRow], fun i hi => absurd hi (by simp)⟩
  obtain ⟨done, hv⟩ := prog_rows P Q (encodeProg3 P) P [] hv0
  simp only [List.nil_append] at hv
  let all : List Row := done ++ [cstRow (4 * encodeAction3 (runAux P Q P))]
  let f : ℕ → ℕ := fun idx => tabGet all (idx / 12) (idx % 12)
  obtain ⟨c, d, hβ⟩ := crt_beta_exists_list ((List.range (12 * (done.length + 1))).map f)
  have hβ' : ∀ i j, i ≤ done.length → j < 12 → beta c d (12 * i + j) = tabGet all i j := by
    intro i j hi hj
    have hlt : 12 * i + j < ((List.range (12 * (done.length + 1))).map f).length := by
      simp only [List.length_map, List.length_range]; omega
    rw [hβ _ hlt]
    simp only [List.getElem_map, List.getElem_range, f]
    rw [show (12 * i + j) / 12 = i by omega, show (12 * i + j) % 12 = j by omega]
  have hβ0 : ∀ i, i ≤ done.length → beta c d (12 * i) = tabGet all i 0 :=
    fun i hi => hβ' i 0 hi (by decide)
  refine ⟨c, d, done.length, ?_, fun i hi => ?_⟩
  · simp only [foundation_ofNat_nat]
    refine ⟨?_, ?_, encodeAction3_lt _⟩
    · have := hβ0 0 (Nat.zero_le _)
      rw [Nat.mul_zero] at this
      rw [this]; exact hv.1
    · rw [hβ0 _ le_rfl]
      show tabGet (done ++ [cstRow _]) done.length 0 = _
      rw [tabGet_append_len]; rfl
  · obtain ⟨a3, a4, hrow⟩ := hv.2 i hi
    have a3' : tabGet all i 3 ≤ i := by
      show tabGet (done ++ _) i 3 ≤ i
      rw [tabGet_append_lt _ _ hi]; exact a3
    have a4' : tabGet all i 4 ≤ i := by
      show tabGet (done ++ _) i 4 ≤ i
      rw [tabGet_append_lt _ _ hi]; exact a4
    have hi' : i ≤ done.length := le_of_lt hi
    unfold RowOKV
    simp only [foundation_ofNat_nat]
    rw [hβ0 i hi', hβ' i 1 hi' (by decide), hβ' i 2 hi' (by decide), hβ' i 3 hi' (by decide),
      hβ' i 4 hi' (by decide), hβ' i 5 hi' (by decide), hβ' i 6 hi' (by decide),
      hβ' i 7 hi' (by decide), hβ' i 8 hi' (by decide), hβ' i 9 hi' (by decide),
      hβ' i 10 hi' (by decide), hβ' i 11 hi' (by decide), hβ0 (i + 1) hi,
      hβ' _ 1 (le_trans a3' hi') (by decide), hβ' _ 2 (le_trans a3' hi') (by decide),
      hβ' _ 1 (le_trans a4' hi') (by decide), hβ' _ 2 (le_trans a4' hi') (by decide)]
    exact hrow

/-- An execution table computes the run. -/
theorem run_of_playsV (P Q : Prog3) (a : ℕ)
    (h : PlaysV (V := ℕ) PLAYS_TAIL_CODE (encodeProg3 P) (encodeProg3 Q) a) :
    a = encodeAction3 (runProg3 P Q) := by
  obtain ⟨c, d, len, ⟨h0, hlen, _⟩, hrows⟩ := h
  simp only [foundation_ofNat_nat] at hlen
  have hrow := fun i (hi : i < len) => by
    have := hrows i hi
    unfold RowOKV at this
    simp only [foundation_ofNat_nat] at this
    exact (rowBodyV_nat_iff ..).mp this
  -- every row carrying the code of a hypothesis carries the code of its instance
  have H : ∀ i, i < len → ∀ g : HypTemplate, beta c d (12 * i + 1) = encodeHyp g →
      beta c d (12 * i + 2) = sentCode (instHypCode (encodeProg3 P) (encodeProg3 Q) g) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi g hg
      rcases hrow i hi with ⟨_, hw0, hhc, hw1, r1, r2, hcode⟩ | ⟨_, hp1, hhc, hcode, _⟩ |
        ⟨_, hp1, hp2, hhc, hw0, ⟨_, hpw⟩, hcode⟩ | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
      · rw [hhc, hw1] at hg
        cases g with
        | plays s₁ s₂ b =>
          simp only [encodeHyp] at hg
          obtain ⟨e0, e1⟩ := bPair_inj hg
          obtain ⟨e2, e3⟩ := bPair_inj e1
          rw [resV_nat_iff, e2, decodeAgentRef_encode] at r1
          rw [resV_nat_iff, e3, decodeAgentRef_encode] at r2
          rw [hcode, r1, r2, show beta c d (12 * i + 5) = encodeAction3 b by omega,
            playsCodeV_nat]
          rfl
        | not g => have := (bPair_inj hg).1; omega
        | and g₁ g₂ => have := (bPair_inj hg).1; omega
      · rw [hhc] at hg
        cases g with
        | plays s₁ s₂ b => have := (bPair_inj hg).1; have := encodeAction3_lt b; omega
        | not g =>
          have := ih _ hp1 (lt_trans hp1 hi) g (bPair_inj hg).2
          rw [hcode, this, base32DualV_sentCode]; rfl
        | and g₁ g₂ => have := (bPair_inj hg).1; omega
      · rw [hhc, hw0] at hg
        cases g with
        | plays s₁ s₂ b => have := (bPair_inj hg).1; have := encodeAction3_lt b; omega
        | not g => have := (bPair_inj hg).1; omega
        | and g₁ g₂ =>
          obtain ⟨e1, e2⟩ := bPair_inj (bPair_inj hg).2
          have c1 := ih _ hp1 (lt_trans hp1 hi) g₁ e1
          have c2 := ih _ hp2 (lt_trans hp2 hi) g₂ e2
          rw [hcode, hpw, c1, c2, base32PowV_sentCode]
          exact (sentCode_and _ _).symm
      · have := encodeHyp_pos g; omega
      · have := encodeHyp_pos g; omega
      · have := encodeHyp_pos g; omega
  -- the program column always holds a sub-program with the same run
  have Pinv : ∀ i, i ≤ len → ∃ R : Prog3, beta c d (12 * i) = encodeProg3 R ∧
      runAux P Q R = runAux P Q P := by
    intro i
    induction i with
    | zero => intro _; exact ⟨P, by simpa using h0, rfl⟩
    | succ i ih =>
      intro hi
      have hlt : i < len := by omega
      obtain ⟨R, hR, hrun⟩ := ih (le_of_lt hlt)
      rcases hrow i hlt with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hcur, hw0, hw2, hbr⟩ |
        ⟨_, hcur, hw0, hw2, hw4, hp1, hhc1, hbr⟩ | ⟨_, hcur, hw0, hw2, hw4, hp1, hhc1, hbr⟩
      · exact ⟨R, hn.trans hR, hrun⟩
      · exact ⟨R, hn.trans hR, hrun⟩
      · exact ⟨R, hn.trans hR, hrun⟩
      · rw [hR] at hcur
        cases R with
        | const b => simp only [encodeProg3] at hcur; omega
        | eqOpp t th el =>
          simp only [encodeProg3] at hcur
          have e : bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) =
              beta c d (12 * i + 5) := by omega
          rw [hw0, hw2] at e
          obtain ⟨e1, e2⟩ := bPair_inj e
          obtain ⟨e3, e4⟩ := bPair_inj e2
          rcases hbr with ⟨hq, hn⟩ | ⟨hq, hn⟩
          · have hQ : Q = t := encodeProg3_injective (hq.trans e1.symm)
            exact ⟨th, hn.trans e3.symm, by rw [← hrun]; simp [runAux, hQ]⟩
          · have hQ : Q ≠ t := fun h => hq (by rw [h]; exact e1)
            exact ⟨el, hn.trans e4.symm, by rw [← hrun]; simp [runAux, hQ]⟩
        | searchPA k hyp th el => simp only [encodeProg3] at hcur; omega
        | searchISigma1 k hyp th el => simp only [encodeProg3] at hcur; omega
      · rw [hR] at hcur
        cases R with
        | const b => simp only [encodeProg3] at hcur; omega
        | eqOpp t th el => simp only [encodeProg3] at hcur; omega
        | searchPA k hyp th el =>
          simp only [encodeProg3] at hcur
          have e : bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) =
              beta c d (12 * i + 5) := by omega
          rw [hw0, hw2, hw4] at e
          obtain ⟨e1, e2⟩ := bPair_inj e
          obtain ⟨e3, e4⟩ := bPair_inj e2
          obtain ⟨e5, e6⟩ := bPair_inj e4
          have hc := H _ (lt_trans hp1 hlt) hyp (hhc1.trans e3.symm)
          rw [hc, ← e1, boxCoreV_nat_iff] at hbr
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          rcases hbr with ⟨hb, hn⟩ | ⟨hb, hn⟩
          · exact ⟨th, hn.trans e5.symm, by rw [← hrun]; simp [runAux, instHyp, hb]⟩
          · exact ⟨el, hn.trans e6.symm, by rw [← hrun]; simp [runAux, instHyp, hb]⟩
        | searchISigma1 k hyp th el => simp only [encodeProg3] at hcur; omega
      · rw [hR] at hcur
        cases R with
        | const b => simp only [encodeProg3] at hcur; omega
        | eqOpp t th el => simp only [encodeProg3] at hcur; omega
        | searchPA k hyp th el => simp only [encodeProg3] at hcur; omega
        | searchISigma1 k hyp th el =>
          simp only [encodeProg3] at hcur
          have e : bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) =
              beta c d (12 * i + 5) := by omega
          rw [hw0, hw2, hw4] at e
          obtain ⟨e1, e2⟩ := bPair_inj e
          obtain ⟨e3, e4⟩ := bPair_inj e2
          obtain ⟨e5, e6⟩ := bPair_inj e4
          have hc := H _ (lt_trans hp1 hlt) hyp (hhc1.trans e3.symm)
          rw [hc, ← e1, boxCoreV_nat_iff] at hbr
          simp only [↓reduceIte] at hbr
          rcases hbr with ⟨hb, hn⟩ | ⟨hb, hn⟩
          · exact ⟨th, hn.trans e5.symm, by rw [← hrun]; simp [runAux, instHyp, hb]⟩
          · exact ⟨el, hn.trans e6.symm, by rw [← hrun]; simp [runAux, instHyp, hb]⟩
  obtain ⟨R, hR, hrun⟩ := Pinv len le_rfl
  rw [hlen] at hR
  cases R with
  | const b =>
    simp only [encodeProg3] at hR
    rw [runProg3, ← hrun]; simp only [runAux]; omega
  | eqOpp t th el => simp only [encodeProg3] at hR; omega
  | searchPA k hyp th el => simp only [encodeProg3] at hR; omega
  | searchISigma1 k hyp th el => simp only [encodeProg3] at hR; omega

/-- **Adequacy.** `playsSent p q a` is true in `ℕ` exactly when `p` plays `a` against `q`. -/
theorem models_playsSent_iff (p q : Prog3) (a : Action3) :
    ℕ↓[ℒₒᵣ] ⊧ playsSent p q a ↔ runProg3 p q = a := by
  have key : ℕ↓[ℒₒᵣ] ⊧ playsSent p q a ↔
      PlaysV (V := ℕ) PLAYS_TAIL_CODE (encodeProg3 p) (encodeProg3 q) (encodeAction3 a) := by
    change (ℕ ⊧/![] (Semiformula.subst playsWrap ![bnum PLAYS_TAIL_CODE, bnum (encodeProg3 p),
      bnum (encodeProg3 q), bnum (encodeAction3 a)])) ↔ _
    rw [evalb_subst4, ← playsWrap_eval]
    have e : ∀ k : ℕ, (bnum k).valb (![] : Fin 0 → ℕ) = k := fun k => by simp [Semiterm.valb]
    rw [e, e, e, e]
  rw [key]
  constructor
  · intro h
    exact (encodeAction3_injective (run_of_playsV p q _ h)).symm
  · rintro rfl
    exact playsV_of_run p q

/-- The sentence `playsSent p q a` has length linear in the bit lengths of the two programs. -/
theorem sentTokLen_playsSent_le :
    ∃ C D, ∀ p q a, sentTokLen (playsSent p q a) ≤
      C + D * (Nat.log2 (encodeProg3 p) + Nat.log2 (encodeProg3 q)) := by
  refine ⟨22 + (toksOfTerm (bnum PLAYS_TAIL_CODE)).length + (toksOfForm playsBody).length + 9, 6,
    fun p q a => ?_⟩
  rw [playsSent, sentTokLen_playsSentCode]
  have h1 := bnum_tokLen_le (encodeProg3 p)
  have h2 := bnum_tokLen_le (encodeProg3 q)
  have h3 := bnum_tokLen_le (encodeAction3 a)
  have h4 : Nat.log2 (encodeAction3 a) ≤ 1 := by
    by_cases h0 : encodeAction3 a = 0
    · simp [h0]
    · have := (Nat.log2_lt h0).mpr (lt_trans (encodeAction3_lt a) (by decide : 3 < 2 ^ 2))
      omega
  omega

end Adequacy

/-! ### 5. Model-theoretic branch lemmas over `𝗜𝚺₁` and semisentence rank helpers -/

section BranchModels

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `p` is the code of a search node with tag `tag`, budget `k`, hypothesis `hyp` and branches
`th`, `el`. -/
def SearchDecV (tag p k hyp th el x0 r1 r2 : V) : Prop :=
  p = 4 * x0 + tag ∧ BPairRelV k r1 x0 ∧ BPairRelV hyp r2 r1 ∧ BPairRelV th el r2

/-- `hyp` is the code of the hypothesis `plays opp self a` with `a` the action coded `ah`. -/
def HypPlaysDecV (ah : ℕ) (hyp u : V) : Prop :=
  BPairRelV ((ah + 1 : ℕ) : V) u hyp ∧ BPairRelV 1 0 u

/-- The search tag `2` belongs to `𝗣𝗔`, the tag `3` to `𝗜𝚺₁`. -/
def TagOf (restrict : Bool) (tag : V) : Prop :=
  (restrict = false ∧ tag = 2) ∨ (restrict = true ∧ tag = 3)

lemma TagOf.lt {restrict : Bool} {tag : V} (h : TagOf restrict tag) : tag < 4 ∧ tag ≠ 0 ∧ tag ≠ 1 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

/-- Read a table stored as a list, twelve columns per row. -/
lemma beta_table (xs : List V) : ∃ c d : V, ∀ (i j : ℕ) (h : 12 * i + j < xs.length),
    beta c d (12 * (i : V) + (j : V)) = xs[12 * i + j] := by
  obtain ⟨c, d, h⟩ := crt_beta_listV xs
  refine ⟨c, d, fun i j hij => ?_⟩
  have := h (12 * i + j) hij
  simpa [Nat.cast_add, Nat.cast_mul] using this

lemma rowOKV_of
    {c d i T p q cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2 : V}
    (h : RowBodyV T p q i cur hc code p1 p2 w0 w1 w2 w3 w4 w5 w6 nxt hc1 code1 hc2 code2)
    (e0 : beta c d (12 * i) = cur) (e1 : beta c d (12 * i + 1) = hc)
    (e2 : beta c d (12 * i + 2) = code) (e3 : beta c d (12 * i + 3) = p1)
    (e4 : beta c d (12 * i + 4) = p2) (e5 : beta c d (12 * i + 5) = w0)
    (e6 : beta c d (12 * i + 6) = w1) (e7 : beta c d (12 * i + 7) = w2)
    (e8 : beta c d (12 * i + 8) = w3) (e9 : beta c d (12 * i + 9) = w4)
    (e10 : beta c d (12 * i + 10) = w5) (e11 : beta c d (12 * i + 11) = w6)
    (en : beta c d (12 * (i + 1)) = nxt)
    (f1 : beta c d (12 * p1 + 1) = hc1) (f2 : beta c d (12 * p1 + 2) = code1)
    (g1 : beta c d (12 * p2 + 1) = hc2) (g2 : beta c d (12 * p2 + 2) = code2) :
    RowOKV c d i T p q := by
  unfold RowOKV
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, en, f1, f2, g1, g2]
  exact h

local macro "tb" E:ident xs:ident i:num j:num : tactic =>
  `(tactic| (simpa [$xs:ident] using $E:ident $i $j (by simp [$xs:ident])))

/-- A search whose hypothesis `plays opp self ah` is provable within budget takes its `then`
branch; if that branch is the constant `a`, the program plays `a`. -/
theorem playsV_of_box {restrict : Bool} {tag T p q k hyp th el x0 r1 r2 u : V}
    (htag : TagOf restrict tag) (ah a : ℕ) (hah : ah < 3) (ha : a < 3)
    (hdec : SearchDecV tag p k hyp th el x0 r1 r2) (hth : th = 4 * (a : V))
    (hhyp : HypPlaysDecV ah hyp u) (hbox : BoxCoreV restrict k (playsCodeV T q p ah)) :
    PlaysV T p q a := by
  let xs : List V :=
    [p, hyp, playsCodeV T q p ah, 0, 0, ah, u, 1, 0, q, p, 0,
     p, 0, 0, 0, 0, x0, k, r1, hyp, r2, th, el,
     th]
  obtain ⟨c, d, E⟩ := beta_table xs
  have hahV : (ah : V) < 3 := by exact_mod_cast hah
  have haV : (a : V) < 3 := by exact_mod_cast ha
  have row0 : RowBodyV T p q 0 p hyp (playsCodeV T q p ah) 0 0 ah u 1 0 q p 0 p
      hyp (playsCodeV T q p ah) hyp (playsCodeV T q p ah) :=
    Or.inl ⟨rfl, hahV, by simpa using hhyp.1, hhyp.2, Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inl ⟨rfl, rfl⟩, rfl⟩
  have srow : SearchRowV restrict tag 1 p 0 0 x0 k r1 hyp r2 th el th hyp
      (playsCodeV T q p ah) :=
    ⟨rfl, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, by norm_num, rfl, Or.inl ⟨hbox, rfl⟩⟩
  have row1 : RowBodyV T p q 1 p 0 0 0 0 x0 k r1 hyp r2 th el th
      hyp (playsCodeV T q p ah) hyp (playsCodeV T q p ah) := by
    rcases htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl srow))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr srow))))
  refine ⟨c, d, 2, ⟨by tb E xs 0 0, ?_, haV⟩, fun i hi => ?_⟩
  · rw [← hth]; tb E xs 2 0
  · rcases lt_two_cases hi with rfl | rfl
    · exact rowOKV_of row0 (by tb E xs 0 0) (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 3)
        (by tb E xs 0 4) (by tb E xs 0 5) (by tb E xs 0 6) (by tb E xs 0 7) (by tb E xs 0 8)
        (by tb E xs 0 9) (by tb E xs 0 10) (by tb E xs 0 11) (by tb E xs 1 0)
        (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 1) (by tb E xs 0 2)
    · exact rowOKV_of row1 (by tb E xs 1 0) (by tb E xs 1 1) (by tb E xs 1 2) (by tb E xs 1 3)
        (by tb E xs 1 4) (by tb E xs 1 5) (by tb E xs 1 6) (by tb E xs 1 7) (by tb E xs 1 8)
        (by tb E xs 1 9) (by tb E xs 1 10) (by tb E xs 1 11)
        (by rw [one_add_one_eq_two]; tb E xs 2 0)
        (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 1) (by tb E xs 0 2)

/-- At a search node a row either keeps the program or branches on provability. -/
lemma rowOKV_search_cases {restrict : Bool} {tag c d i T p q k hyp th el x0 r1 r2 : V}
    (htag : TagOf restrict tag) (hdec : SearchDecV tag p k hyp th el x0 r1 r2)
    (hrow : RowOKV c d i T p q) (hcur : beta c d (12 * i) = p) :
    beta c d (12 * (i + 1)) = p ∨
      ∃ x, (BoxCoreV restrict k x ∧ beta c d (12 * (i + 1)) = th) ∨
        (¬ BoxCoreV restrict k x ∧ beta c d (12 * (i + 1)) = el) := by
  obtain ⟨hp, hb1, hb2, hb3⟩ := hdec
  obtain ⟨ht4, ht0, ht1⟩ := htag.lt
  unfold RowOKV at hrow
  rw [hcur] at hrow
  have key : ∀ {r : Bool} {t w0 w1 w2 w3 w4 w5 w6 nxt x : V}, t < 4 →
      p = 4 * w0 + t → BPairRelV w1 w2 w0 → BPairRelV w3 w4 w2 → BPairRelV w5 w6 w4 →
      ((BoxCoreV r w1 x ∧ nxt = w5) ∨ (¬ BoxCoreV r w1 x ∧ nxt = w6)) →
      t = tag ∧ ((BoxCoreV r k x ∧ nxt = th) ∨ (¬ BoxCoreV r k x ∧ nxt = el)) := by
    intro r t w0 w1 w2 w3 w4 w5 w6 nxt x ht hc a1 a2 a3 hbr
    obtain ⟨e0, et⟩ := mul_add_rem_inj ht ht4 (hc.symm.trans hp)
    subst e0
    obtain ⟨rfl, rfl⟩ := BPairRelV_inj a1 hb1
    obtain ⟨rfl, rfl⟩ := BPairRelV_inj a2 hb2
    obtain ⟨rfl, rfl⟩ := BPairRelV_inj a3 hb3
    exact ⟨et, hbr⟩
  rcases hrow with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, a1, a2, a3, _, _, hbr⟩ |
    ⟨_, hc, a1, a2, a3, _, _, hbr⟩
  · exact Or.inl hn
  · exact Or.inl hn
  · exact Or.inl hn
  · exact absurd (mul_add_rem_inj (by norm_num) ht4 (hc.symm.trans hp)).2.symm ht1
  · obtain ⟨et, hbr'⟩ := key (by norm_num) hc a1 a2 a3 hbr
    rcases htag with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Or.inr ⟨_, hbr'⟩
    · exact absurd et (by norm_num)
  · obtain ⟨et, hbr'⟩ := key (by norm_num) hc a1 a2 a3 hbr
    rcases htag with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact absurd et (by norm_num)
    · exact Or.inr ⟨_, hbr'⟩

/-- At a constant program every row keeps the program. -/
lemma rowOKV_const {c d i T p q b : V} (hrow : RowOKV c d i T p q)
    (hcur : beta c d (12 * i) = 4 * b) : beta c d (12 * (i + 1)) = 4 * b := by
  unfold RowOKV at hrow
  rw [hcur] at hrow
  have key : ∀ {t w0 : V}, t < 4 → t ≠ 0 → 4 * b = 4 * w0 + t → False := by
    intro t w0 ht ht0 h
    have h' : 4 * w0 + t = 4 * b + 0 := by rw [add_zero]; exact h.symm
    exact ht0 (mul_add_rem_inj ht (by norm_num) h').2
  rcases hrow with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩
  · exact hn
  · exact hn
  · exact hn
  · exact (key (by norm_num) (by norm_num) hc).elim
  · exact (key (by norm_num) (by norm_num) hc).elim
  · exact (key (by norm_num) (by norm_num) hc).elim

/-- A search node with constant branches `b₁`, `b₂` plays `b₁` or `b₂`. -/
theorem playsV_search_const {restrict : Bool} {tag T p q k hyp x0 r1 r2 b₁ b₂ a : V}
    (htag : TagOf restrict tag) (hdec : SearchDecV tag p k hyp (4 * b₁) (4 * b₂) x0 r1 r2)
    (h : PlaysV T p q a) : a = b₁ ∨ a = b₂ := by
  obtain ⟨c, d, len, ⟨h0, hl, _⟩, hrows⟩ := h
  have inv : ∀ i : V, i ≤ len → beta c d (12 * i) = p ∨ beta c d (12 * i) = 4 * b₁ ∨
      beta c d (12 * i) = 4 * b₂ := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; left; simpa using h0
    | succ i ih =>
      intro hle
      have hi : i < len := lt_iff_succ_le.mpr hle
      rcases ih (le_of_lt hi) with hc | hc | hc
      · rcases rowOKV_search_cases htag hdec (hrows i hi) hc with hn | ⟨_, ⟨_, hn⟩ | ⟨_, hn⟩⟩
        · exact Or.inl hn
        · exact Or.inr (Or.inl hn)
        · exact Or.inr (Or.inr hn)
      · exact Or.inr (Or.inl (rowOKV_const (hrows i hi) hc))
      · exact Or.inr (Or.inr (rowOKV_const (hrows i hi) hc))
  have cancel : ∀ {x y : V}, 4 * x = 4 * y → x = y := fun {x y} hxy =>
    (mul_add_rem_inj (m := 4) (r₁ := 0) (r₂ := 0) (by norm_num) (by norm_num)
      (by rw [add_zero, add_zero]; exact hxy)).1
  obtain ⟨ht4, ht0, _⟩ := htag.lt
  rcases inv len (le_refl len) with hc | hc | hc
  · rw [hl, hdec.1] at hc
    have hc' : 4 * x0 + tag = 4 * a + 0 := by rw [add_zero]; exact hc.symm
    exact absurd (mul_add_rem_inj ht4 (by norm_num) hc').2 ht0
  · exact Or.inl (cancel (hl.symm.trans hc))
  · exact Or.inr (cancel (hl.symm.trans hc))

/-- A search node whose budget proves everything plays its `then` branch. -/
theorem playsV_search_allbox {restrict : Bool} {tag T p q k hyp el x0 r1 r2 b₁ a : V}
    (htag : TagOf restrict tag) (hdec : SearchDecV tag p k hyp (4 * b₁) el x0 r1 r2)
    (hall : ∀ x, BoxCoreV restrict k x) (h : PlaysV T p q a) : a = b₁ := by
  obtain ⟨c, d, len, ⟨h0, hl, _⟩, hrows⟩ := h
  have inv : ∀ i : V, i ≤ len → beta c d (12 * i) = p ∨ beta c d (12 * i) = 4 * b₁ := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; left; simpa using h0
    | succ i ih =>
      intro hle
      have hi : i < len := lt_iff_succ_le.mpr hle
      rcases ih (le_of_lt hi) with hc | hc
      · rcases rowOKV_search_cases htag hdec (hrows i hi) hc with hn | ⟨x, ⟨_, hn⟩ | ⟨hx, _⟩⟩
        · exact Or.inl hn
        · exact Or.inr hn
        · exact absurd (hall x) hx
      · exact Or.inr (rowOKV_const (hrows i hi) hc)
  obtain ⟨ht4, ht0, _⟩ := htag.lt
  rcases inv len (le_refl len) with hc | hc
  · rw [hl, hdec.1] at hc
    have hc' : 4 * x0 + tag = 4 * a + 0 := by rw [add_zero]; exact hc.symm
    exact absurd (mul_add_rem_inj ht4 (by norm_num) hc').2 ht0
  · exact (mul_add_rem_inj (m := 4) (r₁ := 0) (r₂ := 0) (by norm_num) (by norm_num)
      (by rw [add_zero, add_zero]; exact hl.symm.trans hc)).1

lemma lt_four_cases {i : V} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have h3 : i ≤ 3 := le_iff_lt_succ.mpr (by simpa [three_add_one_eq_four] using h)
  rcases lt_or_eq_of_le h3 with hlt | rfl
  · have h2 : i ≤ 2 := le_iff_lt_succ.mpr (by simpa [two_add_one_eq_three] using hlt)
    rcases le_two_iff_eq_zero_or_one_or_two.mp h2 with rfl | rfl | rfl <;> simp
  · simp

/-- A search whose hypothesis is not provable falls to its `else` branch; if that is a search
whose hypothesis is provable and whose `then` branch is the constant `a`, the program plays `a`. -/
theorem playsV_of_notBox_box {r₁ r₂ : Bool}
    {tag₁ tag₂ T p q k hypC u thC el x0 r1 r2 k' hypD u' th' el' y0 s1 s2 : V}
    (htag₁ : TagOf r₁ tag₁) (htag₂ : TagOf r₂ tag₂) (ahC ahD a : ℕ)
    (hC3 : ahC < 3) (hD3 : ahD < 3) (ha : a < 3)
    (hdec : SearchDecV tag₁ p k hypC thC el x0 r1 r2) (hhypC : HypPlaysDecV ahC hypC u)
    (hdec' : SearchDecV tag₂ el k' hypD th' el' y0 s1 s2) (hth' : th' = 4 * (a : V))
    (hhypD : HypPlaysDecV ahD hypD u')
    (hnbox : ¬ BoxCoreV r₁ k (playsCodeV T q p ahC))
    (hbox : BoxCoreV r₂ k' (playsCodeV T q p ahD)) : PlaysV T p q a := by
  let xs : List V :=
    [p, hypC, playsCodeV T q p ahC, 0, 0, ahC, u, 1, 0, q, p, 0,
     p, 0, 0, 0, 0, x0, k, r1, hypC, r2, thC, el,
     el, hypD, playsCodeV T q p ahD, 0, 0, ahD, u', 1, 0, q, p, 0,
     el, 0, 0, 2, 0, y0, k', s1, hypD, s2, th', el',
     th']
  obtain ⟨c, d, E⟩ := beta_table xs
  have hCV : (ahC : V) < 3 := by exact_mod_cast hC3
  have hDV : (ahD : V) < 3 := by exact_mod_cast hD3
  have haV : (a : V) < 3 := by exact_mod_cast ha
  have row0 : RowBodyV T p q 0 p hypC (playsCodeV T q p ahC) 0 0 ahC u 1 0 q p 0 p
      hypC (playsCodeV T q p ahC) hypC (playsCodeV T q p ahC) :=
    Or.inl ⟨rfl, hCV, by simpa using hhypC.1, hhypC.2, Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inl ⟨rfl, rfl⟩, rfl⟩
  have srow1 : SearchRowV r₁ tag₁ 1 p 0 0 x0 k r1 hypC r2 thC el el hypC
      (playsCodeV T q p ahC) :=
    ⟨rfl, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, by norm_num, rfl, Or.inr ⟨hnbox, rfl⟩⟩
  have row1 : RowBodyV T p q 1 p 0 0 0 0 x0 k r1 hypC r2 thC el el
      hypC (playsCodeV T q p ahC) hypC (playsCodeV T q p ahC) := by
    rcases htag₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl srow1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr srow1))))
  have row2 : RowBodyV T p q 2 el hypD (playsCodeV T q p ahD) 0 0 ahD u' 1 0 q p 0 el
      hypC (playsCodeV T q p ahC) hypC (playsCodeV T q p ahC) :=
    Or.inl ⟨rfl, hDV, by simpa using hhypD.1, hhypD.2, Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inl ⟨rfl, rfl⟩, rfl⟩
  have srow3 : SearchRowV r₂ tag₂ 3 el 0 2 y0 k' s1 hypD s2 th' el' th' hypD
      (playsCodeV T q p ahD) :=
    ⟨rfl, hdec'.1, hdec'.2.1, hdec'.2.2.1, hdec'.2.2.2, by norm_num, rfl, Or.inl ⟨hbox, rfl⟩⟩
  have row3 : RowBodyV T p q 3 el 0 0 2 0 y0 k' s1 hypD s2 th' el' th'
      hypD (playsCodeV T q p ahD) hypC (playsCodeV T q p ahC) := by
    rcases htag₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl srow3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr srow3))))
  refine ⟨c, d, 4, ⟨by tb E xs 0 0, ?_, haV⟩, fun i hi => ?_⟩
  · rw [← hth']; tb E xs 4 0
  · rcases lt_four_cases hi with rfl | rfl | rfl | rfl
    · exact rowOKV_of row0 (by tb E xs 0 0) (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 3)
        (by tb E xs 0 4) (by tb E xs 0 5) (by tb E xs 0 6) (by tb E xs 0 7) (by tb E xs 0 8)
        (by tb E xs 0 9) (by tb E xs 0 10) (by tb E xs 0 11) (by tb E xs 1 0)
        (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 1) (by tb E xs 0 2)
    · exact rowOKV_of row1 (by tb E xs 1 0) (by tb E xs 1 1) (by tb E xs 1 2) (by tb E xs 1 3)
        (by tb E xs 1 4) (by tb E xs 1 5) (by tb E xs 1 6) (by tb E xs 1 7) (by tb E xs 1 8)
        (by tb E xs 1 9) (by tb E xs 1 10) (by tb E xs 1 11)
        (by rw [one_add_one_eq_two]; tb E xs 2 0)
        (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 1) (by tb E xs 0 2)
    · exact rowOKV_of row2 (by tb E xs 2 0) (by tb E xs 2 1) (by tb E xs 2 2) (by tb E xs 2 3)
        (by tb E xs 2 4) (by tb E xs 2 5) (by tb E xs 2 6) (by tb E xs 2 7) (by tb E xs 2 8)
        (by tb E xs 2 9) (by tb E xs 2 10) (by tb E xs 2 11)
        (by rw [two_add_one_eq_three]; tb E xs 3 0)
        (by tb E xs 0 1) (by tb E xs 0 2) (by tb E xs 0 1) (by tb E xs 0 2)
    · exact rowOKV_of row3 (by tb E xs 3 0) (by tb E xs 3 1) (by tb E xs 3 2) (by tb E xs 3 3)
        (by tb E xs 3 4) (by tb E xs 3 5) (by tb E xs 3 6) (by tb E xs 3 7) (by tb E xs 3 8)
        (by tb E xs 3 9) (by tb E xs 3 10) (by tb E xs 3 11)
        (by rw [three_add_one_eq_four]; tb E xs 4 0)
        (by tb E xs 2 1) (by tb E xs 2 2) (by tb E xs 0 1) (by tb E xs 0 2)

end BranchModels

section SearchSemisentences

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma rk_imp {n : ℕ} {φ ψ : ArithmeticSemisentence n} {s p : ℕ} (h₁ : RankLE φ p s)
    (h₂ : RankLE ψ s p) : RankLE (φ 🡒 ψ) s p := bpRanks_imp_le ⟨h₁.2, h₁.1⟩ h₂

/-- Tag of a search node: `2` for `𝗣𝗔`, `3` for `𝗜𝚺₁`. -/
def searchTag (restrict : Bool) : ℕ := if restrict then 3 else 2

lemma tagOf_searchTag {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (restrict : Bool) :
    TagOf restrict ((searchTag restrict : ℕ) : V) := by
  cases restrict
  · exact Or.inl ⟨rfl, by simp [searchTag]⟩
  · exact Or.inr ⟨rfl, by simp [searchTag]⟩

/-- `p = 4 * x0 + tag`, `x0 = ⟨k, r1⟩`, `r1 = ⟨hyp, r2⟩`, `r2 = ⟨th, el⟩`. -/
def searchDecA {n : ℕ} (tag p k hyp th el x0 r1 r2 : ArithTerm n) : ArithmeticSemisentence n :=
  eqA p (tAdd (tMul (tNum 4) x0) tag) ⋏ (bpA k r1 x0 ⋏ (bpA hyp r2 r1 ⋏ bpA th el r2))

lemma eval_searchDecA {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}
    (tag p k hyp th el x0 r1 r2 : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (searchDecA tag p k hyp th el x0 r1 r2) ↔
      SearchDecV (tag.valb e) (p.valb e) (k.valb e) (hyp.valb e) (th.valb e) (el.valb e)
        (x0.valb e) (r1.valb e) (r2.valb e) := by
  simp only [searchDecA, eqA, bpA, evalb_and, evalb_subst3, SmallD0.eval_eq, bPairSemi_eval,
    tAdd_valb, tMul_valb, tNum_valb, Nat.cast_ofNat, SearchDecV]

lemma rk_bpA {n : ℕ} (a b z : ArithTerm n) : RankLE (bpA a b z) 1 2 :=
  rk_subst bpRanks_bPairSemi _

lemma rk_searchDecA {n : ℕ} (tag p k hyp th el x0 r1 r2 : ArithTerm n) :
    RankLE (searchDecA tag p k hyp th el x0 r1 r2) 1 2 :=
  rk_and (rk_d0 _ _ _) (rk_and (rk_bpA _ _ _) (rk_and (rk_bpA _ _ _) (rk_bpA _ _ _)))

lemma rk_pcA {n : ℕ} (T x y a code : ArithTerm n) : RankLE (pcA T x y a code) 1 2 :=
  rk_subst rk_playsCodeSemi _

lemma rk_playsA {n : ℕ} (v : Fin 3 → ArithTerm n) : RankLE (Semiformula.subst playsSemi v) 3 4 :=
  rk_subst rk_playsSemi v

end SearchSemisentences

end SOA.Agency.OpenSource.CDEBotPA
