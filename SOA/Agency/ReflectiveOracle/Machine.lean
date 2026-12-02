import Mathlib.Topology.Order.ProjIcc
import SOA.Topology.Brouwer
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Probabilistic oracle machines and reflective oracles

Finite execution trees give the probabilities of acceptance and rejection for partial
programs. Reflection at strict rational thresholds admits extensions on any query set
by finite-dimensional Brouwer fixed points and compactness. The liar query forces a
nontrivial random answer. See Fallenstein, Taylor and Christiano, arXiv:1508.04145.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Topology SOA.Solomonoff Encodable Denumerable
open Nat.Partrec (Code)

/-- A nonnegative rational with denominator `denPred + 1`. -/
structure RatThresh where
  num : ℕ
  denPred : ℕ
  deriving DecidableEq, Inhabited

def RatThresh.equivPair : RatThresh ≃ ℕ × ℕ where
  toFun t := (t.num, t.denPred)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RatThresh := Primcodable.ofEquiv _ RatThresh.equivPair

/-- Interpret the encoded threshold as a real number. -/
noncomputable def threshVal (p : RatThresh) : ℝ := p.num / ((p.denPred : ℝ) + 1)

@[simp] theorem threshVal_mem_Icc_iff (t : RatThresh) :
    threshVal t ∈ Set.Icc (0 : ℝ) 1 ↔ t.num ≤ t.denPred + 1 := by
  unfold threshVal
  have hd : 0 < (t.denPred : ℝ) + 1 := by positivity
  constructor
  · intro h
    exact_mod_cast (div_le_one hd).1 h.2
  · intro h
    exact ⟨by positivity, (div_le_one hd).2 (by exact_mod_cast h)⟩

def halfThresh : RatThresh := ⟨1, 1⟩

@[simp] theorem threshVal_halfThresh : threshVal halfThresh = 1 / 2 := by
  norm_num [threshVal, halfThresh]

/-- Ask whether the machine accepts its input with probability above a rational threshold. -/
structure Query where
  machine : Code
  input : ℕ
  threshold : RatThresh
  deriving Inhabited

def Query.equivProd : Query ≃ Code × ℕ × RatThresh where
  toFun q := (q.machine, q.input, q.threshold)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Query := Primcodable.ofEquiv _ Query.equivProd
instance : DecidableEq Query := Encodable.decidableEqOfEncodable _

/-- A primitive Bernoulli draw uses a rational coin or an oracle query. -/
inductive OracleDraw
  | coin (bias : RatThresh)
  | query (question : Query)
  deriving DecidableEq, Inhabited

def OracleDraw.equivSum : OracleDraw ≃ RatThresh ⊕ Query where
  toFun | .coin r => .inl r | .query q => .inr q
  invFun | .inl r => .coin r | .inr q => .query q
  left_inv d := by cases d <;> rfl
  right_inv s := by cases s <;> rfl

instance : Primcodable OracleDraw := Primcodable.ofEquiv _ OracleDraw.equivSum

/-- One instruction returned by a machine after reading its transcript. -/
inductive OracleCmd
  | halt (result : Bool)
  | draw (source : OracleDraw)
  deriving DecidableEq, Inhabited

def OracleCmd.equivSum : OracleCmd ≃ Bool ⊕ OracleDraw where
  toFun | .halt b => .inl b | .draw d => .inr d
  invFun | .inl b => .halt b | .inr d => .draw d
  left_inv c := by cases c <;> rfl
  right_inv s := by cases s <;> rfl

instance : Primcodable OracleCmd := Primcodable.ofEquiv _ OracleCmd.equivSum

theorem RatThresh.primrec_mk : Primrec₂ RatThresh.mk := Primrec.of_equiv_symm (e := RatThresh.equivPair)
theorem Query.primrec_mk : Primrec fun p : Code × ℕ × RatThresh => Query.mk p.1 p.2.1 p.2.2 :=
  Primrec.of_equiv_symm (e := Query.equivProd)
theorem OracleDraw.primrec_coin : Primrec OracleDraw.coin :=
  (Primrec.of_equiv_symm (e := OracleDraw.equivSum)).comp Primrec.sumInl
theorem OracleDraw.primrec_query : Primrec OracleDraw.query :=
  (Primrec.of_equiv_symm (e := OracleDraw.equivSum)).comp Primrec.sumInr
theorem OracleCmd.primrec_halt : Primrec OracleCmd.halt :=
  (Primrec.of_equiv_symm (e := OracleCmd.equivSum)).comp Primrec.sumInl
theorem OracleCmd.primrec_draw : Primrec OracleCmd.draw :=
  (Primrec.of_equiv_symm (e := OracleCmd.equivSum)).comp Primrec.sumInr

/-- Structural computability for encoded probabilistic instructions. -/
macro "oracle_computable" : tactic =>
  `(tactic| computable_tac [RatThresh.primrec_mk, Query.primrec_mk, OracleDraw.primrec_coin,
    OracleDraw.primrec_query, OracleCmd.primrec_halt, OracleCmd.primrec_draw])

/-- Clamp a real number into `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one t

theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one t).property

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_subtype_val.comp continuous_projIcc

@[simp] theorem clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, Set.coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]

noncomputable def OracleDraw.prob (O : Query → ℝ) : OracleDraw → ℝ
  | .coin r => clamp01 (threshVal r)
  | .query q => clamp01 (O q)

theorem OracleDraw.prob_mem_Icc (O : Query → ℝ) (d : OracleDraw) :
    d.prob O ∈ Set.Icc (0 : ℝ) 1 := by cases d <;> apply clamp01_mem_Icc

/-- One Bernoulli draw mixes the joint accept/reject masses of its two continuations. -/
def mixPair (p : ℝ) (t f : ℝ × ℝ) : ℝ × ℝ :=
  (p*t.1 + (1-p)*f.1, p*t.2 + (1-p)*f.2)

/-- Finite-horizon evaluation of `M : Code` on input `x` with step fuel `fuel` and interaction
tree depth `d` against oracle `O : Query → ℝ`, returning `(P(output = true), P(output = false))`. -/
noncomputable def evalTree (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ℕ → List Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, trace =>
    match Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
    | none => (0, 0)
    | some (OracleCmd.halt true) => (1, 0)
    | some (OracleCmd.halt false) => (0, 1)
    | some (.draw d₀) =>
      mixPair (d₀.prob O) (evalTree fuel M x O d (trace ++ [true]))
        (evalTree fuel M x O d (trace ++ [false]))

@[simp] theorem evalTree_zero (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) (trace : List Bool) :
    evalTree fuel M x O 0 trace = (0, 0) := rfl

@[simp] theorem evalTree_succ (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) (d : ℕ)
    (trace : List Bool) :
    evalTree fuel M x O (d + 1) trace =
      match Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      | none => (0, 0)
      | some (OracleCmd.halt true) => (1, 0)
      | some (OracleCmd.halt false) => (0, 1)
      | some (.draw d₀) =>
        mixPair (d₀.prob O) (evalTree fuel M x O d (trace ++ [true]))
          (evalTree fuel M x O d (trace ++ [false])) := rfl

theorem evalTree_bounds (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (d : ℕ) (trace : List Bool),
      0 ≤ (evalTree fuel M x O d trace).1 ∧
      0 ≤ (evalTree fuel M x O d trace).2 ∧
      (evalTree fuel M x O d trace).1 + (evalTree fuel M x O d trace).2 ≤ 1
  | 0, _ => by simp [evalTree]
  | d + 1, trace => by
    simp only [evalTree]
    rcases Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      _ | (b | draw)
    · simp
    · cases b <;> simp
    · obtain ⟨ht1, ht2, hts⟩ := evalTree_bounds fuel M x O d (trace ++ [true])
      obtain ⟨hf1, hf2, hfs⟩ := evalTree_bounds fuel M x O d (trace ++ [false])
      obtain ⟨hp0, hp1⟩ := draw.prob_mem_Icc O
      dsimp only [mixPair]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem evalTree_mono {fuel₁ fuel₂ : ℕ} (hf : fuel₁ ≤ fuel₂) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ (trace : List Bool),
      (evalTree fuel₁ M x O d₁ trace).1 ≤ (evalTree fuel₂ M x O d₂ trace).1 ∧
      (evalTree fuel₁ M x O d₁ trace).2 ≤ (evalTree fuel₂ M x O d₂ trace).2
  | 0, d₂, _, trace => by
    obtain ⟨h1, h2, _⟩ := evalTree_bounds fuel₂ M x O d₂ trace
    exact ⟨h1, h2⟩
  | d₁ + 1, 0, hd, _ => absurd hd (Nat.not_succ_le_zero _)
  | d₁ + 1, d₂ + 1, hd, trace => by
    have hd' : d₁ ≤ d₂ := Nat.le_of_succ_le_succ hd
    simp only [evalTree]
    rcases hev : Code.evaln fuel₁ M (encode (x, trace)) with _ | v
    · obtain ⟨h1, h2, _⟩ := evalTree_bounds (fuel₂) M x O (d₂ + 1) trace
      simpa [evalTree, hev] using ⟨h1, h2⟩
    · have hev₂ : Code.evaln fuel₂ M (encode (x, trace)) = some v :=
        Code.evaln_mono hf hev
      have hbind₁ : (some v >>= decode (α := OracleCmd)) = decode (α := OracleCmd) v := rfl
      rw [hev₂, hbind₁]
      rcases decode (α := OracleCmd) v with _ | (b | draw)
      · exact ⟨le_rfl, le_rfl⟩
      · cases b <;> exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨ht1, ht2⟩ := evalTree_mono hf M x O hd' (trace ++ [true])
        obtain ⟨hf1, hf2⟩ := evalTree_mono hf M x O hd' (trace ++ [false])
        obtain ⟨hp0, hp1⟩ := draw.prob_mem_Icc O
        dsimp only [mixPair]
        exact ⟨by nlinarith, by nlinarith⟩

/-- Horizon-`n` probability that `M` on `x` halts with `true` (`1`) against oracle `O`. -/
noncomputable def haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) : ℝ :=
  (evalTree n M x O n []).1

/-- Horizon-`n` probability that `M` on `x` halts with `false` (`0`) against oracle `O`. -/
noncomputable def haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) : ℝ :=
  (evalTree n M x O n []).2

theorem monotone_haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) :
    Monotone (haltProbTrue M x O) :=
  fun _ _ hnm => (evalTree_mono hnm M x O hnm []).1

theorem monotone_haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) :
    Monotone (haltProbFalse M x O) :=
  fun _ _ hnm => (evalTree_mono hnm M x O hnm []).2

theorem haltProb_bounds (M : Code) (x : ℕ) (O : Query → ℝ) (n : ℕ) :
    0 ≤ haltProbTrue M x O n ∧ 0 ≤ haltProbFalse M x O n ∧
    haltProbTrue M x O n + haltProbFalse M x O n ≤ 1 :=
  evalTree_bounds n M x O n []

theorem continuous_evalTree_icc (fuel : ℕ) (M : Code) (x : ℕ) :
    ∀ (d : ℕ) (trace : List Bool),
      Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
        evalTree fuel M x (fun q => (O q : ℝ)) d trace)
  | 0, _ => continuous_const
  | d + 1, trace => by
    simp only [evalTree]
    rcases Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      _ | (b | draw)
    · exact continuous_const
    · cases b <;> exact continuous_const
    · have ht := continuous_evalTree_icc fuel M x d (trace ++ [true])
      have hf := continuous_evalTree_icc fuel M x d (trace ++ [false])
      have hp : Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 => draw.prob (fun q => (O q : ℝ))) := by
        cases draw with
        | coin _ => exact continuous_const
        | query q => exact continuous_clamp01.comp (continuous_subtype_val.comp (continuous_apply q))
      exact Continuous.prodMk
        ((hp.mul (continuous_fst.comp ht)).add
          ((continuous_const.sub hp).mul (continuous_fst.comp hf)))
        ((hp.mul (continuous_snd.comp ht)).add
          ((continuous_const.sub hp).mul (continuous_snd.comp hf)))

theorem continuous_haltProbTrue_icc (M : Code) (x : ℕ) (n : ℕ) :
    Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
      haltProbTrue M x (fun q => (O q : ℝ)) n) :=
  continuous_fst.comp (continuous_evalTree_icc n M x n [])

theorem continuous_haltProbFalse_icc (M : Code) (x : ℕ) (n : ℕ) :
    Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 =>
      haltProbFalse M x (fun q => (O q : ℝ)) n) :=
  continuous_snd.comp (continuous_evalTree_icc n M x n [])

/-- Asymptotic probability `P(M^O(x) = 1)` (`1508.04145` §2, `1609.05058` §2.2). -/
noncomputable def acceptProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  ⨆ n, haltProbTrue M x O n

/-- Asymptotic probability `P(M^O(x) = 0)`. -/
noncomputable def rejectProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  ⨆ n, haltProbFalse M x O n

theorem bddAbove_haltProbTrue (M : Code) (x : ℕ) (O : Query → ℝ) :
    BddAbove (Set.range (haltProbTrue M x O)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; linarith [haltProb_bounds M x O n]⟩

theorem bddAbove_haltProbFalse (M : Code) (x : ℕ) (O : Query → ℝ) :
    BddAbove (Set.range (haltProbFalse M x O)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; linarith [haltProb_bounds M x O n]⟩

theorem acceptProb_nonneg (M : Code) (x : ℕ) (O : Query → ℝ) :
    0 ≤ acceptProb M x O :=
  Real.iSup_nonneg fun n => (haltProb_bounds M x O n).1

theorem rejectProb_nonneg (M : Code) (x : ℕ) (O : Query → ℝ) :
    0 ≤ rejectProb M x O :=
  Real.iSup_nonneg fun n => (haltProb_bounds M x O n).2.1

theorem acceptProb_add_rejectProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    acceptProb M x O + rejectProb M x O ≤ 1 := by
  have h1 : acceptProb M x O ≤ 1 - rejectProb M x O := by
    refine ciSup_le fun n => ?_
    rw [le_sub_iff_add_le']
    have h2 : rejectProb M x O ≤ 1 - haltProbTrue M x O n := by
      refine ciSup_le fun m => ?_
      have hn := monotone_haltProbTrue M x O (le_max_left n m)
      have hm := monotone_haltProbFalse M x O (le_max_right n m)
      have hb := (haltProb_bounds M x O (max n m)).2.2
      linarith
    linarith
  linarith

theorem acceptProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    acceptProb M x O ≤ 1 := by
  linarith [acceptProb_add_rejectProb_le_one M x O, rejectProb_nonneg M x O]

theorem rejectProb_le_one (M : Code) (x : ℕ) (O : Query → ℝ) :
    rejectProb M x O ≤ 1 := by
  linarith [acceptProb_add_rejectProb_le_one M x O, acceptProb_nonneg M x O]

/-- Denotational tree evaluation of a total command specification `cmd : List Bool → OracleCmd`
at depth `d`. -/
noncomputable def specTree (cmd : List Bool → OracleCmd) (O : Query → ℝ) :
    ℕ → List Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, trace =>
    match cmd trace with
    | OracleCmd.halt true => (1, 0)
    | OracleCmd.halt false => (0, 1)
    | .draw d₀ =>
      mixPair (d₀.prob O) (specTree cmd O d (trace ++ [true]))
        (specTree cmd O d (trace ++ [false]))

@[simp] theorem specTree_zero (cmd : List Bool → OracleCmd) (O : Query → ℝ) (trace : List Bool) :
    specTree cmd O 0 trace = (0, 0) := rfl

@[simp] theorem specTree_succ (cmd : List Bool → OracleCmd) (O : Query → ℝ) (d : ℕ)
    (trace : List Bool) :
    specTree cmd O (d + 1) trace =
      match cmd trace with
      | OracleCmd.halt true => (1, 0)
      | OracleCmd.halt false => (0, 1)
      | .draw d₀ =>
        mixPair (d₀.prob O) (specTree cmd O d (trace ++ [true]))
          (specTree cmd O d (trace ++ [false])) := rfl

/-- `cmd` halts on every branch within remaining tree depth `D` starting from `trace`. -/
inductive IsBoundedCmd : ℕ → (List Bool → OracleCmd) → List Bool → Prop
  | halt {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (b : Bool) :
      cmd trace = OracleCmd.halt b → IsBoundedCmd (D + 1) cmd trace
  | draw {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (d : OracleDraw) :
      cmd trace = .draw d →
      IsBoundedCmd D cmd (trace ++ [true]) → IsBoundedCmd D cmd (trace ++ [false]) →
      IsBoundedCmd (D + 1) cmd trace

theorem evalTree_le_specTree {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (O : Query → ℝ) :
    ∀ {D : ℕ} {trace : List Bool}, IsBoundedCmd D cmd trace →
      (∀ t, Code.eval M (encode (x, t)) = Part.some (encode (cmd t))) →
      ∀ (fuel d : ℕ),
        (evalTree fuel M x O d trace).1 ≤ (specTree cmd O D trace).1 ∧
        (evalTree fuel M x O d trace).2 ≤ (specTree cmd O D trace).2 ∧
        (specTree cmd O D trace).1 + (specTree cmd O D trace).2 = 1 := by
  intro D trace hB
  induction hB with
  | @halt D₀ cmd trace b hb =>
    intro hc fuel d
    have hsum : (specTree cmd O (D₀ + 1) trace).1 + (specTree cmd O (D₀ + 1) trace).2 = 1 := by
      cases b <;> simp [specTree, hb]
    cases d with
    | zero =>
      cases b <;> simp [evalTree, specTree, hb]
    | succ d' =>
      simp only [evalTree, specTree, hb]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        cases b <;> simp
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek _
        rw [hbs, hb]
        cases b <;> simp
  | @draw D₀ cmd trace d₀ hr _ _ iht ihf =>
    intro hc fuel d
    obtain ⟨h0_t1, h0_t2, hsum_t⟩ := iht hc 0 0
    obtain ⟨h0_f1, h0_f2, hsum_f⟩ := ihf hc 0 0
    obtain ⟨hp0, hp1⟩ := d₀.prob_mem_Icc O
    cases d with
    | zero =>
      simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2 ⊢
      simp only [specTree, hr]
      dsimp only [mixPair]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    | succ d' =>
      simp only [evalTree]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2
        have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        simp only [specTree, hr]
        dsimp only [mixPair]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek (cmd trace)
        rw [hbs, hr]
        obtain ⟨ht1, ht2, _⟩ := iht hc fuel d'
        obtain ⟨hf1, hf2, _⟩ := ihf hc fuel d'
        simp only [specTree, hr]
        dsimp only [mixPair]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem exists_fuel_evalTree_eq_specTree {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (O : Query → ℝ) :
    ∀ {D : ℕ} {trace : List Bool}, IsBoundedCmd D cmd trace →
      (∀ t, Code.eval M (encode (x, t)) = Part.some (encode (cmd t))) →
      ∃ F : ℕ, ∀ fuel ≥ F, ∀ d ≥ D, evalTree fuel M x O d trace = specTree cmd O D trace := by
  intro D trace hB
  induction hB with
  | @halt D₀ cmd trace b hb =>
    intro hc
    have hmem : encode (cmd trace) ∈ Code.eval M (encode (x, trace)) := by
      rw [hc trace, Part.mem_some_iff]
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
    refine ⟨s, fun fuel hfuel d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hev : Code.evaln fuel M (encode (x, trace)) = some (encode (cmd trace)) :=
      Code.evaln_mono hfuel hs
    have hbs : (Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd)) =
        some (cmd trace) := by
      rw [hev]
      change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
      exact encodek (cmd trace)
    simp only [evalTree, specTree, hbs, hb]
    cases b <;> rfl
  | @draw D₀ cmd trace d₀ hr _ _ iht ihf =>
    intro hc
    have hmem : encode (cmd trace) ∈ Code.eval M (encode (x, trace)) := by
      rw [hc trace, Part.mem_some_iff]
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
    obtain ⟨Ft, hFt⟩ := iht hc
    obtain ⟨Ff, hFf⟩ := ihf hc
    refine ⟨max s (max Ft Ff), fun fuel hfuel d hd => ?_⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd' : D₀ ≤ d' := by omega
    have hev : Code.evaln fuel M (encode (x, trace)) = some (encode (cmd trace)) :=
      Code.evaln_mono ((le_max_left _ _).trans hfuel) hs
    have hbs : (Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd)) =
        some (cmd trace) := by
      rw [hev]
      change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
      exact encodek (cmd trace)
    have het := hFt fuel ((le_max_left _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    have hef := hFf fuel ((le_max_right _ _).trans ((le_max_right _ _).trans hfuel)) d' hd'
    simp only [evalTree, specTree, hbs, hr, het, hef]

/-- Acceptance probability of a bounded-depth probabilistic oracle machine equals
`(specTree cmd O D []).1`. -/
theorem acceptProb_of_bounded {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (hc : ∀ trace, Code.eval M (encode (x, trace)) = Part.some (encode (cmd trace)))
    {D : ℕ} (hB : IsBoundedCmd D cmd []) (O : Query → ℝ) :
    acceptProb M x O = (specTree cmd O D []).1 := by
  obtain ⟨F, hF⟩ := exists_fuel_evalTree_eq_specTree O hB hc
  set N₀ := max F D
  have heq_N₀ : evalTree N₀ M x O N₀ [] = specTree cmd O D [] :=
    hF N₀ (le_max_left F D) N₀ (le_max_right F D)
  apply le_antisymm
  · refine ciSup_le fun n => (evalTree_le_specTree O hB hc n n).1
  · rw [← heq_N₀]
    exact le_ciSup (bddAbove_haltProbTrue M x O) N₀

/-- Rejection probability of a bounded-depth probabilistic oracle machine equals
`(specTree cmd O D []).2`. -/
theorem rejectProb_of_bounded {M : Code} {x : ℕ} {cmd : List Bool → OracleCmd}
    (hc : ∀ trace, Code.eval M (encode (x, trace)) = Part.some (encode (cmd trace)))
    {D : ℕ} (hB : IsBoundedCmd D cmd []) (O : Query → ℝ) :
    rejectProb M x O = (specTree cmd O D []).2 := by
  obtain ⟨F, hF⟩ := exists_fuel_evalTree_eq_specTree O hB hc
  set N₀ := max F D
  have heq_N₀ : evalTree N₀ M x O N₀ [] = specTree cmd O D [] :=
    hF N₀ (le_max_left F D) N₀ (le_max_right F D)
  apply le_antisymm
  · refine ciSup_le fun n => (evalTree_le_specTree O hB hc n n).2.1
  · rw [← heq_N₀]
    exact le_ciSup (bddAbove_haltProbFalse M x O) N₀

/-- Every bounded-depth probabilistic oracle machine halts almost surely. -/
theorem acceptProb_add_rejectProb_eq_one_of_bounded {M : Code} {x : ℕ}
    {cmd : List Bool → OracleCmd}
    (hc : ∀ trace, Code.eval M (encode (x, trace)) = Part.some (encode (cmd trace)))
    {D : ℕ} (hB : IsBoundedCmd D cmd []) (O : Query → ℝ) :
    acceptProb M x O + rejectProb M x O = 1 := by
  rw [acceptProb_of_bounded hc hB O, rejectProb_of_bounded hc hB O]
  exact (evalTree_le_specTree O hB hc 0 0).2.2

/-- Two oracle machines whose step evaluations `Code.eval M (encode (x, trace))` agree on every
transcript `trace` induce identical asymptotic `acceptProb` and `rejectProb`. -/
theorem acceptProb_rejectProb_eq_of_eval_eq {M₁ M₂ : Code} {x₁ x₂ : ℕ}
    (heq : ∀ trace : List Bool, Code.eval M₁ (encode (x₁, trace)) =
      Code.eval M₂ (encode (x₂, trace)))
    (O : Query → ℝ) :
    acceptProb M₁ x₁ O = acceptProb M₂ x₂ O ∧
    rejectProb M₁ x₁ O = rejectProb M₂ x₂ O := by
  have hle : ∀ {A B : Code} {y₁ y₂ : ℕ},
      (∀ trace : List Bool, Code.eval A (encode (y₁, trace)) = Code.eval B (encode (y₂, trace))) →
      acceptProb A y₁ O ≤ acceptProb B y₂ O ∧ rejectProb A y₁ O ≤ rejectProb B y₂ O := by
    intro A B y₁ y₂ hAB
    have htree : ∀ (d fuel₁ : ℕ) (trace : List Bool),
        ∃ fuel₂ : ℕ, ∀ f ≥ fuel₂,
          (evalTree fuel₁ A y₁ O d trace).1 ≤ (evalTree f B y₂ O d trace).1 ∧
          (evalTree fuel₁ A y₁ O d trace).2 ≤ (evalTree f B y₂ O d trace).2 := by
      intro d
      induction d with
      | zero => intro _ _; exact ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
      | succ d ih =>
        intro fuel₁ trace
        rcases hev₁ : Code.evaln fuel₁ A (encode (y₁, trace)) with _ | v
        · refine ⟨0, fun f _ => ?_⟩
          obtain ⟨hb1, hb2, _⟩ := evalTree_bounds f B y₂ O (d + 1) trace
          have h0 : evalTree fuel₁ A y₁ O (d + 1) trace = (0, 0) := by
            rw [evalTree, hev₁]; rfl
          rw [h0]
          exact ⟨hb1, hb2⟩
        · have hv_mem : v ∈ Code.eval B (encode (y₂, trace)) := by
            rw [← hAB trace]
            exact Code.evaln_sound hev₁
          obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv_mem
          obtain ⟨Ft, hFt⟩ := ih fuel₁ (trace ++ [true])
          obtain ⟨Ff, hFf⟩ := ih fuel₁ (trace ++ [false])
          refine ⟨max s (max Ft Ff), fun f hf => ?_⟩
          have hev₂ : Code.evaln f B (encode (y₂, trace)) = some v :=
            Code.evaln_mono ((le_max_left _ _).trans hf) hs
          simp only [evalTree, hev₁, hev₂]
          have hbind : (some v >>= decode (α := OracleCmd)) = decode (α := OracleCmd) v := rfl
          rw [hbind]
          obtain ⟨ht1, ht2⟩ := hFt f ((le_max_left _ _).trans ((le_max_right _ _).trans hf))
          obtain ⟨hf1, hf2⟩ := hFf f ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
          rcases decode (α := OracleCmd) v with _ | (b | draw)
          · exact ⟨le_rfl, le_rfl⟩
          · cases b <;> exact ⟨le_rfl, le_rfl⟩
          · obtain ⟨hp0, hp1⟩ := draw.prob_mem_Icc O
            dsimp only [mixPair]
            exact ⟨by nlinarith, by nlinarith⟩
    constructor
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).1
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).1
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbTrue B y₂ O) N)
    · refine ciSup_le fun n => ?_
      obtain ⟨fuel₂, hf₂⟩ := htree n n []
      set N := max n fuel₂
      have h1 := (hf₂ N (le_max_right n fuel₂)).2
      have h2 := (evalTree_mono (le_rfl : N ≤ N) B y₂ O (le_max_left n fuel₂) []).2
      exact (h1.trans h2).trans (le_ciSup (bddAbove_haltProbFalse B y₂ O) N)
  obtain ⟨h12_a, h12_r⟩ := hle heq
  obtain ⟨h21_a, h21_r⟩ := hle (fun tr => (heq tr).symm)
  exact ⟨le_antisymm h12_a h21_a, le_antisymm h12_r h21_r⟩

/-- **Fallenstein–Taylor / Leike–Taylor–Fallenstein Reflective Consistency**
(`1508.04145` Def. 2.2 & §7, `1609.05058` Def. 2) on a query subset `R : Set Query`:
* Every oracle probability `O q` lies in `[0, 1]`;
* For `⟨M, x, p⟩ ∈ R`, if `P(M^O(x) = 1) > threshVal p`, then `O ⟨M, x, p⟩ = 1`;
* For `⟨M, x, p⟩ ∈ R`, if `P(M^O(x) = 0) > 1 - threshVal p` (equivalently `1 - rejectProb < p`,
  so even assigning all non-halting mass to `1` stays below `p`), then `O ⟨M, x, p⟩ = 0`. -/
structure IsReflectiveOracleOn (R : Set Query) (O : Query → ℝ) : Prop where
  mem_Icc : ∀ q : Query, O q ∈ Set.Icc (0 : ℝ) 1
  gt_imp_one : ∀ ⦃q : Query⦄, q ∈ R →
    threshVal q.threshold < acceptProb q.machine q.input O → O q = 1
  lt_imp_zero : ∀ ⦃q : Query⦄, q ∈ R →
    1 - threshVal q.threshold < rejectProb q.machine q.input O → O q = 0

/-- An oracle `O : Query → ℝ` is **reflective** when it is reflective on `Set.univ` (all queries). -/
def IsReflectiveOracle (O : Query → ℝ) : Prop :=
  IsReflectiveOracleOn Set.univ O

theorem IsReflectiveOracle.on {O : Query → ℝ} (hO : IsReflectiveOracle O) (R : Set Query) :
    IsReflectiveOracleOn R O :=
  ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩

theorem isReflectiveOracle_iff (O : Query → ℝ) :
    IsReflectiveOracle O ↔
      (∀ q, O q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ M x p, threshVal p < acceptProb M x O → O ⟨M, x, p⟩ = 1) ∧
      (∀ M x p, 1 - threshVal p < rejectProb M x O → O ⟨M, x, p⟩ = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun M x p h => h2 trivial h, fun M x p h => h3 trivial h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun ⟨M, x, p⟩ _ h => h2 M x p h, fun ⟨M, x, p⟩ _ h => h3 M x p h⟩

/-- Reflective threshold comparison for an almost-surely halting Bernoulli sampler. -/
theorem IsReflectiveOracle.compare {O : Query → ℝ} (hO : IsReflectiveOracle O) {M : Code} {x : ℕ}
    (hh : acceptProb M x O + rejectProb M x O = 1) (a : RatThresh) :
    (acceptProb M x O < threshVal a → O ⟨M, x, a⟩ = 0) ∧
    (threshVal a < acceptProb M x O → O ⟨M, x, a⟩ = 1) :=
  ⟨fun h => hO.lt_imp_zero (q := ⟨M, x, a⟩) trivial (by change 1 - threshVal a < rejectProb M x O; linarith),
   fun h => hO.gt_imp_one (q := ⟨M, x, a⟩) trivial h⟩

/-- Compile a computable command interpreter on an input and its answer transcript. -/
theorem exists_oneStepCode {cmd : ℕ → List Bool → OracleCmd} (hc : Computable₂ cmd) :
    ∃ M : Code, ∀ x tr, Code.eval M (encode (x, tr)) = Part.some (encode (cmd x tr)) := by
  let run (n : ℕ) :=
    let xt := (decode (α := ℕ × List Bool) n).getD (0, [])
    encode (cmd xt.1 xt.2)
  have hrun : Computable run := by unfold run; oracle_computable
  obtain ⟨M, hM⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hrun.partrec)
  exact ⟨M, fun x tr => by rw [hM]; simp [run]⟩

/-- Compile a command interpreter with access to its own code by Kleene's recursion theorem. -/
theorem exists_selfStepCode {cmd : Code × ℕ × List Bool → OracleCmd} (hc : Computable cmd) :
    ∃ C : Code, ∀ (x : ℕ) (tr : List Bool),
      Code.eval C (encode (x, tr)) = Part.some (encode (cmd (C, x, tr))) := by
  let run (c : Code) (n : ℕ) := encode (cmd (c, (decode n).getD (0, [])))
  have hr : Computable₂ run := by unfold run; oracle_computable
  obtain ⟨C, hC⟩ := Code.fixed_point₂ hr.partrec₂
  exact ⟨C, fun x tr => by rw [congrFun hC]; simp [run]⟩

/-- Return the outcome of a single draw. -/
def OracleDraw.sampleCmd (d : OracleDraw) (tr : List Bool) : OracleCmd :=
  if tr.isEmpty then .draw d else .halt (tr.headD false)

theorem exists_drawCode (d : ℕ → OracleDraw) (hd : Computable d) :
    ∃ M : Code, ∀ x tr, Code.eval M (encode (x, tr)) = Part.some (encode ((d x).sampleCmd tr)) :=
  exists_oneStepCode (by unfold OracleDraw.sampleCmd; oracle_computable)

theorem OracleDraw.sampleCmd_spec (d : OracleDraw) {M : Code} {x : ℕ}
    (hm : ∀ tr, Code.eval M (encode (x, tr)) = Part.some (encode (d.sampleCmd tr))) (O : Query → ℝ) :
    acceptProb M x O = d.prob O ∧ acceptProb M x O + rejectProb M x O = 1 := by
  have hb : IsBoundedCmd 2 d.sampleCmd [] := .draw d rfl (.halt true rfl) (.halt false rfl)
  refine ⟨?_, acceptProb_add_rejectProb_eq_one_of_bounded hm hb O⟩
  rw [acceptProb_of_bounded hm hb O]
  simp [specTree, mixPair, sampleCmd]

/-- A single oracle call, returned unchanged, provides a Bernoulli sampler of its answer. -/
theorem exists_querySampler (q : ℕ → Query) (hq : Computable q) :
    ∃ M : Code, ∀ (O : Query → ℝ) (x : ℕ),
      acceptProb M x O = clamp01 (O (q x)) ∧ acceptProb M x O + rejectProb M x O = 1 := by
  obtain ⟨M, hM⟩ := exists_drawCode (fun x => .query (q x)) (by oracle_computable)
  exact ⟨M, fun O x => (OracleDraw.query (q x)).sampleCmd_spec (hM x) O⟩

/-! ### Self-referential liar machine and deterministic impossibility -/

/-- Step specification of the self-referential liar machine parameterized by its own `Code` `c`:
at `[]`, queries `(c, 0, 1/2)`; at `b :: _`, halts and outputs `!b`. -/
def liarCmd (c : Code) (tr : List Bool) : OracleCmd :=
  if tr.isEmpty then .draw (.query ⟨c, 0, halfThresh⟩) else .halt (!tr.headD false)

/-- The liar queries its own code at the halfway threshold. -/
theorem exists_liarMachine :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarCmd c trace)) :=
  exists_selfStepCode (cmd := fun p => liarCmd p.1 p.2.2) (by unfold liarCmd; oracle_computable)

/-- Concrete Kleene-quined liar machine `M^O() = 1 - O(M, 0, 1/2)` (`1508.04145` §2, `1609.05058` Ex. 3). -/
noncomputable def liarMachine : Code :=
  Classical.choose exists_liarMachine

/-- The self-referential query `(liarMachine, 0, 1/2)`. -/
noncomputable def liarQuery : Query :=
  ⟨liarMachine, 0, halfThresh⟩

theorem liarMachine_accept_reject {O : Query → ℝ} (hO : O liarQuery ∈ Set.Icc (0 : ℝ) 1) :
    acceptProb liarMachine 0 O = 1 - O liarQuery ∧
    rejectProb liarMachine 0 O = O liarQuery ∧
    acceptProb liarMachine 0 O + rejectProb liarMachine 0 O = 1 := by
  have hc : ∀ trace, Code.eval liarMachine (encode ((0 : ℕ), trace)) =
      Part.some (encode (liarCmd liarMachine trace)) :=
    Classical.choose_spec exists_liarMachine 0
  have hB : IsBoundedCmd 2 (liarCmd liarMachine) [] :=
    IsBoundedCmd.draw (.query liarQuery) rfl
      (IsBoundedCmd.halt false rfl)
      (IsBoundedCmd.halt true rfl)
  have ha := acceptProb_of_bounded hc hB O
  have hr := rejectProb_of_bounded hc hB O
  have hsum := acceptProb_add_rejectProb_eq_one_of_bounded hc hB O
  have hclamp : clamp01 (O ⟨liarMachine, 0, halfThresh⟩) = O liarQuery :=
    clamp01_of_mem_Icc hO
  have hspec : specTree (liarCmd liarMachine) O 2 [] = (1 - O liarQuery, O liarQuery) := by
    simp only [specTree, mixPair, OracleDraw.prob, liarCmd, List.nil_append, List.isEmpty_nil, List.isEmpty_cons, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, hclamp]
    ext <;> ring
  rw [hspec] at ha hr
  exact ⟨ha, hr, hsum⟩

/-- **Diagonal Fixed-Point Characterization (`1508.04145` §2, `1609.05058` Example 3)**:
every oracle reflective on `{liarQuery}` (and in particular every reflective oracle) MUST assign
probability `1 / 2` to `liarQuery`. -/
theorem reflectiveOn_liar_eq_half {O : Query → ℝ}
    (hO : IsReflectiveOracleOn {liarQuery} O) :
    O liarQuery = 1 / 2 := by
  obtain ⟨ha, hr, _⟩ := liarMachine_accept_reject (hO.mem_Icc liarQuery)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt_acc : threshVal liarQuery.threshold < acceptProb liarQuery.machine liarQuery.input O := by
      change threshVal halfThresh < acceptProb liarMachine 0 O
      rw [threshVal_halfThresh, ha]
      linarith
    have hone := hO.gt_imp_one (Set.mem_singleton liarQuery) hgt_acc
    linarith
  · have hgt_rej : 1 - threshVal liarQuery.threshold < rejectProb liarQuery.machine liarQuery.input O := by
      change 1 - threshVal halfThresh < rejectProb liarMachine 0 O
      rw [threshVal_halfThresh, hr]
      linarith
    have hzero := hO.lt_imp_zero (Set.mem_singleton liarQuery) hgt_rej
    linarith

theorem reflective_liar_eq_half {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O liarQuery = 1 / 2 :=
  reflectiveOn_liar_eq_half (hO.on _)

/-- **Deterministic Self-Referential Impossibility (`1508.04145` §§1–2)**: no `{0, 1}`-valued
deterministic oracle `D : Query → Bool` can be reflective. -/
theorem no_deterministic_reflective_oracle (D : Query → Bool) :
    ¬ IsReflectiveOracle (fun q => if D q then (1 : ℝ) else 0) := by
  intro hR
  have hhalf := reflective_liar_eq_half hR
  rcases hD : D liarQuery with _ | _ <;> simp [hD] at hhalf

/-! ### Unconditional Existence of Reflective Oracles (`1508.04145` Theorem 2.1) -/

private theorem eq_one_of_clamp01_add_sub {x u d : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : 0 < u) (hd : d = 0)
    (hfix : clamp01 (x + u - d) = x) : x = 1 := by
  subst hd
  rw [sub_zero] at hfix
  by_contra hne
  have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
  rw [clamp01, Set.coe_projIcc] at hfix
  rcases le_or_gt 1 (x + u) with hge | hlt'
  · rw [min_eq_left hge, max_eq_right zero_le_one] at hfix
    linarith
  · rw [min_eq_right hlt'.le, max_eq_right (by linarith [hx.1])] at hfix
    linarith

private theorem eq_zero_of_clamp01_add_sub {x u d : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u = 0) (hd : 0 < d)
    (hfix : clamp01 (x + u - d) = x) : x = 0 := by
  subst hu
  rw [add_zero] at hfix
  by_contra hne
  have hgt : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
  rw [clamp01, Set.coe_projIcc] at hfix
  have hmin : min 1 (x - d) = x - d := min_eq_right (by linarith [hx.2])
  rw [hmin] at hfix
  rcases le_or_gt (x - d) 0 with hle | hpos
  · rw [max_eq_left hle] at hfix
    linarith
  · rw [max_eq_right hpos.le] at hfix
    linarith

/-- **Fallenstein–Taylor Existence & Extension Theorem (`1508.04145` Theorem 2.1(ii))**:
for every base oracle `O₀ : Query → ℝ` with values in `[0, 1]` and every query set `R : Set Query`,
there exists an oracle `O` that is reflective on `R` and agrees with `O₀` on `Rᶜ`. -/
theorem exists_reflectiveOracleOn_extending (R : Set Query) {O₀ : Query → ℝ}
    (hO₀ : ∀ q, O₀ q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ O : Query → ℝ, IsReflectiveOracleOn R O ∧ ∀ q, q ∉ R → O q = O₀ q := by
  classical
  let Ω := Query → Set.Icc (0 : ℝ) 1
  let o0 : Ω := fun q => ⟨O₀ q, hO₀ q⟩
  -- Closed constraint sets indexed by `(q : Query) × (N : ℕ)`:
  let C : Query × ℕ → Set Ω := fun ⟨q, N⟩ =>
    if q ∈ R then
      ({ω : Ω | haltProbTrue q.machine q.input (fun q' => (ω q' : ℝ)) N ≤ threshVal q.threshold} ∪
        {ω : Ω | (ω q : ℝ) = 1}) ∩
      ({ω : Ω | haltProbFalse q.machine q.input (fun q' => (ω q' : ℝ)) N ≤ 1 - threshVal q.threshold} ∪
        {ω : Ω | (ω q : ℝ) = 0})
    else
      {ω : Ω | ω q = o0 q}
  have hclosed : ∀ idx : Query × ℕ, IsClosed (C idx) := by
    rintro ⟨q, N⟩
    dsimp only [C]
    split_ifs with hq
    · have hcT : IsClosed {ω : Ω | haltProbTrue q.machine q.input (fun q' => (ω q' : ℝ)) N ≤
          threshVal q.threshold} :=
        isClosed_le (continuous_haltProbTrue_icc q.machine q.input N) continuous_const
      have hc1 : IsClosed {ω : Ω | (ω q : ℝ) = 1} :=
        isClosed_eq (continuous_subtype_val.comp (continuous_apply q)) continuous_const
      have hcF : IsClosed {ω : Ω | haltProbFalse q.machine q.input (fun q' => (ω q' : ℝ)) N ≤
          1 - threshVal q.threshold} :=
        isClosed_le (continuous_haltProbFalse_icc q.machine q.input N) continuous_const
      have hc0 : IsClosed {ω : Ω | (ω q : ℝ) = 0} :=
        isClosed_eq (continuous_subtype_val.comp (continuous_apply q)) continuous_const
      exact (hcT.union hc1).inter (hcF.union hc0)
    · exact isClosed_eq (continuous_apply q) continuous_const
  have hfip : ∀ S : Finset (Query × ℕ), (⋂ idx ∈ S, C idx).Nonempty := by
    intro S
    let F : Finset Query := (S.image Prod.fst).filter (· ∈ R)
    let Nmax : ℕ := S.sup Prod.snd
    let extO : (F → Set.Icc (0 : ℝ) 1) → Ω := fun y q =>
      if hq : q ∈ F then y ⟨q, hq⟩ else o0 q
    have hcont_ext : Continuous extO := by
      refine continuous_pi fun q => ?_
      dsimp only [extO]
      split_ifs with hq
      · exact continuous_apply (⟨q, hq⟩ : F)
      · exact continuous_const
    let Φ : (F → Set.Icc (0 : ℝ) 1) → (F → Set.Icc (0 : ℝ) 1) := fun y qsub =>
      let q := qsub.1
      let a := haltProbTrue q.machine q.input (fun q' => (extO y q' : ℝ)) Nmax
      let b := haltProbFalse q.machine q.input (fun q' => (extO y q' : ℝ)) Nmax
      let up := max 0 (a - threshVal q.threshold)
      let dn := max 0 (b - (1 - threshVal q.threshold))
      ⟨clamp01 ((y qsub : ℝ) + up - dn), clamp01_mem_Icc _⟩
    have hcont_Φ : Continuous Φ := by
      refine continuous_pi fun qsub => Continuous.subtype_mk ?_ _
      set q := qsub.1
      have ha : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbTrue q.machine q.input (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbTrue_icc q.machine q.input Nmax).comp hcont_ext
      have hb : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbFalse q.machine q.input (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbFalse_icc q.machine q.input Nmax).comp hcont_ext
      exact continuous_clamp01.comp
        (((continuous_subtype_val.comp (continuous_apply qsub)).add
          (continuous_const.max (ha.sub continuous_const))).sub
          (continuous_const.max (hb.sub continuous_const)))
    obtain ⟨y_star, hy_fix⟩ := exists_fixedPoint_pi_icc Φ hcont_Φ
    refine ⟨extO y_star, Set.mem_iInter₂.2 fun idx hmem => ?_⟩
    rcases idx with ⟨q, N⟩
    dsimp only [C]
    split_ifs with hqR
    · have hqF : q ∈ F := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Prod.fst hmem, hqR⟩
      have hN_le : N ≤ Nmax := Finset.le_sup (f := Prod.snd) hmem
      have hcoord : (Φ y_star ⟨q, hqF⟩ : ℝ) = (y_star ⟨q, hqF⟩ : ℝ) :=
        congrArg Subtype.val (congrFun hy_fix ⟨q, hqF⟩)
      have hext_q : (extO y_star q : ℝ) = (y_star ⟨q, hqF⟩ : ℝ) := by
        simp [extO, hqF]
      set a := haltProbTrue q.machine q.input (fun q' => (extO y_star q' : ℝ)) Nmax
      set b := haltProbFalse q.machine q.input (fun q' => (extO y_star q' : ℝ)) Nmax
      have hab : a + b ≤ 1 := (haltProb_bounds q.machine q.input _ Nmax).2.2
      constructor
      · by_cases ha_le : haltProbTrue q.machine q.input (fun q' => (extO y_star q' : ℝ)) N ≤
            threshVal q.threshold
        · exact .inl ha_le
        · right
          show (extO y_star q : ℝ) = 1
          have ha_gt : threshVal q.threshold < a :=
            (not_le.1 ha_le).trans_le (monotone_haltProbTrue _ _ _ hN_le)
          have hup_pos : 0 < max 0 (a - threshVal q.threshold) :=
            lt_max_of_lt_right (sub_pos.2 ha_gt)
          have hdn_zero : max 0 (b - (1 - threshVal q.threshold)) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_one_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_pos hdn_zero hcoord
      · by_cases hb_le : haltProbFalse q.machine q.input (fun q' => (extO y_star q' : ℝ)) N ≤
            1 - threshVal q.threshold
        · exact .inl hb_le
        · right
          show (extO y_star q : ℝ) = 0
          have hb_gt : 1 - threshVal q.threshold < b :=
            (not_le.1 hb_le).trans_le (monotone_haltProbFalse _ _ _ hN_le)
          have hdn_pos : 0 < max 0 (b - (1 - threshVal q.threshold)) :=
            lt_max_of_lt_right (sub_pos.2 hb_gt)
          have hup_zero : max 0 (a - threshVal q.threshold) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_zero_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_zero hdn_pos hcoord
    · have hqF : q ∉ F := fun hm => hqR (Finset.mem_filter.1 hm).2
      simp [extO, hqF]
  -- Apply Tychonoff compactness of `Ω = Query → Set.Icc (0 : ℝ) 1`:
  obtain ⟨ω, hω⟩ := CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨fun q => (ω q : ℝ), ⟨fun q => (ω q).2, ?_, ?_⟩, ?_⟩
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbTrue q.machine q.input _)).1 hgt
    have hmem := Set.mem_iInter.1 hω (q, N)
    dsimp only [C] at hmem
    rw [ite_eq_left hqR] at hmem
    rcases hmem.1 with hle | heq1
    · exact absurd hN (not_lt.2 hle)
    · exact heq1
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbFalse q.machine q.input _)).1 hgt
    have hmem := Set.mem_iInter.1 hω (q, N)
    dsimp only [C] at hmem
    rw [ite_eq_left hqR] at hmem
    rcases hmem.2 with hle | heq0
    · exact absurd hN (not_lt.2 hle)
    · exact heq0
  · intro q hqR
    have hmem := Set.mem_iInter.1 hω (q, 0)
    dsimp only [C] at hmem
    rw [ite_eq_right hqR] at hmem
    exact congrArg Subtype.val hmem

/-- **Fallenstein–Taylor Reflective Oracle Existence Theorem (`1508.04145` Theorem 2.1(i),
`1609.05058` Theorem 4)**: there exists a reflective oracle `O : Query → ℝ`. -/
theorem exists_reflectiveOracle : ∃ O : Query → ℝ, IsReflectiveOracle O := by
  obtain ⟨O, hO, _⟩ := exists_reflectiveOracleOn_extending Set.univ
    (O₀ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  exact ⟨O, hO⟩

end SOA.Agency
