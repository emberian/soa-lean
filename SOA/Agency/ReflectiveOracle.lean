import SOA.Topology.Brouwer
import SOA.Agency.Chronological
import SOA.Solomonoff.Convergence
import SOA.Solomonoff.Merging.Semimeasure
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Probabilistic Oracle Machines, Reflective Oracles, and Reflective Solomonoff Induction

Develops Fallenstein–Taylor–Christiano reflective oracles, Kleene diagonal obstructions for
deterministic oracles, unconditional existence via finite-subset Brouwer fixed points and
Tychonoff compactness, dyadic reflective completion, universal reflective Solomonoff induction
(`reflectiveM` and `reflectiveChronM`), Blackwell–Dubins merging, and Kusum's incomplete-model
interval projection bound.

## References

* B. Fallenstein, J. Taylor, P. F. Christiano, *Reflective Oracles: A Foundation for Classical
  Game Theory*, arXiv:1508.04145 (2015).
* J. Leike, J. Taylor, B. Fallenstein, *A Formal Solution to the Grain of Truth Problem*, UAI 2016,
  arXiv:1609.05058 (2016).
* D. Kusum, *Solomonoff Induction with Reflective Oracles*, arXiv:2611.14454 (2026).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Topology SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-! ## 2. Probabilistic Oracle Machines, Diagonal Obstruction, and Reflective Oracles -/

section ReflectiveOracles

/-- Nonnegative rational threshold `num / (den + 1)` represented as `ℕ × ℕ` so that `Query`
inherits `Primcodable` and `Denumerable` directly without zero-denominator corner cases. -/
abbrev RatThresh := ℕ × ℕ

/-- Real threshold value `(p.1 : ℝ) / (p.2 + 1)`. -/
noncomputable def threshVal (p : RatThresh) : ℝ :=
  (p.1 : ℝ) / ((p.2 : ℝ) + 1)

/-- The threshold `1 / 2`, represented by `(1, 1)` (`1 / (1 + 1) = 1 / 2`). -/
def halfThresh : RatThresh := (1, 1)

@[simp] theorem threshVal_halfThresh : threshVal halfThresh = 1 / 2 := by
  norm_num [threshVal, halfThresh]

/-- An oracle query `(M, x, p)` asks whether probabilistic oracle machine `M : Code` on encoded
input `x : ℕ` outputs `true` (`1`) with probability exceeding `threshVal p` (`1508.04145` §2,
`1609.05058` Def. 1). -/
abbrev Query := Code × ℕ × RatThresh

/-- One-step command emitted by an interactive probabilistic oracle machine `M : Code` at a
coin/oracle outcome transcript `trace : List Bool`:
* `Sum.inl b`: halt immediately and output `b : Bool`;
* `Sum.inr (Sum.inl r)`: flip a rational coin with bias `clamp01 (threshVal r)` and append the outcome;
* `Sum.inr (Sum.inr q)`: query the oracle on `q : Query` and append the `Bool` answer. -/
abbrev OracleCmd := Bool ⊕ RatThresh ⊕ Query

/-- Clamp a real number into `[0, 1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

@[simp] theorem clamp01_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

/-- Finite-horizon evaluation of `M : Code` on input `x` with step fuel `fuel` and interaction
tree depth `d` against oracle `O : Query → ℝ`, returning `(P(output = true), P(output = false))`. -/
noncomputable def evalTree (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ℕ → List Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, trace =>
    match Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
    | none => (0, 0)
    | some (Sum.inl true) => (1, 0)
    | some (Sum.inl false) => (0, 1)
    | some (Sum.inr (Sum.inl r)) =>
      let p := clamp01 (threshVal r)
      let tB := evalTree fuel M x O d (trace ++ [true])
      let fB := evalTree fuel M x O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
    | some (Sum.inr (Sum.inr q)) =>
      let p := clamp01 (O q)
      let tB := evalTree fuel M x O d (trace ++ [true])
      let fB := evalTree fuel M x O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)

@[simp] theorem evalTree_zero (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) (trace : List Bool) :
    evalTree fuel M x O 0 trace = (0, 0) := rfl

@[simp] theorem evalTree_succ (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) (d : ℕ)
    (trace : List Bool) :
    evalTree fuel M x O (d + 1) trace =
      match Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      | none => (0, 0)
      | some (Sum.inl true) => (1, 0)
      | some (Sum.inl false) => (0, 1)
      | some (Sum.inr (Sum.inl r)) =>
        let p := clamp01 (threshVal r)
        let tB := evalTree fuel M x O d (trace ++ [true])
        let fB := evalTree fuel M x O d (trace ++ [false])
        (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
      | some (Sum.inr (Sum.inr q)) =>
        let p := clamp01 (O q)
        let tB := evalTree fuel M x O d (trace ++ [true])
        let fB := evalTree fuel M x O d (trace ++ [false])
        (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2) := rfl

theorem evalTree_bounds (fuel : ℕ) (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (d : ℕ) (trace : List Bool),
      0 ≤ (evalTree fuel M x O d trace).1 ∧
      0 ≤ (evalTree fuel M x O d trace).2 ∧
      (evalTree fuel M x O d trace).1 + (evalTree fuel M x O d trace).2 ≤ 1
  | 0, _ => by simp [evalTree]
  | d + 1, trace => by
    simp only [evalTree]
    rcases Code.evaln fuel M (encode (x, trace)) >>= decode (α := OracleCmd) with
      _ | (b | r | q)
    · simp
    · cases b <;> simp
    · obtain ⟨ht1, ht2, hts⟩ := evalTree_bounds fuel M x O d (trace ++ [true])
      obtain ⟨hf1, hf2, hfs⟩ := evalTree_bounds fuel M x O d (trace ++ [false])
      obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only
      nlinarith
    · obtain ⟨ht1, ht2, hts⟩ := evalTree_bounds fuel M x O d (trace ++ [true])
      obtain ⟨hf1, hf2, hfs⟩ := evalTree_bounds fuel M x O d (trace ++ [false])
      obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      dsimp only
      nlinarith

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
      rcases decode (α := OracleCmd) v with _ | (b | r | q)
      · exact ⟨le_rfl, le_rfl⟩
      · cases b <;> exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨ht1, ht2⟩ := evalTree_mono hf M x O hd' (trace ++ [true])
        obtain ⟨hf1, hf2⟩ := evalTree_mono hf M x O hd' (trace ++ [false])
        obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
        exact ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨ht1, ht2⟩ := evalTree_mono hf M x O hd' (trace ++ [true])
        obtain ⟨hf1, hf2⟩ := evalTree_mono hf M x O hd' (trace ++ [false])
        obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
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
      _ | (b | r | q)
    · exact continuous_const
    · cases b <;> exact continuous_const
    · have ht := continuous_evalTree_icc fuel M x d (trace ++ [true])
      have hf := continuous_evalTree_icc fuel M x d (trace ++ [false])
      exact Continuous.prodMk
        ((continuous_const.mul ( continuous_fst.comp ht )).add
          (continuous_const.mul ( continuous_fst.comp hf )))
        ((continuous_const.mul ( continuous_snd.comp ht )).add
          (continuous_const.mul ( continuous_snd.comp hf )))
    · have ht := continuous_evalTree_icc fuel M x d (trace ++ [true])
      have hf := continuous_evalTree_icc fuel M x d (trace ++ [false])
      have hp : Continuous (fun O : Query → Set.Icc (0 : ℝ) 1 => clamp01 (O q : ℝ)) :=
        continuous_clamp01.comp (continuous_subtype_val.comp (continuous_apply q))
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
    | Sum.inl true => (1, 0)
    | Sum.inl false => (0, 1)
    | Sum.inr (Sum.inl r) =>
      let p := clamp01 (threshVal r)
      let tB := specTree cmd O d (trace ++ [true])
      let fB := specTree cmd O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
    | Sum.inr (Sum.inr q) =>
      let p := clamp01 (O q)
      let tB := specTree cmd O d (trace ++ [true])
      let fB := specTree cmd O d (trace ++ [false])
      (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)

@[simp] theorem specTree_zero (cmd : List Bool → OracleCmd) (O : Query → ℝ) (trace : List Bool) :
    specTree cmd O 0 trace = (0, 0) := rfl

@[simp] theorem specTree_succ (cmd : List Bool → OracleCmd) (O : Query → ℝ) (d : ℕ)
    (trace : List Bool) :
    specTree cmd O (d + 1) trace =
      match cmd trace with
      | Sum.inl true => (1, 0)
      | Sum.inl false => (0, 1)
      | Sum.inr (Sum.inl r) =>
        let p := clamp01 (threshVal r)
        let tB := specTree cmd O d (trace ++ [true])
        let fB := specTree cmd O d (trace ++ [false])
        (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2)
      | Sum.inr (Sum.inr q) =>
        let p := clamp01 (O q)
        let tB := specTree cmd O d (trace ++ [true])
        let fB := specTree cmd O d (trace ++ [false])
        (p * tB.1 + (1 - p) * fB.1, p * tB.2 + (1 - p) * fB.2) := rfl

/-- `cmd` halts on every branch within remaining tree depth `D` starting from `trace`. -/
inductive IsBoundedCmd : ℕ → (List Bool → OracleCmd) → List Bool → Prop
  | halt {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (b : Bool) :
      cmd trace = Sum.inl b → IsBoundedCmd (D + 1) cmd trace
  | step_coin {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (r : RatThresh) :
      cmd trace = Sum.inr (Sum.inl r) →
      IsBoundedCmd D cmd (trace ++ [true]) →
      IsBoundedCmd D cmd (trace ++ [false]) →
      IsBoundedCmd (D + 1) cmd trace
  | step_query {D : ℕ} {cmd : List Bool → OracleCmd} {trace : List Bool} (q : Query) :
      cmd trace = Sum.inr (Sum.inr q) →
      IsBoundedCmd D cmd (trace ++ [true]) →
      IsBoundedCmd D cmd (trace ++ [false]) →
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
  | @step_coin D₀ cmd trace r hr _ _ iht ihf =>
    intro hc fuel d
    obtain ⟨h0_t1, h0_t2, hsum_t⟩ := iht hc 0 0
    obtain ⟨h0_f1, h0_f2, hsum_f⟩ := ihf hc 0 0
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (threshVal r)
    cases d with
    | zero =>
      simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2 ⊢
      simp only [specTree, hr]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    | succ d' =>
      simp only [evalTree]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2
        have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        simp only [specTree, hr]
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
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  | @step_query D₀ cmd trace q hq _ _ iht ihf =>
    intro hc fuel d
    obtain ⟨h0_t1, h0_t2, hsum_t⟩ := iht hc 0 0
    obtain ⟨h0_f1, h0_f2, hsum_f⟩ := ihf hc 0 0
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O q)
    cases d with
    | zero =>
      simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2 ⊢
      simp only [specTree, hq]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    | succ d' =>
      simp only [evalTree]
      rcases hev : Code.evaln fuel M (encode (x, trace)) with _ | v
      · simp only [evalTree] at h0_t1 h0_t2 h0_f1 h0_f2
        have hbn : ((none : Option ℕ) >>= decode (α := OracleCmd)) = none := rfl
        rw [hbn]
        simp only [specTree, hq]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · have hv_mem := Code.evaln_sound hev
        rw [hc trace, Part.mem_some_iff] at hv_mem
        subst hv_mem
        have hbs : (some (encode (cmd trace)) >>= decode (α := OracleCmd)) = some (cmd trace) := by
          change decode (α := OracleCmd) (encode (cmd trace)) = some (cmd trace)
          exact encodek (cmd trace)
        rw [hbs, hq]
        obtain ⟨ht1, ht2, _⟩ := iht hc fuel d'
        obtain ⟨hf1, hf2, _⟩ := ihf hc fuel d'
        simp only [specTree, hq]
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
  | @step_coin D₀ cmd trace r hr _ _ iht ihf =>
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
  | @step_query D₀ cmd trace q hq _ _ iht ihf =>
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
    simp only [evalTree, specTree, hbs, hq, het, hef]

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

/-- **Fallenstein–Taylor / Leike–Taylor–Fallenstein Reflective Consistency**
(`1508.04145` Def. 2.2 & §7, `1609.05058` Def. 2) on a query subset `R : Set Query`:
* Every oracle probability `O q` lies in `[0, 1]`;
* For `(M, x, p) ∈ R`, if `P(M^O(x) = 1) > threshVal p`, then `O (M, x, p) = 1`;
* For `(M, x, p) ∈ R`, if `P(M^O(x) = 0) > 1 - threshVal p` (equivalently `1 - rejectProb < p`,
  so even assigning all non-halting mass to `1` stays below `p`), then `O (M, x, p) = 0`. -/
structure IsReflectiveOracleOn (R : Set Query) (O : Query → ℝ) : Prop where
  mem_Icc : ∀ q : Query, O q ∈ Set.Icc (0 : ℝ) 1
  gt_imp_one : ∀ ⦃q : Query⦄, q ∈ R →
    threshVal q.2.2 < acceptProb q.1 q.2.1 O → O q = 1
  lt_imp_zero : ∀ ⦃q : Query⦄, q ∈ R →
    1 - threshVal q.2.2 < rejectProb q.1 q.2.1 O → O q = 0

/-- An oracle `O : Query → ℝ` is **reflective** when it is reflective on `Set.univ` (all queries). -/
def IsReflectiveOracle (O : Query → ℝ) : Prop :=
  IsReflectiveOracleOn Set.univ O

theorem isReflectiveOracle_iff (O : Query → ℝ) :
    IsReflectiveOracle O ↔
      (∀ q, O q ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ M x p, threshVal p < acceptProb M x O → O (M, x, p) = 1) ∧
      (∀ M x p, 1 - threshVal p < rejectProb M x O → O (M, x, p) = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun M x p h => h2 trivial h, fun M x p h => h3 trivial h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun ⟨M, x, p⟩ _ h => h2 M x p h, fun ⟨M, x, p⟩ _ h => h3 M x p h⟩

/-! ### Self-referential liar machine and deterministic impossibility -/

/-- Step specification of the self-referential liar machine parameterized by its own `Code` `c`:
at `[]`, queries `(c, 0, 1/2)`; at `b :: _`, halts and outputs `!b`. -/
def liarCmd (c : Code) : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inr (c, 0, halfThresh))
  | b :: _ => Sum.inl (!b)

theorem computable_liarStep :
    Computable₂ fun (c : Code) (n : ℕ) =>
      let xt := (decode (α := ℕ × List Bool) n).getD (0, [])
      encode (liarCmd c xt.2) := by
  have haux : Computable₂ fun (c : Code) (n : ℕ) =>
      let tr := ((decode (α := ℕ × List Bool) n).getD (0, [])).2
      encode (if tr = [] then (Sum.inr (Sum.inr (c, (0 : ℕ), halfThresh)) : OracleCmd)
        else Sum.inl (!(tr.headD false))) := by
    computable_tac
  refine haux.of_eq fun ⟨c, n⟩ => ?_
  dsimp only
  rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> simp [liarCmd]

/-- Existence of the Kleene-quined self-referential `liarMachine : Code` via Kleene's Second
Recursion Theorem (`Nat.Partrec.Code.fixed_point₂`). -/
theorem exists_liarMachine :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarCmd c trace)) := by
  obtain ⟨c, hc⟩ := Code.fixed_point₂ computable_liarStep.partrec₂
  refine ⟨c, fun x trace => ?_⟩
  rw [congrFun hc (encode (x, trace))]
  simp [encodek]

/-- Concrete Kleene-quined liar machine `M^O() = 1 - O(M, 0, 1/2)` (`1508.04145` §2, `1609.05058` Ex. 3). -/
noncomputable def liarMachine : Code :=
  Classical.choose exists_liarMachine

/-- The self-referential query `(liarMachine, 0, 1/2)`. -/
noncomputable def liarQuery : Query :=
  (liarMachine, 0, halfThresh)

theorem liarMachine_accept_reject {O : Query → ℝ} (hO : O liarQuery ∈ Set.Icc (0 : ℝ) 1) :
    acceptProb liarMachine 0 O = 1 - O liarQuery ∧
    rejectProb liarMachine 0 O = O liarQuery ∧
    acceptProb liarMachine 0 O + rejectProb liarMachine 0 O = 1 := by
  have hc : ∀ trace, Code.eval liarMachine (encode ((0 : ℕ), trace)) =
      Part.some (encode (liarCmd liarMachine trace)) :=
    Classical.choose_spec exists_liarMachine 0
  have hB : IsBoundedCmd 2 (liarCmd liarMachine) [] :=
    IsBoundedCmd.step_query liarQuery rfl
      (IsBoundedCmd.halt false rfl)
      (IsBoundedCmd.halt true rfl)
  have ha := acceptProb_of_bounded hc hB O
  have hr := rejectProb_of_bounded hc hB O
  have hsum := acceptProb_add_rejectProb_eq_one_of_bounded hc hB O
  have hclamp : clamp01 (O (liarMachine, 0, halfThresh)) = O liarQuery :=
    clamp01_of_mem_Icc hO
  have hspec : specTree (liarCmd liarMachine) O 2 [] = (1 - O liarQuery, O liarQuery) := by
    simp only [specTree, liarCmd, List.nil_append, Bool.not_true, Bool.not_false, hclamp]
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
  · have hgt_acc : threshVal liarQuery.2.2 < acceptProb liarQuery.1 liarQuery.2.1 O := by
      change threshVal halfThresh < acceptProb liarMachine 0 O
      rw [threshVal_halfThresh, ha]
      linarith
    have hone := hO.gt_imp_one (Set.mem_singleton liarQuery) hgt_acc
    linarith
  · have hgt_rej : 1 - threshVal liarQuery.2.2 < rejectProb liarQuery.1 liarQuery.2.1 O := by
      change 1 - threshVal halfThresh < rejectProb liarMachine 0 O
      rw [threshVal_halfThresh, hr]
      linarith
    have hzero := hO.lt_imp_zero (Set.mem_singleton liarQuery) hgt_rej
    linarith

theorem reflective_liar_eq_half {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O liarQuery = 1 / 2 :=
  reflectiveOn_liar_eq_half
    ⟨hO.mem_Icc, fun _ _ => hO.gt_imp_one trivial, fun _ _ => hO.lt_imp_zero trivial⟩

/-- **Deterministic Self-Referential Impossibility (`1508.04145` §§1–2)**: no `{0, 1}`-valued
deterministic oracle `D : Query → Bool` can be reflective. -/
theorem no_deterministic_reflective_oracle (D : Query → Bool) :
    ¬ IsReflectiveOracle (fun q => if D q then (1 : ℝ) else 0) := by
  intro hR
  have hhalf := reflective_liar_eq_half hR
  rcases hD : D liarQuery with _ | _ <;> simp [hD] at hhalf

/-- Pure `Nat.Partrec.Code` Turing diagonalization: no total computable `{false, true}` predictor
`pred : Code → Bool` can faithfully decide whether `c` on `0` halts and outputs `encode true`. -/
theorem no_computable_self_flip_predictor {pred : Code → Bool} (hpred : Computable pred) :
    ∃ c : Code, (∃ b : Bool, Code.eval c 0 = Part.some (encode b)) ∧
      (Code.eval c 0 = Part.some (encode true) ↔ pred c = false) := by
  have hstep : Computable₂ fun (c : Code) (_ : ℕ) => encode (!pred c) := by
    computable_tac
  obtain ⟨c, hc⟩ := Code.fixed_point₂ hstep.partrec₂
  have hc0 : Code.eval c 0 = Part.some (encode (!pred c)) := by
    simpa using congrFun hc 0
  refine ⟨c, ⟨!pred c, hc0⟩, ?_⟩
  rw [hc0]
  cases pred c <;> simp

/-! ### Unconditional Existence of Reflective Oracles (`1508.04145` Theorem 2.1) -/

private theorem eq_one_of_clamp01_add_sub {x u d : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : 0 < u) (hd : d = 0)
    (hfix : clamp01 (x + u - d) = x) : x = 1 := by
  subst hd
  rw [sub_zero] at hfix
  by_contra hne
  have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
  unfold clamp01 at hfix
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
  unfold clamp01 at hfix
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
      ({ω : Ω | haltProbTrue q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤ threshVal q.2.2} ∪
        {ω : Ω | (ω q : ℝ) = 1}) ∩
      ({ω : Ω | haltProbFalse q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤ 1 - threshVal q.2.2} ∪
        {ω : Ω | (ω q : ℝ) = 0})
    else
      {ω : Ω | ω q = o0 q}
  have hclosed : ∀ idx : Query × ℕ, IsClosed (C idx) := by
    rintro ⟨q, N⟩
    dsimp only [C]
    split_ifs with hq
    · have hcT : IsClosed {ω : Ω | haltProbTrue q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤
          threshVal q.2.2} :=
        isClosed_le (continuous_haltProbTrue_icc q.1 q.2.1 N) continuous_const
      have hc1 : IsClosed {ω : Ω | (ω q : ℝ) = 1} :=
        isClosed_eq (continuous_subtype_val.comp (continuous_apply q)) continuous_const
      have hcF : IsClosed {ω : Ω | haltProbFalse q.1 q.2.1 (fun q' => (ω q' : ℝ)) N ≤
          1 - threshVal q.2.2} :=
        isClosed_le (continuous_haltProbFalse_icc q.1 q.2.1 N) continuous_const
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
      let a := haltProbTrue q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax
      let b := haltProbFalse q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax
      let up := max 0 (a - threshVal q.2.2)
      let dn := max 0 (b - (1 - threshVal q.2.2))
      ⟨clamp01 ((y qsub : ℝ) + up - dn), clamp01_mem_Icc _⟩
    have hcont_Φ : Continuous Φ := by
      refine continuous_pi fun qsub => Continuous.subtype_mk ?_ _
      set q := qsub.1
      have ha : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbTrue q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbTrue_icc q.1 q.2.1 Nmax).comp hcont_ext
      have hb : Continuous fun y : F → Set.Icc (0 : ℝ) 1 =>
          haltProbFalse q.1 q.2.1 (fun q' => (extO y q' : ℝ)) Nmax :=
        (continuous_haltProbFalse_icc q.1 q.2.1 Nmax).comp hcont_ext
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
      set a := haltProbTrue q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) Nmax
      set b := haltProbFalse q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) Nmax
      have hab : a + b ≤ 1 := (haltProb_bounds q.1 q.2.1 _ Nmax).2.2
      constructor
      · by_cases ha_le : haltProbTrue q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) N ≤
            threshVal q.2.2
        · exact .inl ha_le
        · right
          show (extO y_star q : ℝ) = 1
          have ha_gt : threshVal q.2.2 < a :=
            (not_le.1 ha_le).trans_le (monotone_haltProbTrue _ _ _ hN_le)
          have hup_pos : 0 < max 0 (a - threshVal q.2.2) :=
            lt_max_of_lt_right (sub_pos.2 ha_gt)
          have hdn_zero : max 0 (b - (1 - threshVal q.2.2)) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_one_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_pos hdn_zero hcoord
      · by_cases hb_le : haltProbFalse q.1 q.2.1 (fun q' => (extO y_star q' : ℝ)) N ≤
            1 - threshVal q.2.2
        · exact .inl hb_le
        · right
          show (extO y_star q : ℝ) = 0
          have hb_gt : 1 - threshVal q.2.2 < b :=
            (not_le.1 hb_le).trans_le (monotone_haltProbFalse _ _ _ hN_le)
          have hdn_pos : 0 < max 0 (b - (1 - threshVal q.2.2)) :=
            lt_max_of_lt_right (sub_pos.2 hb_gt)
          have hup_zero : max 0 (a - threshVal q.2.2) = 0 :=
            max_eq_left (by linarith)
          rw [hext_q]
          exact eq_zero_of_clamp01_add_sub (y_star ⟨q, hqF⟩).2 hup_zero hdn_pos hcoord
    · have hqF : q ∉ F := fun hm => hqR (Finset.mem_filter.1 hm).2
      simp [extO, hqF]
  -- Apply Tychonoff compactness of `Ω = Query → Set.Icc (0 : ℝ) 1`:
  obtain ⟨ω, hω⟩ := CompactSpace.iInter_nonempty hclosed hfip
  refine ⟨fun q => (ω q : ℝ), ⟨fun q => (ω q).2, ?_, ?_⟩, ?_⟩
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbTrue q.1 q.2.1 _)).1 hgt
    have hmem := Set.mem_iInter.1 hω (q, N)
    dsimp only [C] at hmem
    rw [ite_eq_left hqR] at hmem
    rcases hmem.1 with hle | heq1
    · exact absurd hN (not_lt.2 hle)
    · exact heq1
  · intro q hqR hgt
    obtain ⟨N, hN⟩ := (lt_ciSup_iff (bddAbove_haltProbFalse q.1 q.2.1 _)).1 hgt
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

end ReflectiveOracles

/-! ## 3. Reflective Completion, Reflective Solomonoff Induction, and Incomplete Models -/

section ReflectiveSolomonoff

/-- Depth-`k` dyadic binary search over threshold intervals `[num / 2^s, (num + 1) / 2^s]`
querying `O` at the midpoint `(2 * num + 1) / 2^(s + 1)` (`1609.05058` §2.2). -/
noncomputable def binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, s, num => (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ)
  | k + 1, s, num =>
    let p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
      (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)

private theorem threshVal_dyadicMid (s num : ℕ) :
    threshVal (2 * num + 1, 2 ^ (s + 1) - 1) = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
  unfold threshVal
  have hge : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
  have hden : ((2 ^ (s + 1) - 1 : ℕ) : ℝ) + 1 = (2 ^ (s + 1) : ℝ) := by
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hden]
  push_cast
  rfl

theorem binSearchFrom_bounds (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ)
  | 0, s, num => by
    simp only [binSearchFrom, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    constructor
    · rw [div_le_div_iff₀ h2 (by positivity)]; ring_nf; linarith
    · rw [div_le_div_iff₀ (by positivity) h2]; ring_nf; linarith
  | k + 1, s, num => by
    simp only [binSearchFrom]
    obtain ⟨hu1, hu2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num + 1)
    obtain ⟨hl1, hl2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num)
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hlow_u : (num : ℝ) / (2 ^ s : ℝ) ≤ ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ h2 (by positivity)]; push_cast; ring_nf; linarith
    have hlow_l : (num : ℝ) / (2 ^ s : ℝ) = ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp
    have hhigh_u : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp; ring
    have hhigh_l : (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) ≤
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ (by positivity) h2]; push_cast; ring_nf; linarith
    exact ⟨by nlinarith, by nlinarith⟩

theorem abs_binSearchFrom_succ_sub_le (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      |binSearchFrom M x O (k + 1) s num - binSearchFrom M x O k s num| ≤
        (1 / 2 : ℝ) ^ (s + k + 2)
  | 0, s, num => by
    simp only [binSearchFrom, Nat.add_zero]
    set p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hdiff : p * ((2 * ((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) +
        (1 - p) * ((2 * ((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) -
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        (2 * p - 1) * (1 / 2 : ℝ) ^ (s + 2) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      push_cast
      rw [one_div, inv_pow]
      field_simp
      ring
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2) := pow_pos (by norm_num) (s + 2)
    rw [hdiff, abs_mul, abs_of_pos hpow_pos]
    have habs : |2 * p - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs hpow_pos.le
  | k + 1, s, num => by
    rw [binSearchFrom]
    nth_rw 3 [binSearchFrom]
    set p := clamp01 (O (M, x, (2 * num + 1, 2 ^ (s + 1) - 1)))
    have hp0 : 0 ≤ p := (clamp01_mem_Icc _).1
    have hp1 : p ≤ 1 := (clamp01_mem_Icc _).2
    have ihu := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num + 1)
    have ihl := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num)
    have hexp : s + 1 + k + 2 = s + (k + 1) + 2 := by omega
    rw [hexp] at ihu ihl
    have hcomb : (p * binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O (k + 1) (s + 1) (2 * num)) -
        (p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)) =
        p * (binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)) +
          (1 - p) * (binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)) := by ring
    rw [hcomb]
    calc |p * _ + (1 - p) * _|
        ≤ |p * _| + |(1 - p) * _| := abs_add_le _ _
      _ = p * |binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)| +
          (1 - p) * |binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.2 hp1)]
      _ ≤ p * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) +
          (1 - p) * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by nlinarith
      _ = (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by ring

theorem cauchySeq_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    CauchySeq (fun k => binSearchFrom M x O k 0 0) := by
  refine cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num) fun k => ?_
  rw [dist_comm, Real.dist_eq]
  have h := abs_binSearchFrom_succ_sub_le M x O k 0 0
  have heq : (1 / 2 : ℝ) ^ (0 + k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [Nat.zero_add, pow_add]; ring
  rwa [heq] at h

/-- **Reflectively Completed Acceptance Probability (`λ̄_M^O(1 | x)`, `1609.05058` §2.2,
`2611.14454` §1.1)**: the Cauchy limit of dyadic binary search on `O` for `(M, x)`. -/
noncomputable def completedProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  limUnder atTop (fun k => binSearchFrom M x O k 0 0)

theorem tendsto_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    Tendsto (fun k => binSearchFrom M x O k 0 0) atTop (𝓝 (completedProb M x O)) :=
  (cauchySeq_binSearchFrom M x O).tendsto_limUnder

theorem completedProb_mem_Icc (M : Code) (x : ℕ) (O : Query → ℝ) :
    completedProb M x O ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := tendsto_binSearchFrom M x O
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).1),
    le_of_tendsto_of_tendsto ht tendsto_const_nhds
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).2)⟩

private theorem binSearchFrom_reflective_sandwich {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (x : ℕ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ 1 - rejectProb M x O →
      acceptProb M x O ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ) →
      acceptProb M x O - (1 / 2 : ℝ) ^ (s + k + 1) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (s + k + 1)
  | 0, s, num, hL, hR => by
    simp only [binSearchFrom, Nat.add_zero]
    have hmid_L : ((num : ℝ) + 1) / (2 ^ s : ℝ) - (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    have hmid_R : (num : ℝ) / (2 ^ s : ℝ) + (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    exact ⟨by linarith, by linarith⟩
  | k + 1, s, num, hL, hR => by
    simp only [binSearchFrom]
    set q : Query := (M, x, (2 * num + 1, 2 ^ (s + 1) - 1))
    have hmid : threshVal q.2.2 = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) :=
      threshVal_dyadicMid s num
    have hp_eq : clamp01 (O q) = O q := clamp01_of_mem_Icc (hO.mem_Icc q)
    rw [hp_eq]
    have hexp : s + 1 + k + 1 = s + (k + 1) + 1 := by omega
    have hu_R : acceptProb M x O ≤ (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      have heq : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
          ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp; ring
      rwa [heq]
    have hl_L : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
      have heq : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) = (num : ℝ) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp
      rwa [heq]
    have hab : acceptProb M x O ≤ 1 - rejectProb M x O := by
      linarith [acceptProb_add_rejectProb_le_one M x O]
    rcases lt_or_ge (threshVal q.2.2) (acceptProb M x O) with hlt_a | hge_a
    · -- `mid < acceptProb`: reflectivity forces `O q = 1`:
      have hOq : O q = 1 := hO.gt_imp_one trivial hlt_a
      have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
        push_cast; linarith
      obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
        hu_L hu_R
      rw [hexp] at ihu1 ihu2
      rw [hOq]
      exact ⟨by linarith, by linarith⟩
    · rcases lt_or_ge (1 - rejectProb M x O) (threshVal q.2.2) with hgt_b | hle_b
      · -- `mid > 1 - rejectProb`: reflectivity forces `O q = 0`:
        have hOq : O q = 0 := hO.lt_imp_zero trivial (by linarith)
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihl1 ihl2
        rw [hOq]
        exact ⟨by linarith, by linarith⟩
      · -- `acceptProb ≤ mid ≤ 1 - rejectProb`: both halves intersect `[a, b]`:
        have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
          push_cast; linarith
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
          hu_L hu_R
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihu1 ihu2 ihl1 ihl2
        obtain ⟨hp0, hp1⟩ := hO.mem_Icc q
        exact ⟨by nlinarith, by nlinarith⟩

/-- Lower half of the reflective completion sandwich (`1609.05058` §2.2, `2611.14454` §1.1):
`acceptProb M x O ≤ completedProb M x O`. -/
theorem acceptProb_le_completedProb {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (M : Code) (x : ℕ) :
    acceptProb M x O ≤ completedProb M x O := by
  have ht := tendsto_binSearchFrom M x O
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hL0 : (0 : ℝ) / (2 ^ 0 : ℝ) ≤ 1 - rejectProb M x O := by
    simp [sub_nonneg, rejectProb_le_one M x O]
  have hR0 : acceptProb M x O ≤ ((0 : ℝ) + 1) / (2 ^ 0 : ℝ) := by
    simpa using acceptProb_le_one M x O
  have hlow : Tendsto (fun k => acceptProb M x O - (1 / 2 : ℝ) ^ (k + 1)) atTop
      (𝓝 (acceptProb M x O)) := by
    simpa using tendsto_const_nhds.sub hpow
  exact le_of_tendsto_of_tendsto hlow ht <| Eventually.of_forall fun k => by
    simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).1

/-- Upper half of the reflective completion sandwich (`1609.05058` §2.2, `2611.14454` §1.1):
`completedProb M x O ≤ 1 - rejectProb M x O`. -/
theorem completedProb_le_one_sub_rejectProb {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (M : Code) (x : ℕ) :
    completedProb M x O ≤ 1 - rejectProb M x O := by
  have ht := tendsto_binSearchFrom M x O
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hL0 : (0 : ℝ) / (2 ^ 0 : ℝ) ≤ 1 - rejectProb M x O := by
    simp [sub_nonneg, rejectProb_le_one M x O]
  have hR0 : acceptProb M x O ≤ ((0 : ℝ) + 1) / (2 ^ 0 : ℝ) := by
    simpa using acceptProb_le_one M x O
  have hhigh : Tendsto (fun k => 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (k + 1)) atTop
      (𝓝 (1 - rejectProb M x O)) := by
    simpa using tendsto_const_nhds.add hpow
  exact le_of_tendsto_of_tendsto ht hhigh <| Eventually.of_forall fun k => by
    simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).2

/-- When `M` halts almost surely on `x` (`acceptProb + rejectProb = 1`), reflective completion
leaves its acceptance probability unchanged (`2611.14454` §1.1). -/
theorem completedProb_eq_acceptProb_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} {x : ℕ} (hhalts : acceptProb M x O + rejectProb M x O = 1) :
    completedProb M x O = acceptProb M x O := by
  linarith [acceptProb_le_completedProb hO M x, completedProb_le_one_sub_rejectProb hO M x]

/-! ### Raw `O`-Oracle Semimeasures vs. Completed `O`-Oracle Probability Measures -/

/-- Sub-probability kernel induced directly by `M`'s raw acceptance/rejection probabilities. -/
noncomputable def rawOracleKernel (M : Code) (O : Query → ℝ) : Kernel Bool where
  toFun h b :=
    if b then ENNReal.ofReal (acceptProb M (encode h) O)
    else ENNReal.ofReal (rejectProb M (encode h) O)
  sum_le_one h := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (acceptProb_nonneg _ _ _) (rejectProb_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (by linarith [acceptProb_add_rejectProb_le_one M (encode h) O])

/-- Raw `O`-oracle sequential semimeasure `λ_M^O` (`1609.05058` eq. (1)). -/
noncomputable def oracleSemimeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (rawOracleKernel M O).pathProb

theorem isSemimeasure_oracleSemimeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (oracleSemimeasure M O) :=
  (rawOracleKernel M O).isSemimeasure_pathProb

/-- Stochastic kernel induced by `M`'s reflectively completed probabilities `completedProb`. -/
noncomputable def completedKernel (M : Code) (O : Query → ℝ) : Kernel Bool where
  toFun h b :=
    if b then ENNReal.ofReal (completedProb M (encode h) O)
    else ENNReal.ofReal (1 - completedProb M (encode h) O)
  sum_le_one h := by
    obtain ⟨hc0, hc1⟩ := completedProb_mem_Icc M (encode h) O
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hc0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem isStochastic_completedKernel (M : Code) (O : Query → ℝ) :
    (completedKernel M O).IsStochastic := by
  intro h
  obtain ⟨hc0, hc1⟩ := completedProb_mem_Icc M (encode h) O
  rw [Fintype.sum_bool]
  simp only [completedKernel, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hc0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- **Reflectively Completed Measure `λ̄_M^O`** (`1609.05058` §2.2, `2611.14454` §2.1). -/
noncomputable def completedMeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (completedKernel M O).pathProb

@[simp] theorem completedMeasure_nil (M : Code) (O : Query → ℝ) :
    completedMeasure M O [] = 1 := rfl

theorem isMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsMeasure (completedMeasure M O) :=
  Kernel.isMeasure_pathProb (isStochastic_completedKernel M O)

theorem isSemimeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (completedMeasure M O) :=
  (isMeasure_completedMeasure M O).isSemimeasure

/-- **Completion Monotonicity (`1609.05058` §2.2: `λ̄_T^O(x) ≥ λ_T^O(x)`)**:
under a reflective oracle `O`, `completedMeasure M O` dominates `oracleSemimeasure M O` everywhere
with constant `1`. -/
theorem oracleSemimeasure_le_completedMeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    oracleSemimeasure M O h ≤ completedMeasure M O h := by
  have hstep : ∀ (pre t : List Bool),
      Kernel.pathProbFrom (rawOracleKernel M O) pre t ≤
        Kernel.pathProbFrom (completedKernel M O) pre t := by
    intro pre t
    induction t generalizing pre with
    | nil => simp
    | cons b t ih =>
      simp only [Kernel.pathProbFrom_cons]
      refine mul_le_mul' ?_ (ih (pre ++ [b]))
      have h1 := acceptProb_le_completedProb hO M (encode pre)
      have h2 := completedProb_le_one_sub_rejectProb hO M (encode pre)
      cases b
      · simp only [rawOracleKernel, completedKernel, Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [rawOracleKernel, completedKernel, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal h1
  exact hstep [] h

/-- When `M` halts almost surely at every history, its reflective completion `completedMeasure M O`
coincides identically with `oracleSemimeasure M O`. -/
theorem completedMeasure_eq_oracleSemimeasure_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} (hhalts : ∀ h : List Bool, acceptProb M (encode h) O + rejectProb M (encode h) O = 1) :
    completedMeasure M O = oracleSemimeasure M O := by
  have hk : completedKernel M O = rawOracleKernel M O := by
    ext h b
    have heq := completedProb_eq_acceptProb_of_halts hO (hhalts h)
    have hrej : 1 - acceptProb M (encode h) O = rejectProb M (encode h) O := by
      linarith [hhalts h]
    cases b <;> simp [completedKernel, rawOracleKernel, heq, hrej]
  unfold completedMeasure oracleSemimeasure
  rw [hk]

/-! ### Universal Reflective Solomonoff Mixture `reflectiveM O` (`2611.14454` §2.1) -/

/-- Universal prior weight `2^{-(i + 1)}` on the `i`-th `Code` in `Denumerable.ofNat Code`. -/
noncomputable def reflectiveWeight (i : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (i + 1)

theorem tsum_reflectiveWeight : ∑' i : ℕ, reflectiveWeight i = 1 :=
  tsum_geometric_two_inv_succ

/-- **Universal `O`-Reflective Solomonoff Predictor `reflectiveM O`** (`2611.14454` §2.1, `ξ^O`):
countable mixture `∑' i, 2^{-(i + 1)} * completedMeasure (ofNat Code i) O` over all `O`-oracle
probabilistic Turing machines. -/
noncomputable def reflectiveM (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)

/-- **`reflectiveM O` is a proper probability measure** (`IsMeasure`), not merely a semimeasure. -/
theorem isMeasure_reflectiveM (O : Query → ℝ) : IsMeasure (reflectiveM O) where
  nil := by
    simp only [reflectiveM, mixture, (isMeasure_completedMeasure _ O).nil, mul_one]
    exact tsum_reflectiveWeight
  additive h := by
    simp only [reflectiveM, mixture]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun i => ?_
    rw [← Finset.mul_sum, (isMeasure_completedMeasure (ofNat Code i) O).additive h]

theorem isSemimeasure_reflectiveM (O : Query → ℝ) : IsSemimeasure (reflectiveM O) :=
  (isMeasure_reflectiveM O).isSemimeasure

/-- **Universal Dominance over `O`-Completed Environments (`2611.14454` §2.1)**:
`reflectiveM O` multiplicatively dominates `completedMeasure M O` for every `M : Code` with explicit
weight `2^{-(encode M + 1)} > 0`. -/
theorem reflectiveM_dominates_completed (O : Query → ℝ) (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * completedMeasure M O h ≤ reflectiveM O h := by
  have h := mul_le_mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)
    (encode M) h
  simpa [reflectiveM, reflectiveWeight, ofNat_encode] using h

/-- **Universal Dominance over Raw `O`-Oracle Semimeasures**: under any reflective oracle `O`,
`reflectiveM O` multiplicatively dominates `oracleSemimeasure M O` for every `M : Code`. -/
theorem reflectiveM_dominates_semimeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * oracleSemimeasure M O h ≤ reflectiveM O h :=
  (mul_le_mul_right (oracleSemimeasure_le_completedMeasure hO M h) _).trans
    (reflectiveM_dominates_completed O M h)

/-- Step command of the fair-coin oracle machine: flips a `1/2` coin and outputs its result. -/
def fairCoinCmd : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inl halfThresh)
  | b :: _ => Sum.inl b

theorem exists_fairCoinOracleCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (fairCoinCmd trace)) := by
  have haux : Computable fun n : ℕ =>
      let tr := ((decode (α := ℕ × List Bool) n).getD (0, [])).2
      encode (if tr = [] then (Sum.inr (Sum.inl halfThresh) : OracleCmd)
        else Sum.inl (tr.headD false)) := by
    computable_tac
  have hcmd : Computable fun n : ℕ =>
      encode (fairCoinCmd ((decode (α := ℕ × List Bool) n).getD (0, [])).2) :=
    haux.of_eq fun n => by
      rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hcmd.partrec)
  refine ⟨c, fun x trace => ?_⟩
  rw [hc]
  simp [encodek]

noncomputable def fairCoinOracleCode : Code :=
  Classical.choose exists_fairCoinOracleCode

/-- Any oracle machine whose completed probability is identically `1 / 2` on all binary histories
induces the fair-coin cylinder measure `2^{-|h|}`. -/
theorem completedMeasure_eq_pow_half_of_completedProb_half (M : Code) (O : Query → ℝ)
    (hprob : ∀ x : List Bool, completedProb M (encode x) O = 1 / 2) (h : List Bool) :
    completedMeasure M O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    rw [completedMeasure, Kernel.pathProb_append_singleton, ← completedMeasure, ih,
      List.length_append, List.length_singleton, pow_succ]
    congr 1
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    cases b
    · change ENNReal.ofReal (1 - completedProb M (encode x) O) = 2⁻¹
      rw [hprob x, hsub, hhalf]
    · change ENNReal.ofReal (completedProb M (encode x) O) = 2⁻¹
      rw [hprob x, hhalf]

theorem completedMeasure_fairCoinOracleCode {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure fairCoinOracleCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
  refine completedMeasure_eq_pow_half_of_completedProb_half fairCoinOracleCode O (fun x => ?_) h
  have hc : ∀ trace, Code.eval fairCoinOracleCode (encode (encode x, trace)) =
      Part.some (encode (fairCoinCmd trace)) :=
    Classical.choose_spec exists_fairCoinOracleCode (encode x)
  have hB : IsBoundedCmd 2 fairCoinCmd [] :=
    IsBoundedCmd.step_coin halfThresh rfl
      (IsBoundedCmd.halt true rfl)
      (IsBoundedCmd.halt false rfl)
  rw [completedProb_eq_acceptProb_of_halts hO (acceptProb_add_rejectProb_eq_one_of_bounded hc hB O),
    acceptProb_of_bounded hc hB O]
  have hcl : clamp01 (threshVal halfThresh) = 1 / 2 := by
    rw [threshVal_halfThresh]
    exact clamp01_of_mem_Icc ⟨by norm_num, by norm_num⟩
  simp only [specTree, fairCoinCmd, List.nil_append, hcl]
  ring

/-- **`reflectiveM O` has full support (`2611.14454` §2.1)**: under any reflective oracle `O`,
every finite binary history `h` receives strictly positive probability. -/
theorem reflectiveM_pos {O : Query → ℝ} (hO : IsReflectiveOracle O) (h : List Bool) :
    0 < (reflectiveM O h).toReal := by
  refine ENNReal.toReal_pos ?_ ((isSemimeasure_reflectiveM O).ne_top h)
  have hdom := reflectiveM_dominates_completed O fairCoinOracleCode h
  rw [completedMeasure_fairCoinOracleCode hO h] at hdom
  have hpos : (2⁻¹ : ℝ≥0∞) ^ (encode fairCoinOracleCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp))
  exact fun h0 => hpos (le_antisymm (hdom.trans h0.le) zero_le)

/-- Concrete `O`-oracle environment embedding the self-referential reflective agent `liarMachine`
at every step: queries `liarQuery` and emits its answer as the stream bit. -/
noncomputable def liarStreamCmd : List Bool → OracleCmd
  | [] => Sum.inr (Sum.inr liarQuery)
  | b :: _ => Sum.inl b

theorem exists_liarStreamCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarStreamCmd trace)) := by
  have haux : Computable fun n : ℕ =>
      let tr := ((decode (α := ℕ × List Bool) n).getD (0, [])).2
      encode (if tr = [] then (Sum.inr (Sum.inr liarQuery) : OracleCmd)
        else Sum.inl (tr.headD false)) := by
    computable_tac
  have hcmd : Computable fun n : ℕ =>
      encode (liarStreamCmd ((decode (α := ℕ × List Bool) n).getD (0, [])).2) :=
    haux.of_eq fun n => by
      rcases ((decode (α := ℕ × List Bool) n).getD (0, [])).2 with _ | ⟨b, tl⟩ <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hcmd.partrec)
  refine ⟨c, fun x trace => ?_⟩
  rw [hc]
  simp [encodek]

noncomputable def liarStreamCode : Code :=
  Classical.choose exists_liarStreamCode

/-- **Dominance over Embedded Self-Referential Agents**: `reflectiveM O` dominates the stream
environment `liarStreamCode` generated by querying `liarMachine`, and under any reflective oracle `O`
evaluates `liarStreamCode`'s exact uniform equilibrium law `2^{-|h|}`. -/
theorem reflectiveM_dominates_embedded_liar {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length ∧
    (2⁻¹ : ℝ≥0∞) ^ (encode liarStreamCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≤ reflectiveM O h := by
  have heq : completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
    refine completedMeasure_eq_pow_half_of_completedProb_half liarStreamCode O (fun x => ?_) h
    have hc : ∀ trace, Code.eval liarStreamCode (encode (encode x, trace)) =
        Part.some (encode (liarStreamCmd trace)) :=
      Classical.choose_spec exists_liarStreamCode (encode x)
    have hB : IsBoundedCmd 2 liarStreamCmd [] :=
      IsBoundedCmd.step_query liarQuery rfl
        (IsBoundedCmd.halt true rfl)
        (IsBoundedCmd.halt false rfl)
    rw [completedProb_eq_acceptProb_of_halts hO
          (acceptProb_add_rejectProb_eq_one_of_bounded hc hB O),
      acceptProb_of_bounded hc hB O]
    have hcl : clamp01 (O liarQuery) = 1 / 2 := by
      rw [clamp01_of_mem_Icc (hO.mem_Icc liarQuery), reflective_liar_eq_half hO]
    simp only [specTree, liarStreamCmd, List.nil_append, hcl]
    ring
  exact ⟨heq, heq ▸ reflectiveM_dominates_completed O liarStreamCode h⟩

/-! ### Stick-Breaking Chronological Reflective Environments and `reflectiveChronM` -/

/-- Recursive stick-breaking probability vector on `Fin m` (`m ≥ 1`) generated from a sequence of
splitting fractions `f : ℕ → ℝ` in `[0, 1]`, summing identically to `1`. -/
noncomputable def stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, Fin m → ℝ
  | 0, i => i.elim0
  | 1, _ => 1
  | _ + 2, i =>
    Fin.cases (clamp01 (f 0))
      (fun j => (1 - clamp01 (f 0)) * stickBreak (fun k => f (k + 1)) j) i

theorem stickBreak_nonneg (f : ℕ → ℝ) : ∀ {m : ℕ} (i : Fin m), 0 ≤ stickBreak f i
  | 0, i => i.elim0
  | 1, _ => zero_le_one
  | m + 2, i => by
    refine Fin.cases ?_ ?_ i
    · exact (clamp01_mem_Icc (f 0)).1
    · intro j
      simp only [stickBreak, Fin.cases_succ]
      exact mul_nonneg (by linarith [(clamp01_mem_Icc (f 0)).2])
        (stickBreak_nonneg (fun k => f (k + 1)) j)

theorem sum_stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, 0 < m → ∑ i : Fin m, stickBreak f i = 1
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [stickBreak]
  | m + 2, _ => by
    rw [Fin.sum_univ_succ]
    simp only [stickBreak, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    rw [sum_stickBreak (fun k => f (k + 1)) (Nat.succ_pos m)]
    ring

/-- Step conditional `completedChronStep M O as es a e` over any finite action type `A` and
finite nonempty percept type `E`, indexing both via `Fintype.equivFin` so no `Primcodable`
instance is needed. -/
noncomputable def completedChronStep {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) (a : A) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal <|
    stickBreak
      (fun k => completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val),
          (Fintype.equivFin A a).val, k)) O)
      (Fintype.equivFin E e)

/-- Chronological environment `completedChronEnv M O` over finite `(A, E)` (`1609.05058` §3.2).
Both actions and percepts are indexed via `Fintype.equivFin` so neither `[Primcodable A]` nor
`[Primcodable E]` is required. -/
noncomputable def completedChronEnvFrom {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) : List A → List E → List A → List E → ℝ≥0∞
  | _, _, [], [] => 1
  | preA, preE, a :: as, e :: es =>
    completedChronStep M O preA preE a e *
      completedChronEnvFrom M O (preA ++ [a]) (preE ++ [e]) as es
  | _, _, _, _ => 0

noncomputable def completedChronEnv {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  completedChronEnvFrom M O [] [] as es

@[simp] theorem completedChronEnv_nil {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    completedChronEnv (A := A) (E := E) M O [] [] = 1 := rfl

private theorem completedChronEnvFrom_length_ne {A E : Type} [Fintype A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length ≠ es.length → completedChronEnvFrom M O preA preE as es = 0
  | _, _, [], [] => fun h => absurd rfl h
  | _, _, [], _ :: _ => fun _ => rfl
  | _, _, _ :: _, [] => fun _ => rfl
  | preA, preE, a :: as, e :: es => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [completedChronEnvFrom,
      completedChronEnvFrom_length_ne M O (preA ++ [a]) (preE ++ [e]) as es (by omega)]

theorem completedChronEnvFrom_append_singleton {A E : Type} [Fintype A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length = es.length → ∀ (a : A) (e : E),
      completedChronEnvFrom M O preA preE (as ++ [a]) (es ++ [e]) =
        completedChronEnvFrom M O preA preE as es *
          completedChronStep M O (preA ++ as) (preE ++ es) a e
  | preA, preE, [], [], _, a, e => by simp [completedChronEnvFrom]
  | preA, preE, a₀ :: as, e₀ :: es, hlen, a, e => by
    simp only [List.length_cons] at hlen
    have ih := completedChronEnvFrom_append_singleton M O (preA ++ [a₀]) (preE ++ [e₀])
      as es (by omega) a e
    simp only [List.cons_append, completedChronEnvFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isChronMeasure_completedChronEnv {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    IsChronMeasure (completedChronEnv (A := A) (E := E) M O) where
  nil := rfl
  length_ne hlen := completedChronEnvFrom_length_ne M O [] [] _ _ hlen
  chron_additive as es hlen a := by
    have happ : ∀ e : E, completedChronEnv M O (as ++ [a]) (es ++ [e]) =
        completedChronEnv M O as es * completedChronStep M O as es a e := by
      intro e
      simpa [completedChronEnv] using completedChronEnvFrom_append_singleton M O [] [] as es hlen a e
    simp only [happ, ← Finset.mul_sum, completedChronStep]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val),
          (Fintype.equivFin A a).val, k)) O
    have hsum_real : ∑ e : E, ENNReal.ofReal (stickBreak f (Fintype.equivFin E e)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => stickBreak_nonneg f _)]
      have hbij : ∑ e : E, stickBreak f (Fintype.equivFin E e) =
          ∑ i : Fin (Fintype.card E), stickBreak f i :=
        Fintype.sum_equiv (Fintype.equivFin E) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum_real, mul_one]

/-- **Universal `O`-Reflective Chronological Prior `reflectiveChronM O`** (`1609.05058` §3.2, `ξ`):
mixture over all `O`-completed chronological environments `completedChronEnv (ofNat Code i) O`. -/
noncomputable def reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  ∑' i : ℕ, reflectiveWeight i * completedChronEnv (ofNat Code i) O as es

theorem isChronMeasure_reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronMeasure (reflectiveChronM A E O) where
  nil := by
    simp only [reflectiveChronM, (isChronMeasure_completedChronEnv _ O).nil, mul_one]
    exact tsum_reflectiveWeight
  length_ne hlen := by
    simp only [reflectiveChronM, (isChronMeasure_completedChronEnv _ O).length_ne hlen,
      mul_zero, tsum_zero]
  chron_additive as es hlen a := by
    simp only [reflectiveChronM]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun i => ?_
    rw [← Finset.mul_sum, (isChronMeasure_completedChronEnv (ofNat Code i) O).chron_additive
      as es hlen a]

theorem isChronSemimeasure_reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronSemimeasure (reflectiveChronM A E O) :=
  (isChronMeasure_reflectiveChronM A E O).isChronSemimeasure

/-- **Chronological Dominance of `reflectiveChronM O` (`1609.05058` Proposition 20)**:
`reflectiveChronM A E O` multiplicatively dominates every `completedChronEnv M O`. -/
theorem reflectiveChronM_dominates {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (M : Code) :
    ChronDominates (reflectiveChronM A E O) (completedChronEnv M O) := by
  refine ⟨(2⁻¹ : ℝ≥0∞) ^ (encode M + 1), pow_ne_zero _ (by simp), by simp, fun as es => ?_⟩
  have h := le_tsum (fun i : ℕ => reflectiveWeight i * completedChronEnv (ofNat Code i) O as es)
    (encode M)
  simpa [reflectiveChronM, reflectiveWeight, ofNat_encode] using h

/-! ### Merging, `k`-Step Pinsker Regret, and Kusum's Incomplete-Model Bound (`2611.14454`) -/

theorem isBitMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsBitMeasure (fun x => (completedMeasure M O x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp [(isMeasure_completedMeasure M O).nil]
  additive x := by
    have h := (isMeasure_completedMeasure M O).additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, completedMeasure M O y ≠ ⊤ :=
      (isSemimeasure_completedMeasure M O).ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]

theorem isBitMeasure_reflectiveM (O : Query → ℝ) :
    IsBitMeasure (fun x => (reflectiveM O x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp [(isMeasure_reflectiveM O).nil]
  additive x := by
    have h := (isMeasure_reflectiveM O).additive x
    rw [Fintype.sum_bool, add_comm] at h
    have hf : ∀ y, reflectiveM O y ≠ ⊤ := (isSemimeasure_reflectiveM O).ne_top
    rw [← ENNReal.toReal_add (hf _) (hf _), h]

/-- **One-Step Solomonoff–Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared prediction error over any horizon
`N` is at most `((encode M + 1) * log 2) / 2`. -/
theorem sum_expectedSqError_reflectiveM_le (O : Query → ℝ) (M : Code) (N : ℕ) :
    ∑ t ∈ Finset.range N,
      expectedSqError (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) t ≤
      ((encode M + 1 : ℝ) * Real.log 2) / 2 := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h' := sum_expectedSqError_le (isBitMeasure_completedMeasure M O) hν hc hdom N
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h'

/-- **`k`-Step Block Pinsker Regret Bound for `reflectiveM O`**: against any `O`-completed
environment `completedMeasure M O`, cumulative expected squared `k`-step `ℓ¹` distance is bounded by
`2 * k * ((encode M + 1) * log 2)`. -/
theorem sum_expectedSqBlockDist_reflectiveM_le (O : Query → ℝ) (M : Code) (N k : ℕ) :
    ∑ n ∈ Finset.range N,
      expectedSqBlockDist (fun x => (completedMeasure M O x).toReal)
        (fun x => (reflectiveM O x).toReal) n k ≤
      2 * k * ((encode M + 1 : ℝ) * Real.log 2) := by
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * (completedMeasure M O x).toReal ≤
      (reflectiveM O x).toReal := fun x => by
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  have hμ := isSeqMeasure_iff_isBitMeasure.2 (isBitMeasure_completedMeasure M O)
  have hν : IsSeqSemimeasure (fun x => (reflectiveM O x).toReal) :=
    isSeqSemimeasure_iff_isBitSemimeasure.2
      ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
        fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have h := sum_expectedSqBlockDist_le hμ hν hc hdom N k
  rwa [one_div, inv_pow, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at h

/-- **Blackwell–Dubins Uniform Multi-Step Merging for `reflectiveM O`**:
along `seqMeasure (completedMeasure M O)`-almost every infinite bit sequence `z`, the `k`-step
predictions of `reflectiveM O` merge with `completedMeasure M O` uniformly in `k`. -/
theorem ae_mergesAlong_reflectiveM (O : Query → ℝ) (M : Code) :
    ∀ᵐ z ∂seqMeasure (completedMeasure M O),
      MergesAlong (fun x => (reflectiveM O x).toReal)
        (prefixMass (seqMeasure (completedMeasure M O))) z := by
  set P := seqMeasure (completedMeasure M O)
  have hadd : ∀ x, completedMeasure M O (x ++ [false]) + completedMeasure M O (x ++ [true]) =
      completedMeasure M O x := fun x => by
    have h := (isMeasure_completedMeasure M O).additive x
    rwa [Fintype.sum_bool, add_comm] at h
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_seqMeasure (isMeasure_completedMeasure M O).nil
  have hν : IsBitSemimeasure (fun x => (reflectiveM O x).toReal) :=
    ⟨(isBitMeasure_reflectiveM O).nonneg, (isBitMeasure_reflectiveM O).nil.le,
      fun x => ((isBitMeasure_reflectiveM O).additive x).le⟩
  have hc : (0 : ℝ) < (2⁻¹ : ℝ) ^ (encode M + 1) := by positivity
  have hdom : ∀ x, (2⁻¹ : ℝ) ^ (encode M + 1) * prefixMass P x ≤ (reflectiveM O x).toReal := by
    intro x
    have hP : prefixMass P x = (completedMeasure M O x).toReal := by
      rw [prefixMass_eq, measureReal_def,
        seqMeasure_cyl ((isSemimeasure_completedMeasure M O).ne_top []) hadd x]
    rw [hP]
    have h := ENNReal.toReal_mono ((isSemimeasure_reflectiveM O).ne_top x)
      (reflectiveM_dominates_completed O M x)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using h
  exact ae_mergesAlong hν hc hdom

/-- Distance from a forecast `p ∈ [0, 1]` to a constraint interval `[a, b]` (`2611.14454` Thm. 2.6):
`max (max (a - p) (p - b)) 0`. -/
noncomputable def intervalDist (p a b : ℝ) : ℝ :=
  max (max (a - p) (p - b)) 0

/-- Clamping `p` onto `[a, b]` (`a ≤ b`) changes `p` by exactly `|clamp - p| = intervalDist p a b`. -/
theorem abs_clamp_sub_eq_intervalDist {p a b : ℝ} (hab : a ≤ b) :
    |max a (min p b) - p| = intervalDist p a b := by
  unfold intervalDist
  rcases lt_or_ge p a with hpa | hap
  · have hmin : min p b = p := min_eq_left (hpa.le.trans hab)
    have hmax : max a p = a := max_eq_left hpa.le
    rw [hmin, hmax, abs_of_pos (sub_pos.2 hpa)]
    have h1 : max (a - p) (p - b) = a - p := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith)]
  · rcases le_or_gt p b with hpb | hbp
    · rw [min_eq_left hpb, max_eq_right hap, sub_self, abs_zero]
      have h1 : max (a - p) (p - b) ≤ 0 := max_le (by linarith) (by linarith)
      rw [max_eq_right h1]
    · rw [min_eq_right hbp.le, max_eq_right hab, abs_of_neg (by linarith)]
      have h1 : max (a - p) (p - b) = p - b := max_eq_right (by linarith)
      rw [h1, max_eq_left (by linarith)]
      ring

/-- One-step Bernoulli Bregman/KL projection inequality (`2611.14454` eq. (4)):
when `m ∈ [a, b] ⊆ [0, 1]` and `q = max a (min p b)` with `p ∈ (0, 1)`,
`2 * intervalDist p a b ^ 2 ≤ m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p))`. -/
theorem two_mul_sq_intervalDist_le_kl_diff {m p a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hma : a ≤ m) (hmb : m ≤ b) (hp0 : 0 < p) (hp1 : p < 1) :
    let q := max a (min p b)
    2 * intervalDist p a b ^ 2 ≤
      m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p)) := by
  intro q
  have hq0 : 0 ≤ q := le_max_of_le_left ha0
  have hq1 : q ≤ 1 := max_le (hab.trans hb1) ((min_le_right p b).trans hb1)
  have hpinsker := two_mul_sq_le_binaryKL hq0 hq1 hp0 hp1
  have hdist_sq : (q - p) ^ 2 = intervalDist p a b ^ 2 := by
    rw [← sq_abs, abs_clamp_sub_eq_intervalDist hab]
  rw [← hdist_sq]
  -- Show `(m - q)` and `log (q / p)` + `log ((1 - p) / (1 - q))` have the same sign:
  rcases hq0.eq_or_lt with hq_zero | hq_pos
  · -- `q = 0` forces `a = 0` and `min p b = 0`; since `p > 0`, `b = 0`, hence `m = 0 = q`:
    have ha_zero : a = 0 := le_antisymm (hq_zero ▸ le_max_left a (min p b)) ha0
    have hmin_zero : min p b ≤ 0 := hq_zero ▸ le_max_right a (min p b)
    have hb_zero : b = 0 := le_antisymm (by
      rcases min_cases p b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith) (ha_zero ▸ hab)
    have hm_zero : m = 0 := le_antisymm (hb_zero ▸ hmb) (ha_zero ▸ hma)
    change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
    rw [hm_zero, ← hq_zero]
    simpa [← hq_zero] using hpinsker
  · rcases hq1.eq_or_lt with hq_one | hq_lt1
    · -- `q = 1`: since `p < 1`, `min p b < 1`, so `a = 1`, hence `b = 1` and `m = 1 = q`:
      have hmin_lt : min p b < 1 := lt_of_le_of_lt (min_le_left p b) hp1
      have ha_one : a = 1 := by
        rcases max_cases a (min p b) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.symm.trans hq_one
        · linarith
      have hm_one : m = 1 := le_antisymm ( hmb.trans hb1 ) (ha_one ▸ hma)
      change 2 * (q - p) ^ 2 ≤ m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))
      rw [hm_one]
      simpa [hq_one] using hpinsker
    · -- Interior `0 < q < 1`: use exact identity `(m - q) * log ((q * (1 - p)) / (p * (1 - q))) ≥ 0`:
      have hgap : (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) -
          (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) =
          (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) := by ring
      suffices hnonneg : 0 ≤ (m - q) * (Real.log (q / p) - Real.log ((1 - q) / (1 - p))) by
        linarith
      rcases lt_or_ge p a with hpa | hap
      · -- `p < a`: `q = a`, so `m ≥ q > p` and `1 - q < 1 - p`:
        have hqa : q = a := by
          dsimp [q]
          rw [min_eq_left (hpa.le.trans hab), max_eq_left hpa.le]
        have hmq : 0 ≤ m - q := by linarith
        have hl1 : 0 ≤ Real.log (q / p) :=
          Real.log_nonneg ((one_le_div hp0).2 (by linarith))
        have hl2 : Real.log ((1 - q) / (1 - p)) ≤ 0 :=
          Real.log_nonpos (div_nonneg (by linarith) (by linarith))
            ((div_le_one (by linarith)).2 (by linarith))
        exact mul_nonneg hmq (by linarith)
      · rcases le_or_gt p b with hpb | hbp
        · -- `a ≤ p ≤ b`: `q = p`, log terms vanish:
          have hqp : q = p := by
            dsimp [q]
            rw [min_eq_left hpb, max_eq_right hap]
          simp [hqp]
        · -- `b < p`: `q = b`, so `m ≤ q < p` and `1 - q > 1 - p`:
          have hqb : q = b := by
            dsimp [q]
            rw [min_eq_right hbp.le, max_eq_right hab]
          have hmq : m - q ≤ 0 := by linarith
          have hl1 : Real.log (q / p) ≤ 0 :=
            Real.log_nonpos (div_nonneg hq0 hp0.le) ((div_le_one hp0).2 (by linarith))
          have hl2 : 0 ≤ Real.log ((1 - q) / (1 - p)) :=
            Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
          exact mul_nonneg_of_nonpos_of_nonpos hmq (by linarith)

/-- Projected comparison measure `ν_I` (`2611.14454` Proof of Theorem 2.6) clamping `ξ`'s next-bit
forecast `ξ(x ++ [true]) / ξ x` onto `[l x, u x]` at every history `x`. -/
noncomputable def intervalProjKernel (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) : Kernel Bool where
  toFun x b :=
    let q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)
  sum_le_one x := by
    set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
    have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

noncomputable def intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : List Bool) : ℝ :=
  ((intervalProjKernel ξ l u hl0 hlu hu1).pathProb x).toReal

theorem isBitMeasure_intervalProjMeasure (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) :
    IsBitMeasure (intervalProjMeasure ξ l u hl0 hlu hu1) := by
  have hstoch : (intervalProjKernel ξ l u hl0 hlu hu1).IsStochastic := by
    intro x
    set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
    have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
    have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
    rw [Fintype.sum_bool]
    simp only [intervalProjKernel, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have hm := Kernel.isMeasure_pathProb hstoch
  refine ⟨fun _ => ENNReal.toReal_nonneg, by simp [intervalProjMeasure, hm.nil], fun x => ?_⟩
  have h := hm.additive x
  rw [Fintype.sum_bool, add_comm] at h
  have hf : ∀ y, (intervalProjKernel ξ l u hl0 hlu hu1).pathProb y ≠ ⊤ :=
    (intervalProjKernel ξ l u hl0 hlu hu1).pathProb_ne_top
  simp only [intervalProjMeasure]
  rw [← ENNReal.toReal_add (hf _) (hf _), h]

private theorem intervalProjMeasure_step (ξ l u : List Bool → ℝ)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1) (x : List Bool) :
    intervalProjMeasure ξ l u hl0 hlu hu1 (x ++ [true]) =
      intervalProjMeasure ξ l u hl0 hlu hu1 x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
    intervalProjMeasure ξ l u hl0 hlu hu1 (x ++ [false]) =
      intervalProjMeasure ξ l u hl0 hlu hu1 x *
        (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) := by
  set q := max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))
  have hq0 : 0 ≤ q := le_max_of_le_left (hl0 x)
  have hq1 : q ≤ 1 := max_le ((hlu x).trans (hu1 x)) ((min_le_right _ _).trans (hu1 x))
  constructor
  · simp only [intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
      ↓reduceIte]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0]
  · simp only [intervalProjMeasure, Kernel.pathProb_append_singleton, intervalProjKernel,
      Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]

private theorem intervalProjMeasure_pos_of_compat {ξ μ l u : List Bool → ℝ}
    (hξ : IsBitMeasure ξ) (hξ_pos : ∀ x, 0 < ξ x)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hμ : IsBitMeasure μ)
    (hcompat : ∀ x, l x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ u x * μ x) :
    ∀ x, 0 < μ x → 0 < intervalProjMeasure ξ l u hl0 hlu hu1 x := by
  set ν := intervalProjMeasure ξ l u hl0 hlu hu1
  have hν : IsBitMeasure ν := isBitMeasure_intervalProjMeasure ξ l u hl0 hlu hu1
  have hν_step : ∀ x, ν (x ++ [true]) = ν x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
      ν (x ++ [false]) = ν x * (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) :=
    intervalProjMeasure_step ξ l u hl0 hlu hu1
  intro x
  induction x using List.reverseRecOn with
  | nil => intro _; rw [hν.nil]; exact zero_lt_one
  | append_singleton y b ih =>
    intro hμ_yb
    have hμ_y : 0 < μ y := by
      have hadd := hμ.additive y
      have h0f := hμ.nonneg (y ++ [false])
      have h0t := hμ.nonneg (y ++ [true])
      cases b <;> linarith
    have hν_y : 0 < ν y := ih hμ_y
    set p := ξ (y ++ [true]) / ξ y
    have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
    have hp1 : p < 1 :=
      (div_lt_one (hξ_pos y)).2 (by linarith [hξ.additive y, hξ_pos (y ++ [false])])
    set q := max (l y) (min p (u y))
    cases b
    · rw [(hν_step y).2]
      have hq_lt1 : q < 1 := by
        by_contra hge1
        have hq1 : q = 1 := le_antisymm
          (max_le ((hlu y).trans (hu1 y)) ((min_le_right _ _).trans (hu1 y))) (not_lt.1 hge1)
        have hl1 : l y = 1 := by
          rcases max_cases (l y) (min p (u y)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hm.symm.trans hq1
          · linarith [min_le_left p (u y)]
        have hmt : μ y ≤ μ (y ++ [true]) := by
          have := (hcompat y).1; rw [hl1, one_mul] at this; exact this
        linarith [hμ.additive y]
      exact mul_pos hν_y (by linarith)
    · rw [(hν_step y).1]
      have hq_pos : 0 < q := by
        by_contra hle0
        have hq0 : q = 0 := le_antisymm (not_lt.1 hle0) (le_max_of_le_left (hl0 y))
        have hmin0 : min p (u y) ≤ 0 := hq0 ▸ le_max_right (l y) (min p (u y))
        have hu0 : u y = 0 := le_antisymm
          (by rcases min_cases p (u y) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith) (hl0 y |>.trans (hlu y))
        have hmt : μ (y ++ [true]) ≤ 0 := by
          have := (hcompat y).2; rw [hu0, zero_mul] at this; exact this
        linarith
      exact mul_pos hν_y hq_pos

/-- **Kusum's Incomplete-Model Projection Theorem (`2611.14454` Theorem 2.6)**:
let `[l x, u x] ⊆ [0, 1]` specify conditional interval constraints at each history `x`, let `ξ` be
a full-support probability measure dominating its `[l, u]`-projection `ν_I` with constant `c > 0`,
and let `μ` be *any* probability measure compatible with `[l, u]` (`l x * μ x ≤ μ (x ++ [true]) ≤ u x * μ x`,
even if `μ` is uncomputable!). Then over every horizon `N`,
`2 * ∑_{t < N} E_μ[dist(ξ(1 | x_{<t}), [l(x_{<t}), u(x_{<t})])^2] ≤ log (1 / c)`. -/
theorem sum_expectedSqIntervalDist_le {ξ μ l u : List Bool → ℝ}
    (hξ : IsBitMeasure ξ) (hξ_pos : ∀ x, 0 < ξ x)
    (hl0 : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hdom : ∀ x, c * intervalProjMeasure ξ l u hl0 hlu hu1 x ≤ ξ x)
    (hμ : IsBitMeasure μ)
    (hcompat : ∀ x, l x * μ x ≤ μ (x ++ [true]) ∧ μ (x ++ [true]) ≤ u x * μ x)
    (N : ℕ) :
    2 * ∑ t ∈ Finset.range N,
      ∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2 ≤
      Real.log (1 / c) := by
  set ν := intervalProjMeasure ξ l u hl0 hlu hu1
  have hν : IsBitMeasure ν := isBitMeasure_intervalProjMeasure ξ l u hl0 hlu hu1
  have hν_step : ∀ x, ν (x ++ [true]) = ν x * max (l x) (min (ξ (x ++ [true]) / ξ x) (u x)) ∧
      ν (x ++ [false]) = ν x * (1 - max (l x) (min (ξ (x ++ [true]) / ξ x) (u x))) :=
    intervalProjMeasure_step ξ l u hl0 hlu hu1
  have hac_ν : ∀ x, 0 < μ x → 0 < ν x :=
    intervalProjMeasure_pos_of_compat hξ hξ_pos hl0 hlu hu1 hμ hcompat
  -- Stepwise KL telescoping: `2 * E_μ[d_t^2] ≤ L (t + 1) - L t` where `L t = ∑_{|x|=t} μ x * log (ν x / ξ x)`:
  let L : ℕ → ℝ := fun t => ∑ x ∈ words Bool t, μ x * Real.log (ν x / ξ x)
  have hstep_le : ∀ t,
      2 * (∑ x ∈ words Bool t, μ x * intervalDist (ξ (x ++ [true]) / ξ x) (l x) (u x) ^ 2) ≤
        L (t + 1) - L t := by
    intro t
    dsimp only [L]
    rw [sum_words_bool_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (hμ.nonneg x).eq_or_lt with hμ0 | hμx
    · have hμf : μ (x ++ [false]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [true])]) (hμ.nonneg _)
      have hμt : μ (x ++ [true]) = 0 :=
        le_antisymm (by linarith [hμ.additive x, hμ.nonneg (x ++ [false])]) (hμ.nonneg _)
      rw [← hμ0, hμf, hμt]
      simp
    · have hνx : 0 < ν x := hac_ν x hμx
      set p := ξ (x ++ [true]) / ξ x
      have hp0 : 0 < p := div_pos (hξ_pos _) (hξ_pos _)
      have hp1 : p < 1 := (div_lt_one (hξ_pos x)).2 (by linarith [hξ.additive x, hξ_pos (x ++ [false])])
      have h1p : 1 - p = ξ (x ++ [false]) / ξ x := by
        have hadd := hξ.additive x
        have hne := (hξ_pos x).ne'
        dsimp [p]; field_simp; linarith
      set m := μ (x ++ [true]) / μ x
      have hma : l x ≤ m := (le_div_iff₀ hμx).2 (hcompat x).1
      have hmb : m ≤ u x := (div_le_iff₀ hμx).2 (hcompat x).2
      have h1m : 1 - m = μ (x ++ [false]) / μ x := by
        have hadd := hμ.additive x
        have hne := hμx.ne'
        dsimp [m]; field_simp; linarith
      set q := max (l x) (min p (u x))
      have hbreg := mul_le_mul_of_nonneg_left
        (two_mul_sq_intervalDist_le_kl_diff (hl0 x) (hlu x) (hu1 x) hma hmb hp0 hp1) hμx.le
      -- Relate `μ x * (m * log (q / p) + (1 - m) * log ((1 - q) / (1 - p)))` to the log increment:
      have hterm_t : μ x * (m * Real.log (q / p)) =
          μ (x ++ [true]) * (Real.log (ν (x ++ [true]) / ξ (x ++ [true])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [true])).eq_or_lt with hmt0 | hmt_pos
        · simp [m, ← hmt0]
        · have hνt : 0 < ν (x ++ [true]) := hac_ν _ hmt_pos
          have hqp : q / p = (ν (x ++ [true]) / ξ (x ++ [true])) / (ν x / ξ x) := by
            rw [(hν_step x).1]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [true])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * m = μ (x ++ [true]) := mul_div_cancel₀ _ hμx.ne'
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνt (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hterm_f : μ x * ((1 - m) * Real.log ((1 - q) / (1 - p))) =
          μ (x ++ [false]) * (Real.log (ν (x ++ [false]) / ξ (x ++ [false])) -
            Real.log (ν x / ξ x)) := by
        rcases (hμ.nonneg (x ++ [false])).eq_or_lt with hmf0 | hmf_pos
        · simp [h1m, ← hmf0]
        · have hνf : 0 < ν (x ++ [false]) := hac_ν _ hmf_pos
          have hqp : (1 - q) / (1 - p) = (ν (x ++ [false]) / ξ (x ++ [false])) / (ν x / ξ x) := by
            rw [(hν_step x).2, h1p]
            dsimp only [q, p]
            have h1 := (hξ_pos x).ne'
            have h2 := (hξ_pos (x ++ [false])).ne'
            have h3 := hνx.ne'
            field_simp
          have hmul_m : μ x * (1 - m) = μ (x ++ [false]) := by
            rw [h1m, mul_div_cancel₀ _ hμx.ne']
          rw [← mul_assoc, hmul_m, hqp,
            Real.log_div (div_pos hνf (hξ_pos _)).ne' (div_pos hνx (hξ_pos _)).ne']
      have hrhs : μ x * (m * Real.log (q / p) + (1 - m) * Real.log ((1 - q) / (1 - p))) =
          (μ (x ++ [false]) * Real.log (ν (x ++ [false]) / ξ (x ++ [false])) +
            μ (x ++ [true]) * Real.log (ν (x ++ [true]) / ξ (x ++ [true]))) -
          μ x * Real.log (ν x / ξ x) := by
        rw [mul_add, hterm_t, hterm_f, ← hμ.additive x]
        ring
      change 2 * (μ x * intervalDist p (l x) (u x) ^ 2) ≤ _
      linarith
  -- Sum `t = 0 .. N - 1`, telescope `L N - L 0`, and bound `L 0 = 0`, `L N ≤ log (1 / c)`:
  have htele : ∑ t ∈ Finset.range N, (L (t + 1) - L t) = L N - L 0 :=
    Finset.sum_range_sub L N
  have hL0 : L 0 = 0 := by
    simp [L, words_zero, hμ.nil, hν.nil, hξ.nil]
  have hLN : L N ≤ Real.log (1 / c) := by
    have hterm : ∀ x ∈ words Bool N, μ x * Real.log (ν x / ξ x) ≤ μ x * Real.log (1 / c) := by
      intro x _
      rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hνx := hac_ν x hpos
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hνx (hξ_pos x)) ?_) hpos.le
        rw [div_le_div_iff₀ (hξ_pos x) hc, one_mul, mul_comm]
        exact hdom x
    calc L N ≤ ∑ x ∈ words Bool N, μ x * Real.log (1 / c) := Finset.sum_le_sum hterm
      _ = Real.log (1 / c) := by
        rw [← Finset.sum_mul, (isSeqMeasure_iff_isBitMeasure.2 hμ).sum_words N, one_mul]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) => hstep_le t
  rw [← Finset.mul_sum, htele, hL0, sub_zero] at hsum
  exact hsum.trans hLN

end ReflectiveSolomonoff

end SOA.Agency
