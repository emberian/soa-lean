import SOA.Agency.OpenSource.OpenProblem10
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Bridging Open-Source `Prog3` Agents to Partial-Recursive `Nat.Partrec.Code` Machines

Compiles the open-source arithmetic agents of `SOA.Agency.OpenSource.Prog3Arith`,
`SOA.Agency.OpenSource.CDEBotPA`, and `SOA.Agency.OpenSource.OpenProblem10` into concrete,
always-halting `Nat.Partrec.Code` Turing machines, proves `Primrec₂ runProg3` and
`Computable₂ runProg3`, re-states Critch–Dennis–Russell Open Problem 10 directly on
`Nat.Partrec.Code.eval`, and proves unexploitability against **arbitrary** partial-recursive
`Nat.Partrec.Code` opponents.

## Main definitions and results

1. **Primitive Recursiveness of Bounded Proof Search and `Prog3` Execution (§1–§3):**
   * `Primcodable` instances for `TermRec`, `FormRec`, `RwRec`, `StepRec`, `ParseRec`, and
     `PADAGProof`, pure token-list verifier `checkDAGOnToks`, and `primrec_proofSearchOnToks`.
   * `primrec₂_bPair`, `primrec_bUnpair`, `primrec_bnumToks`, `primrec_encodeHyp`,
     `primrec_encodeProg3`, `decodeHyp`, and `decodeProg3` (`primrec_decodeProg3`,
     `decodeProg3_eq_some_iff`).
   * `primrec₂_runProg3Nat`, **`primrec₂_runProg3 : Primrec₂ runProg3`**,
     **`computable₂_runProg3 : Computable₂ runProg3`**, and **`primrec₂_outcomePA`**.

2. **Direct `Prog3`-Code Evaluator (`prog3EvalCode`, §4):**
   * Concrete curried `Nat.Partrec.Code` compiler `prog3EvalCode : Prog3 → Code` taking raw
     `encodeProg3` inputs: total on every `n : ℕ`, satisfying
     `(prog3EvalCode p).eval (encodeProg3 q) = Part.some (encodeAction3 (runProg3 p q))` and
     defaulting to `elseLeaf p` outside `Set.range encodeProg3`.

3. **Self-Verifying `Nat.Partrec.Code` Agent Compiler (`prog3ToCode`, §5):**
   * Built via Kleene's second recursion theorem (`Nat.Partrec.Code.fixed_point₂`) and
     `Code.curry`: `prog3ToCode p := universalRunner.curry (encodeProg3 p)`.
   * Takes **`Encodable.encode oppCode`** (the Mathlib Gödel number of any `oppCode : Code`) as
     input and halts on every `n : ℕ`.
   * **Architectural boundary (verified `Prog3` interpreter embedding vs. Kleene-$T$ search):**
     `Primrec extractProg3` and `extractProg3 oppCode = some q ↔ oppCode = prog3ToCode q`. Thus
     `prog3ToCode` is a **verified interpreter embedding of the `Prog3` open-source sublanguage
     into `Nat.Partrec.Code`** (rather than a Kleene-$T$ proof search over arbitrary `Code` ASTs):
     an opponent is accepted as `q` if and only if its `Code` is literally `prog3ToCode q`, while
     every Turing machine outside `Set.range prog3ToCode` triggers the cautious rightmost leaf
     `elseLeaf p` (`.E` for `CDEBot` and `EUPOD`, `.D` for `DUPOC`).
   * **Syntactic wrapper fragility & weld to `ZKProgramEquilibrium` (`padCode`):**
     Under the semantics-preserving identity wrapper `padCode c := Code.comp Code.id c`
     (`(padCode c).eval = c.eval`), `extractProg3 (padCode (prog3ToCode p)) = none`. Consequently,
     compiling agents through `padCode` collapses `(C, C)` cooperation to `(E, D)`, `(D, D)`, or
     `(E, C)` (`padCode_compiler_fragility`, `padCode_asymptotic_fragility`), while unpadded
     `outcomeCDECode k` retains universal minimax safety (`0 ≤ payoff`). This provides the exact
     architectural bridge to `SOA.Agency.Translucency.ZKProgramEquilibrium`, where behavioral
     zero-knowledge receipts restore compiler invariance under `padCode`.

4. **Complete 4-Part Open Problem 10 Capstone & Universal `Code` Unexploitability (§6):**
   * Concrete `Code` benchmark agents `dupocCode k`, `eupodCode k`, `cupodCode k`,
     `naiveCDECode k`, `stratifiedCDECode k`, `outcomeCDECode k`, `staggeredCDECode b1 k`,
     and `staggeredOutcomeCDECode b1 k`, together with `primrec_benchmark_codes`,
     `primrec_log2`, `primrec_polyLogBudget`, and uniform primitive recursiveness
     `primrec_staggeredCode_polyLog` of staggered `Code` families over `(Nat.log2 k + 1) ^ D`.
   * **Part 0 (`dupocCode_self_outcome`, `eupodCode_self_outcome`, `cupodCode_self_outcome`):**
     `dupocCode k` reaches `(C, C)`, `eupodCode k` reaches `(D, D)`, and `cupodCode k` never
     encroaches or exploits *any* `opp : Code` yet reaches `(D, D)` in self-play.
   * **Part I (`naiveCDECode_reduces_to_conPA`, `naiveCDECode_stalls_without_short_conPA`):**
     equal-budget `naiveCDECode k` reaches `(D, D)` with `eupodCode k` only if `𝗣𝗔` has short
     bounded consistency proofs, and stalls to `Part.some (.E, .E)` otherwise.
   * **Part II (`outcomeCDECode_open_problem_10`, `stratifiedCDECode_open_problem_10`):**
     unconditional resolution of Open Problem 10 on `Nat.Partrec.Code` via `𝗜𝚺₁ ⊂ 𝗣𝗔`: halts in
     `(C, C)` with `dupocCode k`, `(D, D)` with `eupodCode k`, `(C, C)` in self-play, and
     satisfies **universal unexploitability against every `opp : Nat.Partrec.Code`** (halting or
     non-halting).
   * **Part III (`staggeredOutcomeCDECode_open_problem_10`, `staggeredCDECode_open_problem_10`):**
     single-theory `𝗣𝗔` resolution on `Nat.Partrec.Code` under `PudlakConPA`, with universal
     unexploitability against every `opp : Nat.Partrec.Code`.
-/

namespace SOA.Agency.OpenSource.CDEBotPA

open Encodable Denumerable
open Nat.Partrec (Code)
open FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open SOA.Logic.BoundedLob (PolyBdd)
open SOA.Logic.ArithPA
open SOA.Agency.OpenSource.CDEBot
open SOA.Solomonoff.Tactic

/-! ### 1. Primitive Recursiveness of `bPair`, `bUnpair`, `bnumToks`, and `flipTok` -/

section ArithPrimitives

/-- Strict growth of `bPair` in its second argument: `2 * b ≤ bPair a b` for all `a, b : ℕ`. -/
theorem two_mul_le_bPair (a b : ℕ) : 2 * b ≤ bPair a b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [bPair]; simp only [h0, ↓reduceDIte]
      have hih := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega

/-- Whenever `0 < a`, the second component is strictly smaller than `bPair a b`. -/
theorem right_lt_bPair_of_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : b < bPair a b := by
  have h1 := le_bPair_left a b
  have h2 := two_mul_le_bPair a b
  omega

theorem bUnpair_snd_lt_of_fst_pos {z : ℕ} (h : 0 < (bUnpair z).1) : (bUnpair z).2 < z := by
  have := right_lt_bPair_of_pos h (bUnpair z).2
  rwa [bPair_bUnpair] at this

theorem bUnpair_fst_le (z : ℕ) : (bUnpair z).1 ≤ z := by
  have := le_bPair_left (bUnpair z).1 (bUnpair z).2
  rwa [bPair_bUnpair] at this

theorem bUnpair_snd_le (z : ℕ) : (bUnpair z).2 ≤ z := by
  have := le_bPair_right (bUnpair z).1 (bUnpair z).2
  rwa [bPair_bUnpair] at this

private def bPairSum (a b k : ℕ) : ℕ :=
  ((List.range k).map fun i => 4 ^ i * (2 * ((b / 2 ^ i) % 2) + ((a / 2 ^ i) % 2))).sum

private lemma bPairSum_succ (a b k : ℕ) :
    bPairSum a b (k + 1) = 4 * bPairSum (a / 2) (b / 2) k + 2 * (b % 2) + (a % 2) := by
  unfold bPairSum
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [pow_zero, Nat.div_one]
  have htail :
      (List.map
        ((fun i => 4 ^ i * (2 * (b / 2 ^ i % 2) + a / 2 ^ i % 2)) ∘ Nat.succ)
        (List.range k)).sum =
      4 * ((List.range k).map fun i =>
        4 ^ i * (2 * ((b / 2 / 2 ^ i) % 2) + ((a / 2 / 2 ^ i) % 2))).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
    ring
  rw [htail]
  omega

private lemma bPairSum_eq_bPair : ∀ (k a b : ℕ), a + b ≤ k → bPairSum a b k = bPair a b
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp [bPairSum]
  | k + 1, a, b, h => by
    rw [bPairSum_succ]
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [bPairSum_eq_bPair k 0 0 (by omega)]
      simp
    · rw [bPairSum_eq_bPair k (a / 2) (b / 2) (by omega)]
      symm
      rw [bPair]
      simp [h0]

/-- Bit-interleaving pairing `bPair : ℕ → ℕ → ℕ` is primitive recursive. -/
theorem primrec₂_bPair : Primrec₂ bPair := by
  have h : Primrec₂ (fun a b : ℕ => bPairSum a b (a + b)) := by
    unfold bPairSum
    primrec_tac
  exact h.of_eq fun a b => bPairSum_eq_bPair (a + b) a b le_rfl

/-- Bit-deinterleaving unpairing `bUnpair : ℕ → ℕ × ℕ` is primitive recursive. -/
theorem primrec_bUnpair : Primrec bUnpair := by
  let step (_ : Unit) (ih : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
    let z := ih.length
    some (if z = 0 then (0, 0)
      else
        let p := (ih[z / 4]?).getD (0, 0)
        (2 * p.1 + (z % 2), 2 * p.2 + ((z / 2) % 2)))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac
  have hrec : Primrec₂ (fun (_ : Unit) (z : ℕ) => bUnpair z) :=
    Primrec.nat_strong_rec (fun _ z => bUnpair z) hstep fun _ z => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      by_cases hz : z = 0
      · subst hz; simp
      · have hlt : z / 4 < z := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
        simp only [hz, ↓reduceIte, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
          Option.getD_some]
        conv_rhs => rw [bUnpair]
        simp [hz]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Pure `ℕ → List ℕ` Polish token generator for `bnum k`. -/
def bnumToks (k : ℕ) : List ℕ :=
  if k = 0 then [TOK_ZERO]
  else if k = 1 then [TOK_ONE]
  else
    let base := [TOK_MUL, TOK_ADD, TOK_ONE, TOK_ONE] ++ bnumToks (k / 2)
    if k % 2 = 0 then base else TOK_ADD :: (base ++ [TOK_ONE])
termination_by k
decreasing_by omega

theorem bnumToks_eq (k : ℕ) : bnumToks k = toksOfTerm (bnum k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [bnumToks]
      simp [bnum, bnumAux_zero, toksOfTerm]
    | 1 =>
      rw [bnumToks]
      simp [bnum, bnumAux_one, toksOfTerm]
    | m + 2 =>
      have ihq := ih ((m + 2) / 2) (by omega)
      rw [bnumToks]
      simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte, ihq]
      unfold bnum
      conv_rhs => rw [bnumAux]
      split_ifs <;> simp [toksOfTerm]

/-- Binary numeral token generation `bnumToks : ℕ → List ℕ` is primitive recursive. -/
theorem primrec_bnumToks : Primrec bnumToks := by
  let step (_ : Unit) (ih : List (List ℕ)) : Option (List ℕ) :=
    let k := ih.length
    some (if k = 0 then [TOK_ZERO]
      else if k = 1 then [TOK_ONE]
      else
        let base := [TOK_MUL, TOK_ADD, TOK_ONE, TOK_ONE] ++ (ih[k / 2]?).getD []
        if k % 2 = 0 then base else TOK_ADD :: (base ++ [TOK_ONE]))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac
  have hrec : Primrec₂ (fun (_ : Unit) (k : ℕ) => bnumToks k) :=
    Primrec.nat_strong_rec (fun _ k => bnumToks k) hstep fun _ k => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      by_cases h0 : k = 0
      · subst h0; rw [bnumToks]; simp
      · by_cases h1 : k = 1
        · subst h1; rw [bnumToks]; simp
        · have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by decide)
          simp only [h0, h1, ↓reduceIte, List.getElem?_map, List.getElem?_range hlt,
            Option.map_some, Option.getD_some]
          conv_rhs => rw [bnumToks]
          simp [h0, h1]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Negation token involution `flipTok : ℕ → ℕ` is primitive recursive. -/
theorem primrec_flipTok : Primrec flipTok := by
  have h : Primrec (fun t : ℕ =>
      if t = 7 then 8 else if t = 8 then 7
      else if t = 9 then 10 else if t = 10 then 9
      else if t = 11 then 12 else if t = 12 then 11
      else if t = 13 then 14 else if t = 14 then 13
      else if t = 15 then 16 else if t = 16 then 15
      else t) := by
    primrec_tac
  refine h.of_eq fun t => ?_
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

end ArithPrimitives

/-! ### 2. `Primcodable` DAG Proofs and Primitive-Recursive Proof Search on Token Lists -/

section DAGPrimrec

@[instance_reducible] private def listRetractPrimcodable {α β : Type} [Primcodable β]
    (pack : α → β) (unpack : β → α) (hk : ∀ a, unpack (pack a) = a)
    (hp : Primrec fun b : β => pack (unpack b)) : Primcodable α :=
  let e : Encodable α :=
    ⟨fun a => encode (pack a),
     fun n => (decode (α := β) n).map unpack,
     fun a => by simp [hk]⟩
  { __ := e,
    prim := by
      have h1 : Primrec fun n : ℕ => (decode (α := β) n).map (fun b => pack (unpack b)) :=
        Primrec.option_map Primrec.decode (hp.comp Primrec.snd).to₂
      have h2 : Primrec fun n : ℕ => encode ((decode (α := β) n).map (fun b => pack (unpack b))) :=
        Primrec.encode.comp h1
      refine (Primrec.nat_iff.mp h2).of_eq fun n => ?_
      change _ = encode (Option.map unpack (decode (α := β) n))
      cases decode (α := β) n <;> rfl }

private lemma listRetract_primrec_pack {α β : Type} [Primcodable β]
    (pack : α → β) (unpack : β → α) (hk : ∀ a, unpack (pack a) = a)
    (hp : Primrec fun b : β => pack (unpack b)) :
    @Primrec α β (listRetractPrimcodable pack unpack hk hp) _ pack := by
  let inst : Primcodable α := listRetractPrimcodable pack unpack hk hp
  exact (@Primrec.encode_iff α β inst _ pack).mp (@Primrec.encode α inst)

private lemma listRetract_primrec_unpack {α β : Type} [Primcodable β]
    (pack : α → β) (unpack : β → α) (hk : ∀ a, unpack (pack a) = a)
    (hp : Primrec fun b : β => pack (unpack b)) :
    @Primrec β α _ (listRetractPrimcodable pack unpack hk hp) unpack := by
  let inst : Primcodable α := listRetractPrimcodable pack unpack hk hp
  exact (@Primrec.encode_iff β α _ inst unpack).mp ((Primrec.encode (α := β)).comp hp)

-- `TermRec`
private def packTermRec (r : TermRec) : List ℕ := [r.tag, r.a1, r.a2, r.minBv, r.pos]
private def unpackTermRec (l : List ℕ) : TermRec :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0⟩
private lemma hpTermRec : Primrec fun l : List ℕ => packTermRec (unpackTermRec l) := by
  dsimp only [packTermRec, unpackTermRec]; primrec_tac
instance : Primcodable TermRec :=
  listRetractPrimcodable packTermRec unpackTermRec (fun r => by cases r; rfl) hpTermRec
private lemma primrec_packTermRec : Primrec packTermRec :=
  listRetract_primrec_pack packTermRec unpackTermRec _ hpTermRec
private lemma primrec_unpackTermRec : Primrec unpackTermRec :=
  listRetract_primrec_unpack packTermRec unpackTermRec _ hpTermRec
private lemma primrec_termRec_tag : Primrec TermRec.tag :=
  (show Primrec fun r : TermRec => (packTermRec r).getD 0 0 by primrec_tac [primrec_packTermRec]).of_eq fun _ => rfl
private lemma primrec_termRec_a1 : Primrec TermRec.a1 :=
  (show Primrec fun r : TermRec => (packTermRec r).getD 1 0 by primrec_tac [primrec_packTermRec]).of_eq fun _ => rfl
private lemma primrec_termRec_a2 : Primrec TermRec.a2 :=
  (show Primrec fun r : TermRec => (packTermRec r).getD 2 0 by primrec_tac [primrec_packTermRec]).of_eq fun _ => rfl
private lemma primrec_termRec_minBv : Primrec TermRec.minBv :=
  (show Primrec fun r : TermRec => (packTermRec r).getD 3 0 by primrec_tac [primrec_packTermRec]).of_eq fun _ => rfl
private lemma primrec_termRec_pos : Primrec TermRec.pos :=
  (show Primrec fun r : TermRec => (packTermRec r).getD 4 0 by primrec_tac [primrec_packTermRec]).of_eq fun _ => rfl

-- `FormRec`
private def packFormRec (r : FormRec) : List ℕ := [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]
private def unpackFormRec (l : List ℕ) : FormRec :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0⟩
private lemma hpFormRec : Primrec fun l : List ℕ => packFormRec (unpackFormRec l) := by
  dsimp only [packFormRec, unpackFormRec]; primrec_tac
instance : Primcodable FormRec :=
  listRetractPrimcodable packFormRec unpackFormRec (fun r => by cases r; rfl) hpFormRec
private lemma primrec_packFormRec : Primrec packFormRec :=
  listRetract_primrec_pack packFormRec unpackFormRec _ hpFormRec
private lemma primrec_unpackFormRec : Primrec unpackFormRec :=
  listRetract_primrec_unpack packFormRec unpackFormRec _ hpFormRec
private lemma primrec_formRec_tag : Primrec FormRec.tag :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 0 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_a1 : Primrec FormRec.a1 :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 1 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_a2 : Primrec FormRec.a2 :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 2 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_bv : Primrec FormRec.bv :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 3 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_neg : Primrec FormRec.neg :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 4 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_sr : Primrec FormRec.sr :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 5 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl
private lemma primrec_formRec_pr : Primrec FormRec.pr :=
  (show Primrec fun r : FormRec => (packFormRec r).getD 6 0 by primrec_tac [primrec_packFormRec]).of_eq fun _ => rfl

-- `RwRec`
private def packRwRec (r : RwRec) : List ℕ :=
  [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]
private def unpackRwRec (l : List ℕ) : RwRec :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0, l.getD 7 0⟩
private lemma hpRwRec : Primrec fun l : List ℕ => packRwRec (unpackRwRec l) := by
  dsimp only [packRwRec, unpackRwRec]; primrec_tac
instance : Primcodable RwRec :=
  listRetractPrimcodable packRwRec unpackRwRec (fun r => by cases r; rfl) hpRwRec
private lemma primrec_packRwRec : Primrec packRwRec :=
  listRetract_primrec_pack packRwRec unpackRwRec _ hpRwRec
private lemma primrec_unpackRwRec : Primrec unpackRwRec :=
  listRetract_primrec_unpack packRwRec unpackRwRec _ hpRwRec
private lemma primrec_rwRec_isForm : Primrec RwRec.isForm :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 0 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_kind : Primrec RwRec.kind :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 1 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_tIdx : Primrec RwRec.tIdx :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 2 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_depth : Primrec RwRec.depth :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 3 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_src : Primrec RwRec.src :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 4 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_dst : Primrec RwRec.dst :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 5 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_c1 : Primrec RwRec.c1 :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 6 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl
private lemma primrec_rwRec_c2 : Primrec RwRec.c2 :=
  (show Primrec fun r : RwRec => (packRwRec r).getD 7 0 by primrec_tac [primrec_packRwRec]).of_eq fun _ => rfl

-- `StepRec`
private def packStepRec (r : StepRec) : List ℕ := [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]
private def unpackStepRec (l : List ℕ) : StepRec :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0⟩
private lemma hpStepRec : Primrec fun l : List ℕ => packStepRec (unpackStepRec l) := by
  dsimp only [packStepRec, unpackStepRec]; primrec_tac
instance : Primcodable StepRec :=
  listRetractPrimcodable packStepRec unpackStepRec (fun r => by cases r; rfl) hpStepRec
private lemma primrec_packStepRec : Primrec packStepRec :=
  listRetract_primrec_pack packStepRec unpackStepRec _ hpStepRec
private lemma primrec_unpackStepRec : Primrec unpackStepRec :=
  listRetract_primrec_unpack packStepRec unpackStepRec _ hpStepRec
private lemma primrec_stepRec_form : Primrec StepRec.form :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 0 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl
private lemma primrec_stepRec_rule : Primrec StepRec.rule :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 1 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl
private lemma primrec_stepRec_a1 : Primrec StepRec.a1 :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 2 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl
private lemma primrec_stepRec_a2 : Primrec StepRec.a2 :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 3 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl
private lemma primrec_stepRec_a3 : Primrec StepRec.a3 :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 4 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl
private lemma primrec_stepRec_a4 : Primrec StepRec.a4 :=
  (show Primrec fun r : StepRec => (packStepRec r).getD 5 0 by primrec_tac [primrec_packStepRec]).of_eq fun _ => rfl

-- `ParseRec`
private def packParseRec (r : ParseRec) : List ℕ := [r.tok, r.endPos, r.node, r.isForm]
private def unpackParseRec (l : List ℕ) : ParseRec :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0⟩
private lemma hpParseRec : Primrec fun l : List ℕ => packParseRec (unpackParseRec l) := by
  dsimp only [packParseRec, unpackParseRec]; primrec_tac
instance : Primcodable ParseRec :=
  listRetractPrimcodable packParseRec unpackParseRec (fun r => by cases r; rfl) hpParseRec
private lemma primrec_packParseRec : Primrec packParseRec :=
  listRetract_primrec_pack packParseRec unpackParseRec _ hpParseRec
private lemma primrec_unpackParseRec : Primrec unpackParseRec :=
  listRetract_primrec_unpack packParseRec unpackParseRec _ hpParseRec
private lemma primrec_parseRec_tok : Primrec ParseRec.tok :=
  (show Primrec fun r : ParseRec => (packParseRec r).getD 0 0 by primrec_tac [primrec_packParseRec]).of_eq fun _ => rfl
private lemma primrec_parseRec_endPos : Primrec ParseRec.endPos :=
  (show Primrec fun r : ParseRec => (packParseRec r).getD 1 0 by primrec_tac [primrec_packParseRec]).of_eq fun _ => rfl
private lemma primrec_parseRec_node : Primrec ParseRec.node :=
  (show Primrec fun r : ParseRec => (packParseRec r).getD 2 0 by primrec_tac [primrec_packParseRec]).of_eq fun _ => rfl
private lemma primrec_parseRec_isForm : Primrec ParseRec.isForm :=
  (show Primrec fun r : ParseRec => (packParseRec r).getD 3 0 by primrec_tac [primrec_packParseRec]).of_eq fun _ => rfl

-- `PADAGProof` (packed via `List ℕ` of 6 encoded components so `whnf` stays completely flat)
private def packPADAG (P : PADAGProof) : List ℕ :=
  [encode P.terms, encode P.forms, encode P.rws, encode P.steps, encode P.parse, P.conclP]
private def unpackPADAG (l : List ℕ) : PADAGProof :=
  ⟨(decode (l.getD 0 0)).getD [],
   (decode (l.getD 1 0)).getD [],
   (decode (l.getD 2 0)).getD [],
   (decode (l.getD 3 0)).getD [],
   (decode (l.getD 4 0)).getD [],
   l.getD 5 0⟩
private lemma hpPADAG : Primrec fun l : List ℕ => packPADAG (unpackPADAG l) := by
  dsimp only [packPADAG, unpackPADAG]; primrec_tac
instance : Primcodable PADAGProof :=
  listRetractPrimcodable packPADAG unpackPADAG (fun P => by cases P; simp [packPADAG, unpackPADAG])
    hpPADAG
private lemma primrec_packPADAG : Primrec packPADAG :=
  listRetract_primrec_pack packPADAG unpackPADAG _ hpPADAG
private lemma primrec_unpackPADAG : Primrec unpackPADAG :=
  listRetract_primrec_unpack packPADAG unpackPADAG _ hpPADAG
private lemma primrec_paDAG_terms : Primrec PADAGProof.terms :=
  (show Primrec fun P : PADAGProof => (decode ((packPADAG P).getD 0 0)).getD [] by
    primrec_tac [primrec_packPADAG]).of_eq fun P => by simp [packPADAG]
private lemma primrec_paDAG_forms : Primrec PADAGProof.forms :=
  (show Primrec fun P : PADAGProof => (decode ((packPADAG P).getD 1 0)).getD [] by
    primrec_tac [primrec_packPADAG]).of_eq fun P => by simp [packPADAG]
private lemma primrec_paDAG_rws : Primrec PADAGProof.rws :=
  (show Primrec fun P : PADAGProof => (decode ((packPADAG P).getD 2 0)).getD [] by
    primrec_tac [primrec_packPADAG]).of_eq fun P => by simp [packPADAG]
private lemma primrec_paDAG_steps : Primrec PADAGProof.steps :=
  (show Primrec fun P : PADAGProof => (decode ((packPADAG P).getD 3 0)).getD [] by
    primrec_tac [primrec_packPADAG]).of_eq fun P => by simp [packPADAG]
private lemma primrec_paDAG_parse : Primrec PADAGProof.parse :=
  (show Primrec fun P : PADAGProof => (decode ((packPADAG P).getD 4 0)).getD [] by
    primrec_tac [primrec_packPADAG]).of_eq fun P => by simp [packPADAG]
private lemma primrec_paDAG_conclP : Primrec PADAGProof.conclP :=
  (show Primrec fun P : PADAGProof => (packPADAG P).getD 5 0 by
    primrec_tac [primrec_packPADAG]).of_eq fun _ => rfl

private lemma primrec_termRec_cost : Primrec TermRec.cost := by
  have h : Primrec (fun r : TermRec => 1 + if r.tag = 2 ∨ r.tag = 3 then r.a1 else 0) := by
    primrec_tac [primrec_termRec_tag, primrec_termRec_a1]
  refine h.of_eq fun r => ?_
  unfold TermRec.cost
  rcases r.tag with _ | _ | _ | _ | _ <;> simp

/-- DAG proof length `dagProofLen : PADAGProof → ℕ` is primitive recursive. -/
theorem primrec_dagProofLen : Primrec dagProofLen := by
  unfold dagProofLen
  primrec_tac [primrec_termRec_cost, primrec_paDAG_terms, primrec_paDAG_forms,
    primrec_paDAG_rws, primrec_paDAG_steps, primrec_paDAG_parse]

private lemma primrec₂_termRecOk : Primrec₂ termRecOk := by
  have h : Primrec₂ (fun (terms : List TermRec) (i : ℕ) =>
      (terms[i]?).elim false fun r =>
        if r.tag = 0 ∨ r.tag = 1 then
          r.a1 == 0 && r.a2 == 0 && r.minBv == 0 && r.pos == 1
        else if r.tag = 2 then
          r.a2 == 0 && r.minBv == r.a1 + 1 && r.pos == (if r.a1 == 0 then 0 else 1)
        else if r.tag = 3 then
          r.a2 == 0 && r.minBv == 0 && r.pos == 1
        else if r.tag = 4 ∨ r.tag = 5 then
          decide (r.a1 < i) && decide (r.a2 < i) &&
          (terms[r.a1]?).elim false fun tl =>
            (terms[r.a2]?).elim false fun tr =>
              r.minBv == max tl.minBv tr.minBv && r.pos == min tl.pos tr.pos
        else false) := by
    primrec_tac [primrec_termRec_tag, primrec_termRec_a1, primrec_termRec_a2,
      primrec_termRec_minBv, primrec_termRec_pos]
  refine h.of_eq fun terms i => ?_
  unfold termRecOk
  cases terms[i]? with
  | none => rfl
  | some r =>
    dsimp only [Option.elim]
    rcases r.tag with _ | _ | _ | _ | _ | _ | _ <;> simp
    all_goals (cases terms[r.a1]? <;> cases terms[r.a2]? <;> rfl)

private lemma primrec_isBallBody :
    Primrec (fun x : List TermRec × List FormRec × ℕ => isBallBody x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : List TermRec × List FormRec × ℕ =>
      let terms := x.1
      let forms := x.2.1
      let body := x.2.2
      (forms[body]?).elim false fun fb =>
        fb.tag == 7 &&
        (forms[fb.a1]?).elim false fun fl =>
          (forms[fb.a2]?).elim false fun fr =>
            fl.tag == 5 && fr.sr == 0 && fr.pr == 0 &&
            (terms[fl.a1]?).elim false fun t0 =>
              (terms[fl.a2]?).elim false fun t1 =>
                t0.tag == 2 && t0.a1 == 0 && t1.pos == 1) := by
    primrec_tac [primrec_termRec_tag, primrec_termRec_a1, primrec_termRec_pos,
      primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2, primrec_formRec_sr,
      primrec_formRec_pr]
  refine h.of_eq fun ⟨terms, forms, body⟩ => ?_
  dsimp only
  unfold isBallBody
  cases forms[body]? with
  | none => rfl
  | some fb =>
    dsimp only [Option.elim]
    cases forms[fb.a1]? with
    | none => rfl
    | some fl =>
      cases forms[fb.a2]? with
      | none => rfl
      | some fr =>
        dsimp only [Option.elim]
        cases terms[fl.a1]? <;> cases terms[fl.a2]? <;> rfl

private lemma primrec_isBexBody :
    Primrec (fun x : List TermRec × List FormRec × ℕ => isBexBody x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : List TermRec × List FormRec × ℕ =>
      let terms := x.1
      let forms := x.2.1
      let body := x.2.2
      (forms[body]?).elim false fun fb =>
        fb.tag == 6 &&
        (forms[fb.a1]?).elim false fun fl =>
          (forms[fb.a2]?).elim false fun fr =>
            fl.tag == 4 && fr.sr == 0 && fr.pr == 0 &&
            (terms[fl.a1]?).elim false fun t0 =>
              (terms[fl.a2]?).elim false fun t1 =>
                t0.tag == 2 && t0.a1 == 0 && t1.pos == 1) := by
    primrec_tac [primrec_termRec_tag, primrec_termRec_a1, primrec_termRec_pos,
      primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2, primrec_formRec_sr,
      primrec_formRec_pr]
  refine h.of_eq fun ⟨terms, forms, body⟩ => ?_
  dsimp only
  unfold isBexBody
  cases forms[body]? with
  | none => rfl
  | some fb =>
    dsimp only [Option.elim]
    cases forms[fb.a1]? with
    | none => rfl
    | some fl =>
      cases forms[fb.a2]? with
      | none => rfl
      | some fr =>
        dsimp only [Option.elim]
        cases terms[fl.a1]? <;> cases terms[fl.a2]? <;> rfl

private lemma primrec_formStructOk :
    Primrec (fun x : List TermRec × List FormRec × ℕ => formStructOk x.1 x.2.1 x.2.2) := by
  have h : Primrec (fun x : List TermRec × List FormRec × ℕ =>
      let terms := x.1
      let forms := x.2.1
      let i := x.2.2
      (forms[i]?).elim false fun r =>
        decide (r.bv ≤ forms.length) && decide (r.neg < forms.length) &&
        if r.tag = 0 ∨ r.tag = 1 then
          r.a1 == 0 && r.a2 == 0 && r.sr == 0 && r.pr == 0
        else if r.tag = 2 ∨ r.tag = 3 ∨ r.tag = 4 ∨ r.tag = 5 then
          decide (r.a1 < terms.length) && decide (r.a2 < terms.length) &&
          r.sr == 0 && r.pr == 0 &&
          (terms[r.a1]?).elim false fun tl =>
            (terms[r.a2]?).elim false fun tr =>
              decide (tl.minBv ≤ r.bv) && decide (tr.minBv ≤ r.bv)
        else if r.tag = 6 ∨ r.tag = 7 then
          decide (r.a1 < i) && decide (r.a2 < i) &&
          (forms[r.a1]?).elim false fun fl =>
            (forms[r.a2]?).elim false fun fr =>
              fl.bv == r.bv && fr.bv == r.bv &&
              r.sr == max fl.sr fr.sr && r.pr == max fl.pr fr.pr
        else if r.tag = 8 then
          decide (r.a1 < i) && r.a2 == 0 &&
          (forms[r.a1]?).elim false fun fb =>
            fb.bv == r.bv + 1 &&
            if isBallBody terms forms r.a1 then r.sr == 0 && r.pr == 0
            else r.pr == max 1 fb.pr && r.sr == max 1 fb.pr + 1
        else if r.tag = 9 then
          decide (r.a1 < i) && r.a2 == 0 &&
          (forms[r.a1]?).elim false fun fb =>
            fb.bv == r.bv + 1 &&
            if isBexBody terms forms r.a1 then r.sr == 0 && r.pr == 0
            else r.sr == max 1 fb.sr && r.pr == max 1 fb.sr + 1
        else false) := by
    primrec_tac [primrec_termRec_minBv, primrec_formRec_tag, primrec_formRec_a1,
      primrec_formRec_a2, primrec_formRec_bv, primrec_formRec_neg, primrec_formRec_sr,
      primrec_formRec_pr, primrec_isBallBody, primrec_isBexBody]
  refine h.of_eq fun ⟨terms, forms, i⟩ => ?_
  dsimp only
  unfold formStructOk
  cases forms[i]? with
  | none => rfl
  | some r =>
    dsimp only [Option.elim]
    rcases r.tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
    · cases terms[r.a1]? <;> cases terms[r.a2]? <;> rfl
    · cases terms[r.a1]? <;> cases terms[r.a2]? <;> rfl
    · cases terms[r.a1]? <;> cases terms[r.a2]? <;> rfl
    · cases terms[r.a1]? <;> cases terms[r.a2]? <;> rfl
    · cases forms[r.a1]? <;> cases forms[r.a2]? <;> rfl
    · cases forms[r.a1]? <;> cases forms[r.a2]? <;> rfl
    · cases forms[r.a1]? <;> rfl
    · cases forms[r.a1]? <;> rfl

private lemma primrec₂_formNegOk : Primrec₂ formNegOk := by
  have h : Primrec₂ (fun (forms : List FormRec) (i : ℕ) =>
      (forms[i]?).elim false fun r =>
        (forms[r.neg]?).elim false fun rn =>
          rn.neg == i && rn.bv == r.bv && rn.sr == r.pr && rn.pr == r.sr &&
          if r.tag = 0 then rn.tag == 1
          else if r.tag = 1 then rn.tag == 0
          else if r.tag = 2 then rn.tag == 3 && rn.a1 == r.a1 && rn.a2 == r.a2
          else if r.tag = 3 then rn.tag == 2 && rn.a1 == r.a1 && rn.a2 == r.a2
          else if r.tag = 4 then rn.tag == 5 && rn.a1 == r.a1 && rn.a2 == r.a2
          else if r.tag = 5 then rn.tag == 4 && rn.a1 == r.a1 && rn.a2 == r.a2
          else if r.tag = 6 then
            rn.tag == 7 &&
            (forms[r.a1]?).elim false fun fl =>
              (forms[r.a2]?).elim false fun fr => rn.a1 == fl.neg && rn.a2 == fr.neg
          else if r.tag = 7 then
            rn.tag == 6 &&
            (forms[r.a1]?).elim false fun fl =>
              (forms[r.a2]?).elim false fun fr => rn.a1 == fl.neg && rn.a2 == fr.neg
          else if r.tag = 8 then
            rn.tag == 9 &&
            (forms[r.a1]?).elim false fun fb => rn.a1 == fb.neg
          else if r.tag = 9 then
            rn.tag == 8 &&
            (forms[r.a1]?).elim false fun fb => rn.a1 == fb.neg
          else false) := by
    primrec_tac [primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2,
      primrec_formRec_bv, primrec_formRec_neg, primrec_formRec_sr, primrec_formRec_pr]
  refine h.of_eq fun forms i => ?_
  unfold formNegOk
  cases forms[i]? with
  | none => rfl
  | some r =>
    dsimp only [Option.elim]
    cases forms[r.neg]? with
    | none => rfl
    | some rn =>
      dsimp only [Option.elim]
      rcases r.tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
      · cases forms[r.a1]? <;> cases forms[r.a2]? <;> rfl
      · cases forms[r.a1]? <;> cases forms[r.a2]? <;> rfl
      · cases forms[r.a1]? <;> rfl
      · cases forms[r.a1]? <;> rfl

private def rwRecOkTerm (terms : List TermRec) (rws : List RwRec) (e : ℕ) (r : RwRec) : Bool :=
  decide (r.src < terms.length) && decide (r.dst < terms.length) &&
  match terms[r.src]? with
  | none => false
  | some ts =>
    match terms[r.dst]? with
    | none => false
    | some td =>
      if ts.tag = 0 ∨ ts.tag = 1 then
        r.c1 == 0 && r.c2 == 0 && td.tag == ts.tag
      else if ts.tag = 2 then
        r.c1 == 0 && r.c2 == 0 &&
        if r.kind = 0 then
          if ts.a1 < r.depth then td.tag == 2 && td.a1 == ts.a1
          else if ts.a1 == r.depth then r.dst == r.tIdx
          else td.tag == 2 && td.a1 + 1 == ts.a1
        else if r.kind = 1 then
          if ts.a1 == r.depth then
            td.tag == 4 &&
            match terms[td.a1]? with
            | none => false
            | some tl =>
              match terms[td.a2]? with
              | none => false
              | some tr => tl.tag == 2 && tl.a1 == r.depth && tr.tag == 1
          else td.tag == 2 && td.a1 == ts.a1
        else decide (ts.a1 < r.depth) && td.tag == 2 && td.a1 == ts.a1
      else if ts.tag = 3 then
        r.c1 == 0 && r.c2 == 0 &&
        if r.kind = 2 then
          if ts.a1 == 0 then td.tag == 2 && td.a1 == r.depth
          else td.tag == 3 && td.a1 + 1 == ts.a1
        else td.tag == 3 && td.a1 == ts.a1
      else if ts.tag = 4 ∨ ts.tag = 5 then
        td.tag == ts.tag && decide (r.c1 < e) && decide (r.c2 < e) &&
        match rws[r.c1]? with
        | none => false
        | some rc1 =>
          match rws[r.c2]? with
          | none => false
          | some rc2 =>
            rc1.isForm == 0 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == ts.a1 && rc1.dst == td.a1 &&
            rc2.isForm == 0 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == ts.a2 && rc2.dst == td.a2
      else false

private lemma primrec_rwRecOkTerm :
    Primrec (fun x : List TermRec × List RwRec × ℕ × RwRec =>
      rwRecOkTerm x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold rwRecOkTerm
  primrec_tac [primrec_termRec_tag, primrec_termRec_a1, primrec_termRec_a2,
    primrec_rwRec_isForm, primrec_rwRec_kind, primrec_rwRec_tIdx, primrec_rwRec_depth,
    primrec_rwRec_src, primrec_rwRec_dst, primrec_rwRec_c1, primrec_rwRec_c2]

private def rwRecOkForm (forms : List FormRec) (rws : List RwRec) (e : ℕ) (r : RwRec) : Bool :=
  decide (r.src < forms.length) && decide (r.dst < forms.length) &&
  match forms[r.src]? with
  | none => false
  | some fs =>
    match forms[r.dst]? with
    | none => false
    | some fd =>
      (if r.kind = 0 then fs.bv == r.depth + 1 && fd.bv == r.depth
       else if r.kind = 1 then fs.bv == r.depth + 1 && fd.bv == r.depth + 1
       else fs.bv == r.depth && fd.bv == r.depth + 1) &&
      fd.tag == fs.tag &&
      if fs.tag = 0 ∨ fs.tag = 1 then
        r.c1 == 0 && r.c2 == 0
      else if fs.tag = 2 ∨ fs.tag = 3 ∨ fs.tag = 4 ∨ fs.tag = 5 then
        decide (r.c1 < e) && decide (r.c2 < e) &&
        match rws[r.c1]? with
        | none => false
        | some rc1 =>
          match rws[r.c2]? with
          | none => false
          | some rc2 =>
            rc1.isForm == 0 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == fs.a1 && rc1.dst == fd.a1 &&
            rc2.isForm == 0 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == fs.a2 && rc2.dst == fd.a2
      else if fs.tag = 6 ∨ fs.tag = 7 then
        decide (r.c1 < e) && decide (r.c2 < e) &&
        match rws[r.c1]? with
        | none => false
        | some rc1 =>
          match rws[r.c2]? with
          | none => false
          | some rc2 =>
            rc1.isForm == 1 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == fs.a1 && rc1.dst == fd.a1 &&
            rc2.isForm == 1 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == fs.a2 && rc2.dst == fd.a2
      else if fs.tag = 8 ∨ fs.tag = 9 then
        decide (r.c1 < e) && r.c2 == 0 &&
        match rws[r.c1]? with
        | none => false
        | some rc1 =>
          rc1.isForm == 1 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
          rc1.depth == r.depth + 1 && rc1.src == fs.a1 && rc1.dst == fd.a1
      else false

private lemma primrec_rwRecOkForm :
    Primrec (fun x : List FormRec × List RwRec × ℕ × RwRec =>
      rwRecOkForm x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold rwRecOkForm
  primrec_tac [primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2, primrec_formRec_bv,
    primrec_rwRec_isForm, primrec_rwRec_kind, primrec_rwRec_tIdx, primrec_rwRec_depth,
    primrec_rwRec_src, primrec_rwRec_dst, primrec_rwRec_c1, primrec_rwRec_c2]

private lemma primrec_rwRecOk :
    Primrec (fun x : List TermRec × List FormRec × List RwRec × ℕ =>
      rwRecOk x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h : Primrec (fun x : List TermRec × List FormRec × List RwRec × ℕ =>
      let terms := x.1
      let forms := x.2.1
      let rws := x.2.2.1
      let e := x.2.2.2
      (rws[e]?).elim false fun r =>
        decide (r.kind < 4) && decide (r.depth ≤ forms.length) &&
        (if r.kind = 0 then
           decide (r.tIdx < terms.length) &&
           (terms[r.tIdx]?).elim false fun tt => tt.minBv == 0
         else r.tIdx == 0) &&
        if r.isForm = 0 then rwRecOkTerm terms rws e r
        else if r.isForm = 1 then rwRecOkForm forms rws e r
        else false) := by
    primrec_tac [primrec_termRec_minBv, primrec_rwRec_isForm, primrec_rwRec_kind,
      primrec_rwRec_tIdx, primrec_rwRec_depth, primrec_rwRecOkTerm, primrec_rwRecOkForm]
  refine h.of_eq fun ⟨terms, forms, rws, e⟩ => ?_
  dsimp only
  unfold rwRecOk
  cases rws[e]? with
  | none => rfl
  | some r =>
    rcases r with ⟨isForm, kind, tIdx, depth, src, dst, c1, c2⟩
    dsimp only [Option.elim]
    congr 1
    · congr 1
      rcases kind with _ | _ <;> cases terms[tIdx]? <;> rfl
    · rcases isForm with _ | _ | _
      · simp only [↓reduceIte, rwRecOkTerm]
        congr 1
        cases terms[src]? with
        | none => rfl
        | some ts =>
          cases terms[dst]? with
          | none => rfl
          | some td =>
            dsimp only
            rcases ts with ⟨tsTag, tsA1, tsA2, tsBv, tsPos⟩
            rcases tsTag with _ | _ | _ | _ | _ | _ | _ <;> simp
            · rcases kind with _ | _ | _ <;> simp
              split_ifs
              · cases terms[td.a1]? <;> cases terms[td.a2]? <;> rfl
              · rfl
            · rcases kind with _ | _ | _ | _ <;> rfl
            · cases rws[c1]? <;> cases rws[c2]? <;> rfl
            · cases rws[c1]? <;> cases rws[c2]? <;> rfl
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, rwRecOkForm]
        congr 1
        cases forms[src]? with
        | none => rfl
        | some fs =>
          cases forms[dst]? with
          | none => rfl
          | some fd =>
            dsimp only
            rcases fs with ⟨fsTag, fsA1, fsA2, fsBv, fsNeg, fsSr, fsPr⟩
            rcases kind with _ | _ | _ <;>
              rcases fsTag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
            all_goals
              (cases rws[c1]? with
               | none => rfl
               | some _ => first | rfl | (cases rws[c2]? <;> rfl))
      · simp

private def parseRecOkTerm (terms : List TermRec) (parse : List ParseRec) (j : ℕ) (r : ParseRec) :
    Bool :=
  decide (r.node < terms.length) &&
  match terms[r.node]? with
  | none => false
  | some tn =>
    if r.tok = 1 then r.endPos == j + 1 && tn.tag == 0
    else if r.tok = 2 then r.endPos == j + 1 && tn.tag == 1
    else if r.tok = 5 then r.endPos == j + 1 && tn.tag == 2 && tn.a1 == 0
    else if r.tok = 6 then
      decide (j + 1 < parse.length) &&
      match parse[j + 1]? with
      | none => false
      | some p1 =>
        p1.isForm == 0 && r.endPos == p1.endPos && tn.tag == 2 &&
        match terms[p1.node]? with
        | none => false
        | some tn1 => tn1.tag == 2 && tn.a1 == tn1.a1 + 1
    else if r.tok = 3 ∨ r.tok = 4 then
      decide (j + 1 < parse.length) &&
      match parse[j + 1]? with
      | none => false
      | some p1 =>
        p1.isForm == 0 && decide (p1.endPos < parse.length) &&
        match parse[p1.endPos]? with
        | none => false
        | some p2 =>
          p2.isForm == 0 && r.endPos == p2.endPos &&
          tn.tag == r.tok + 1 && tn.a1 == p1.node && tn.a2 == p2.node
    else false

private lemma primrec_parseRecOkTerm :
    Primrec (fun x : List TermRec × List ParseRec × ℕ × ParseRec =>
      parseRecOkTerm x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold parseRecOkTerm
  primrec_tac [primrec_termRec_tag, primrec_termRec_a1, primrec_termRec_a2,
    primrec_parseRec_tok, primrec_parseRec_endPos, primrec_parseRec_node, primrec_parseRec_isForm]

private def parseRecOkForm (forms : List FormRec) (parse : List ParseRec) (j : ℕ) (r : ParseRec) :
    Bool :=
  decide (r.node < forms.length) &&
  match forms[r.node]? with
  | none => false
  | some fn =>
    if r.tok = 7 then r.endPos == j + 1 && fn.tag == 0
    else if r.tok = 8 then r.endPos == j + 1 && fn.tag == 1
    else if r.tok = 9 ∨ r.tok = 10 ∨ r.tok = 11 ∨ r.tok = 12 then
      decide (j + 1 < parse.length) &&
      match parse[j + 1]? with
      | none => false
      | some p1 =>
        p1.isForm == 0 && decide (p1.endPos < parse.length) &&
        match parse[p1.endPos]? with
        | none => false
        | some p2 =>
          p2.isForm == 0 && r.endPos == p2.endPos &&
          fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
    else if r.tok = 13 ∨ r.tok = 14 then
      decide (j + 1 < parse.length) &&
      match parse[j + 1]? with
      | none => false
      | some p1 =>
        p1.isForm == 1 && decide (p1.endPos < parse.length) &&
        match parse[p1.endPos]? with
        | none => false
        | some p2 =>
          p2.isForm == 1 && r.endPos == p2.endPos &&
          fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
    else if r.tok = 15 ∨ r.tok = 16 then
      decide (j + 1 < parse.length) &&
      match parse[j + 1]? with
      | none => false
      | some p1 =>
        p1.isForm == 1 && r.endPos == p1.endPos &&
        fn.tag == r.tok - 7 && fn.a1 == p1.node
    else false

private lemma primrec_parseRecOkForm :
    Primrec (fun x : List FormRec × List ParseRec × ℕ × ParseRec =>
      parseRecOkForm x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold parseRecOkForm
  primrec_tac [primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2,
    primrec_parseRec_tok, primrec_parseRec_endPos, primrec_parseRec_node, primrec_parseRec_isForm]

private lemma primrec_parseRecOk :
    Primrec (fun x : List TermRec × List FormRec × List ParseRec × ℕ =>
      parseRecOk x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h : Primrec (fun x : List TermRec × List FormRec × List ParseRec × ℕ =>
      let terms := x.1
      let forms := x.2.1
      let parse := x.2.2.1
      let j := x.2.2.2
      (parse[j]?).elim false fun r =>
        decide (j < r.endPos) && decide (r.endPos ≤ parse.length) &&
        if r.isForm = 0 then parseRecOkTerm terms parse j r
        else if r.isForm = 1 then parseRecOkForm forms parse j r
        else false) := by
    primrec_tac [primrec_parseRec_endPos, primrec_parseRec_isForm, primrec_parseRecOkTerm,
      primrec_parseRecOkForm]
  refine h.of_eq fun ⟨terms, forms, parse, j⟩ => ?_
  dsimp only
  unfold parseRecOk
  cases parse[j]? with
  | none => rfl
  | some r =>
    rcases r with ⟨tok, endPos, node, isForm⟩
    dsimp only [Option.elim]
    congr 1
    rcases isForm with _ | _ | _
    · simp only [↓reduceIte, parseRecOkTerm]
      congr 1
      cases terms[node]? with
      | none => rfl
      | some tn =>
        dsimp only
        rcases tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases terms[p1.node]? <;> rfl
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, parseRecOkForm]
      congr 1
      cases forms[node]? with
      | none => rfl
      | some fn =>
        dsimp only
        rcases tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? with
          | none => rfl
          | some p1 => dsimp only; cases parse[p1.endPos]? <;> rfl
        · cases parse[j + 1]? <;> rfl
        · cases parse[j + 1]? <;> rfl
    · simp

private lemma primrec₂_parseSegTokens : Primrec₂ parseSegTokens := by
  unfold parseSegTokens
  primrec_tac [primrec_parseRec_tok, primrec_parseRec_endPos]

private lemma primrec₂_unwrapImp : Primrec₂ unwrapImp := by
  unfold unwrapImp
  primrec_tac [primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_a2, primrec_formRec_neg]

/-- Precomputed token lists of all 26 `𝗣𝗔⁻` axioms (`Primcodable` constant `List (List ℕ)`). -/
def paMinusAxiomToks : List (List ℕ) := paMinusAxioms.map toksOfForm

private def stepRuleLow (P : PADAGProof) (s : StepRec) (sf : FormRec) : Bool :=
  if s.rule = 0 then
    s.a1 == 0 && s.a2 == 0 && sf.tag == 0
  else if s.rule = 1 then
    s.a1 == 0 && s.a2 == 0 &&
    match unwrapImp P.forms s.form with
    | none => false
    | some pr0 =>
      match unwrapImp P.forms pr0.2 with
      | none => false
      | some pr1 => pr0.1 == pr1.2
  else if s.rule = 2 then
    s.a1 == 0 && s.a2 == 0 &&
    match unwrapImp P.forms s.form with
    | none => false
    | some lr =>
      match unwrapImp P.forms lr.1 with
      | none => false
      | some p1qr =>
        match unwrapImp P.forms lr.2 with
        | none => false
        | some pqpr =>
          match unwrapImp P.forms p1qr.2 with
          | none => false
          | some q1r1 =>
            match unwrapImp P.forms pqpr.1 with
            | none => false
            | some p2q2 =>
              match unwrapImp P.forms pqpr.2 with
              | none => false
              | some p3r2 =>
                p1qr.1 == p2q2.1 && p1qr.1 == p3r2.1 && q1r1.1 == p2q2.2 && q1r1.2 == p3r2.2
  else if s.rule = 3 then
    s.a1 == 0 && s.a2 == 0 &&
    match unwrapImp P.forms s.form with
    | none => false
    | some lr =>
      match unwrapImp P.forms lr.1 with
      | none => false
      | some npnq =>
        match unwrapImp P.forms lr.2 with
        | none => false
        | some qp =>
          match P.forms[qp.2]? with
          | none => false
          | some fp =>
            match P.forms[qp.1]? with
            | none => false
            | some fq => npnq.1 == fp.neg && npnq.2 == fq.neg
  else if s.rule = 4 then
    s.a2 == 0 && decide (s.a1 < P.rws.length) &&
    match unwrapImp P.forms s.form with
    | none => false
    | some lr =>
      match P.rws[s.a1]? with
      | none => false
      | some rw =>
        match P.forms[lr.1]? with
        | none => false
        | some fl =>
          fl.tag == 8 && rw.isForm == 1 && rw.kind == 0 &&
          rw.depth == 0 && rw.src == fl.a1 && rw.dst == lr.2
  else if s.rule = 5 then
    s.a1 == 0 && s.a2 == 0 &&
    match unwrapImp P.forms s.form with
    | none => false
    | some lr =>
      match P.forms[lr.1]? with
      | none => false
      | some fl =>
        match unwrapImp P.forms lr.2 with
        | none => false
        | some apaq =>
          fl.tag == 8 &&
          match unwrapImp P.forms fl.a1 with
          | none => false
          | some p1q1 =>
            match P.forms[apaq.1]? with
            | none => false
            | some fap =>
              match P.forms[apaq.2]? with
              | none => false
              | some faq =>
                fap.tag == 8 && faq.tag == 8 && fap.a1 == p1q1.1 && faq.a1 == p1q1.2
  else if s.rule = 6 then
    s.a2 == 0 && decide (s.a1 < P.rws.length) &&
    match unwrapImp P.forms s.form with
    | none => false
    | some lr =>
      match P.rws[s.a1]? with
      | none => false
      | some rw =>
        match P.forms[lr.2]? with
        | none => false
        | some fr =>
          fr.tag == 8 && rw.isForm == 1 && rw.kind == 3 &&
          rw.depth == 0 && rw.src == lr.1 && rw.dst == fr.a1
  else false

private lemma primrec_stepRuleLow :
    Primrec (fun x : PADAGProof × StepRec × FormRec => stepRuleLow x.1 x.2.1 x.2.2) := by
  unfold stepRuleLow
  primrec_tac [primrec_paDAG_forms, primrec_paDAG_rws, primrec₂_unwrapImp,
    primrec_stepRec_form, primrec_stepRec_rule, primrec_stepRec_a1, primrec_stepRec_a2,
    primrec_formRec_tag, primrec_formRec_a1, primrec_formRec_neg,
    primrec_rwRec_isForm, primrec_rwRec_kind, primrec_rwRec_depth, primrec_rwRec_src,
    primrec_rwRec_dst]

private def stepRuleHigh (restrictISigma1 : Bool) (P : PADAGProof) (i : ℕ) (s : StepRec)
    (sf : FormRec) : Bool :=
  if s.rule = 7 then
    decide (s.a1 < paMinusAxiomToks.length) && decide (s.a2 < P.parse.length) &&
    match paMinusAxiomToks[s.a1]? with
    | none => false
    | some axToks =>
      match P.parse[s.a2]? with
      | none => false
      | some pr =>
        pr.isForm == 1 && pr.node == s.form &&
        parseSegTokens P.parse s.a2 == axToks
  else if s.rule = 8 then
    decide (s.a1 < P.rws.length) && decide (s.a2 < P.rws.length) &&
    match unwrapImp P.forms s.form with
    | none => false
    | some p0r =>
      match P.rws[s.a1]? with
      | none => false
      | some rw0 =>
        match P.rws[s.a2]? with
        | none => false
        | some rwS =>
          match unwrapImp P.forms p0r.2 with
          | none => false
          | some sc =>
            match P.forms[sc.1]? with
            | none => false
            | some fsa =>
              match P.forms[sc.2]? with
              | none => false
              | some fca =>
                fsa.tag == 8 && fca.tag == 8 &&
                match unwrapImp P.forms fsa.a1 with
                | none => false
                | some p1s =>
                  match P.terms[rw0.tIdx]? with
                  | none => false
                  | some tz =>
                    match P.forms[fca.a1]? with
                    | none => false
                    | some fphi =>
                      p1s.1 == fca.a1 &&
                      rw0.isForm == 1 && rw0.kind == 0 && tz.tag == 0 &&
                      rw0.depth == 0 && rw0.src == p1s.1 && rw0.dst == p0r.1 &&
                      rwS.isForm == 1 && rwS.kind == 1 &&
                      rwS.depth == 0 && rwS.src == p1s.1 && rwS.dst == p1s.2 &&
                      (!restrictISigma1 || decide (fphi.sr ≤ 1))
  else if s.rule = 9 then
    decide (s.a1 < i) && decide (s.a2 < i) &&
    match P.steps[s.a1]? with
    | none => false
    | some s1 =>
      match P.steps[s.a2]? with
      | none => false
      | some s2 =>
        match unwrapImp P.forms s1.form with
        | none => false
        | some pq => pq.1 == s2.form && pq.2 == s.form
  else if s.rule = 10 then
    decide (s.a1 < i) && decide (s.a2 < P.rws.length) &&
    match P.steps[s.a1]? with
    | none => false
    | some s1 =>
      match P.rws[s.a2]? with
      | none => false
      | some rw =>
        sf.tag == 8 && rw.isForm == 1 && rw.kind == 2 &&
        rw.depth == 0 && rw.src == s1.form && rw.dst == sf.a1
  else if s.rule = 11 then
    decide (s.a1 < i) && decide (s.a2 < i) &&
    decide (s.a3 < P.parse.length) && decide (s.a4 < P.parse.length) &&
    decide (s.a3 + 1 < P.parse.length) &&
    match P.steps[s.a1]? with
    | none => false
    | some s1 =>
      match P.steps[s.a2]? with
      | none => false
      | some s2 =>
        match P.parse[s.a3]? with
        | none => false
        | some pImp =>
          match P.parse[s.a4]? with
          | none => false
          | some pAnt =>
            match P.parse[s.a3 + 1]? with
            | none => false
            | some pL =>
              pImp.isForm == 1 && pImp.node == s1.form && pImp.tok == TOK_OR &&
              pAnt.isForm == 1 && pAnt.node == s2.form &&
              decide (pL.endPos < P.parse.length) &&
              match P.parse[pL.endPos]? with
              | none => false
              | some pR =>
                pR.node == s.form &&
                parseSegTokens P.parse (s.a3 + 1) == (parseSegTokens P.parse s.a4).map flipTok
  else false

private lemma primrec_stepRuleHigh :
    Primrec (fun x : Bool × PADAGProof × ℕ × StepRec × FormRec =>
      stepRuleHigh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold stepRuleHigh
  primrec_tac [primrec_paDAG_terms, primrec_paDAG_forms, primrec_paDAG_rws,
    primrec_paDAG_steps, primrec_paDAG_parse, primrec₂_unwrapImp, primrec₂_parseSegTokens,
    primrec_flipTok, primrec_termRec_tag, primrec_formRec_tag, primrec_formRec_a1,
    primrec_formRec_sr, primrec_rwRec_isForm, primrec_rwRec_kind, primrec_rwRec_tIdx,
    primrec_rwRec_depth, primrec_rwRec_src, primrec_rwRec_dst, primrec_stepRec_form,
    primrec_stepRec_rule, primrec_stepRec_a1, primrec_stepRec_a2, primrec_stepRec_a3,
    primrec_stepRec_a4, primrec_parseRec_tok, primrec_parseRec_endPos, primrec_parseRec_node,
    primrec_parseRec_isForm]

/-- Pure `ℕ`-token-list proof step checker, eliminating `ArithmeticSentence` at runtime. -/
def stepRecOkOnToks (restrictISigma1 : Bool) (P : PADAGProof) (i : ℕ) : Bool :=
  match P.steps[i]? with
  | none => false
  | some s =>
    decide (s.form < P.forms.length) &&
    match P.forms[s.form]? with
    | none => false
    | some sf =>
      sf.bv == 0 && (s.rule == 11 || (s.a3 == 0 && s.a4 == 0)) &&
      if s.rule < 7 then stepRuleLow P s sf
      else stepRuleHigh restrictISigma1 P i s sf

theorem stepRecOkOnToks_eq (restrictISigma1 : Bool) (P : PADAGProof) (i : ℕ) :
    stepRecOkOnToks restrictISigma1 P i = stepRecOk restrictISigma1 P i := by
  unfold stepRecOkOnToks stepRecOk
  cases P.steps[i]? with
  | none => rfl
  | some s =>
    rcases s with ⟨form, rule, a1, a2, a3, a4⟩
    dsimp only
    congr 1
    cases P.forms[form]? with
    | none => rfl
    | some sf =>
      dsimp only
      congr 1
      match rule with
      | 0 => rfl
      | 1 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨p, rhs⟩
        · rfl
        · dsimp only
          rcases unwrapImp P.forms rhs with _ | ⟨_, p'⟩ <;> rfl
      | 2 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨lhs, rhs⟩
        · rfl
        · dsimp only
          rcases unwrapImp P.forms lhs with _ | ⟨p1, qr⟩
          · rfl
          · rcases unwrapImp P.forms rhs with _ | ⟨pq, pr⟩
            · rfl
            · dsimp only
              rcases unwrapImp P.forms qr with _ | ⟨q1, r1⟩
              · rfl
              · rcases unwrapImp P.forms pq with _ | ⟨p2, q2⟩
                · rfl
                · rcases unwrapImp P.forms pr with _ | ⟨p3, r2⟩ <;> rfl
      | 3 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨lhs, rhs⟩
        · rfl
        · dsimp only
          rcases unwrapImp P.forms lhs with _ | ⟨np, nq⟩
          · rfl
          · rcases unwrapImp P.forms rhs with _ | ⟨q, p⟩
            · rfl
            · dsimp only
              cases P.forms[p]? with
              | none => rfl
              | some _ => cases P.forms[q]? <;> rfl
      | 4 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨lhs, rhs⟩
        · rfl
        · cases P.rws[a1]? with
          | none => rfl
          | some _ => dsimp only; cases P.forms[lhs]? <;> rfl
      | 5 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨lhs, rhs⟩
        · rfl
        · dsimp only
          cases P.forms[lhs]? with
          | none => rfl
          | some fl =>
            rcases unwrapImp P.forms rhs with _ | ⟨ap, aq⟩
            · rfl
            · dsimp only
              rcases unwrapImp P.forms fl.a1 with _ | ⟨p1, q1⟩
              · rfl
              · cases P.forms[ap]? with
                | none => rfl
                | some _ => cases P.forms[aq]? <;> rfl
      | 6 =>
        unfold stepRuleLow
        rcases unwrapImp P.forms form with _ | ⟨lhs, rhs⟩
        · rfl
        · cases P.rws[a1]? with
          | none => rfl
          | some _ => dsimp only; cases P.forms[rhs]? <;> rfl
      | 7 =>
        unfold stepRuleHigh
        simp only [paMinusAxiomToks, List.length_map, List.getElem?_map]
        cases paMinusAxioms[a1]? with
        | none => rfl
        | some _ => cases P.parse[a2]? <;> rfl
      | 8 =>
        unfold stepRuleHigh
        rcases unwrapImp P.forms form with _ | ⟨phi0, rhs⟩
        · rfl
        · cases P.rws[a1]? with
          | none => rfl
          | some rw0 =>
            cases P.rws[a2]? with
            | none => rfl
            | some rwS =>
              dsimp only
              rcases unwrapImp P.forms rhs with _ | ⟨stepAll, conclAll⟩
              · rfl
              · dsimp only
                cases P.forms[stepAll]? with
                | none => rfl
                | some fsa =>
                  cases P.forms[conclAll]? with
                  | none => rfl
                  | some fca =>
                    dsimp only
                    rcases unwrapImp P.forms fsa.a1 with _ | ⟨phi1, phiS⟩
                    · rfl
                    · cases P.terms[rw0.tIdx]? with
                      | none => rfl
                      | some _ => cases P.forms[fca.a1]? <;> rfl
      | 9 =>
        unfold stepRuleHigh
        cases P.steps[a1]? with
        | none => rfl
        | some s1 =>
          cases P.steps[a2]? with
          | none => rfl
          | some s2 =>
            dsimp only
            rcases unwrapImp P.forms s1.form with _ | ⟨p, q⟩ <;> rfl
      | 10 =>
        unfold stepRuleHigh
        cases P.steps[a1]? with
        | none => rfl
        | some _ => cases P.rws[a2]? <;> rfl
      | 11 =>
        unfold stepRuleHigh
        cases P.steps[a1]? with
        | none => rfl
        | some _ =>
          cases P.steps[a2]? with
          | none => rfl
          | some _ =>
            cases P.parse[a3]? with
            | none => rfl
            | some _ =>
              cases P.parse[a4]? with
              | none => rfl
              | some _ =>
                cases P.parse[a3 + 1]? with
                | none => rfl
                | some pL => dsimp only; cases P.parse[pL.endPos]? <;> rfl
      | n + 12 =>
        unfold stepRuleHigh
        dsimp only
        simp only [show ¬ (n + 12 < 7) by omega, show n + 12 ≠ 7 by omega,
          show n + 12 ≠ 8 by omega, show n + 12 ≠ 9 by omega,
          show n + 12 ≠ 10 by omega, show n + 12 ≠ 11 by omega, ↓reduceIte]

private lemma primrec_stepRecOkOnToks :
    Primrec (fun x : Bool × PADAGProof × ℕ => stepRecOkOnToks x.1 x.2.1 x.2.2) := by
  unfold stepRecOkOnToks
  primrec_tac [primrec_paDAG_forms, primrec_paDAG_steps, primrec_stepRec_form,
    primrec_stepRec_rule, primrec_stepRec_a3, primrec_stepRec_a4, primrec_formRec_bv,
    primrec_stepRuleLow, primrec_stepRuleHigh]

/-- Pure token-list equivalent of `checkDAGCore`: verifies a `PADAGProof` directly against
`targetToks : List ℕ` without referencing `ArithmeticSentence`. -/
def checkDAGOnToks (restrictISigma1 : Bool) (P : PADAGProof) (targetToks : List ℕ) : Bool :=
  decide (0 < P.steps.length) &&
  decide (P.conclP < P.parse.length) &&
  (List.range P.terms.length).all (termRecOk P.terms) &&
  (List.range P.forms.length).all (formStructOk P.terms P.forms) &&
  (List.range P.forms.length).all (formNegOk P.forms) &&
  (!restrictISigma1 ||
    P.forms.all fun f => decide (f.sr ≤ ISIGMA1_RANK_BOUND) && decide (f.pr ≤ ISIGMA1_RANK_BOUND)) &&
  (List.range P.rws.length).all (rwRecOk P.terms P.forms P.rws) &&
  (List.range P.parse.length).all (parseRecOk P.terms P.forms P.parse) &&
  (List.range P.steps.length).all (stepRecOkOnToks restrictISigma1 P) &&
  match P.steps[P.steps.length - 1]? with
  | none => false
  | some sLast =>
    match P.parse[P.conclP]? with
    | none => false
    | some pRoot =>
      (match P.forms[sLast.form]? with
       | some sf => sf.tag == 1
       | none => false) ||
      (pRoot.isForm == 1 && pRoot.node == sLast.form &&
        parseSegTokens P.parse P.conclP == targetToks)

theorem checkDAGOnToks_eq (restrictISigma1 : Bool) (P : PADAGProof) (σ : ArithmeticSentence) :
    checkDAGOnToks restrictISigma1 P (toksOfForm σ) = checkDAGCore restrictISigma1 P σ := by
  unfold checkDAGOnToks checkDAGCore
  have hsteps :
      (List.range P.steps.length).all (stepRecOkOnToks restrictISigma1 P) =
      (List.range P.steps.length).all (stepRecOk restrictISigma1 P) :=
    congrArg (List.range P.steps.length).all (funext (stepRecOkOnToks_eq restrictISigma1 P))
  rw [hsteps]
  congr 1
  cases P.steps[P.steps.length - 1]? <;> cases P.parse[P.conclP]? <;> rfl

theorem primrec_checkDAGOnToks :
    Primrec (fun x : Bool × PADAGProof × List ℕ => checkDAGOnToks x.1 x.2.1 x.2.2) := by
  unfold checkDAGOnToks
  primrec_tac [primrec_paDAG_terms, primrec_paDAG_forms, primrec_paDAG_rws,
    primrec_paDAG_steps, primrec_paDAG_parse, primrec_paDAG_conclP,
    primrec₂_termRecOk, primrec_formStructOk, primrec₂_formNegOk, primrec_rwRecOk,
    primrec_parseRecOk, primrec_stepRecOkOnToks, primrec₂_parseSegTokens,
    primrec_formRec_tag, primrec_formRec_sr, primrec_formRec_pr, primrec_stepRec_form,
    primrec_parseRec_isForm, primrec_parseRec_node]

private lemma primrec₂_enumListsUpTo {α : Type} [Primcodable α] :
    Primrec₂ (@enumListsUpTo α) := by
  have h : Primrec₂ (fun (pool : List α) (n : ℕ) =>
      (List.range n).foldl
        (fun prev _ => ([] : List α) :: prev.flatMap fun xs => pool.map fun x => x :: xs)
        [[]]) := by
    primrec_tac
  refine h.of_eq fun pool n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, enumListsUpTo, ← ih]

private lemma primrec_enumTermRecs : Primrec enumTermRecs := by
  have h : Primrec (fun B : ℕ =>
      (List.range 6).flatMap fun tag =>
      (List.range (B + 1)).flatMap fun a1 =>
      (List.range (B + 1)).flatMap fun a2 =>
      (List.range (B + 2)).flatMap fun minBv =>
      (List.range 2).map fun pos =>
        unpackTermRec [tag, a1, a2, minBv, pos]) := by
    primrec_tac [primrec_unpackTermRec]
  exact h.of_eq fun _ => rfl

private lemma primrec_enumFormRecs : Primrec enumFormRecs := by
  have h : Primrec (fun B : ℕ =>
      (List.range 10).flatMap fun tag =>
      (List.range (B + 1)).flatMap fun a1 =>
      (List.range (B + 1)).flatMap fun a2 =>
      (List.range (B + 1)).flatMap fun bv =>
      (List.range (B + 1)).flatMap fun neg =>
      (List.range (B + 2)).flatMap fun sr =>
      (List.range (B + 2)).map fun pr =>
        unpackFormRec [tag, a1, a2, bv, neg, sr, pr]) := by
    primrec_tac [primrec_unpackFormRec]
  exact h.of_eq fun _ => rfl

private lemma primrec_enumRwRecs : Primrec enumRwRecs := by
  have h : Primrec (fun B : ℕ =>
      (List.range 2).flatMap fun isForm =>
      (List.range 4).flatMap fun kind =>
      (List.range (B + 1)).flatMap fun tIdx =>
      (List.range (B + 1)).flatMap fun depth =>
      (List.range (B + 1)).flatMap fun src =>
      (List.range (B + 1)).flatMap fun dst =>
      (List.range (B + 1)).flatMap fun c1 =>
      (List.range (B + 1)).map fun c2 =>
        unpackRwRec [isForm, kind, tIdx, depth, src, dst, c1, c2]) := by
    primrec_tac [primrec_unpackRwRec]
  exact h.of_eq fun _ => rfl

private lemma primrec_enumStepRecs : Primrec enumStepRecs := by
  have h : Primrec (fun B : ℕ =>
      let B' := max B 26
      (List.range (B + 1)).flatMap fun form =>
      (List.range 12).flatMap fun rule =>
      (List.range (B' + 1)).flatMap fun a1 =>
      (List.range (B + 1)).flatMap fun a2 =>
      (List.range (B + 1)).flatMap fun a3 =>
      (List.range (B + 1)).map fun a4 =>
        unpackStepRec [form, rule, a1, a2, a3, a4]) := by
    primrec_tac [primrec_unpackStepRec]
  exact h.of_eq fun _ => rfl

private lemma primrec_enumParseRecs : Primrec enumParseRecs := by
  have h : Primrec (fun B : ℕ =>
      (List.range 17).flatMap fun tok =>
      (List.range (B + 1)).flatMap fun endPos =>
      (List.range (B + 1)).flatMap fun node =>
      (List.range 2).map fun isForm =>
        unpackParseRec [tok, endPos, node, isForm]) := by
    primrec_tac [primrec_unpackParseRec]
  exact h.of_eq fun _ => rfl

/-- Bounded candidate proof enumeration `enumPADAG : ℕ → List PADAGProof` is primitive recursive. -/
theorem primrec_enumPADAG : Primrec enumPADAG := by
  have h : Primrec (fun k : ℕ =>
      if k = 0 then []
      else
        let raw :=
          (enumListsUpTo (enumTermRecs k) k).flatMap fun terms =>
          (enumListsUpTo (enumFormRecs k) k).flatMap fun forms =>
          (enumListsUpTo (enumRwRecs k) k).flatMap fun rws =>
          (enumListsUpTo (enumStepRecs k) k).flatMap fun steps =>
          (enumListsUpTo (enumParseRecs k) k).flatMap fun parse =>
          (List.range k).map fun conclP =>
            unpackPADAG [encode terms, encode forms, encode rws, encode steps, encode parse,
              conclP]
        raw.filter fun P => decide (dagProofLen P ≤ k)) := by
    primrec_tac [primrec₂_enumListsUpTo, primrec_enumTermRecs, primrec_enumFormRecs,
      primrec_enumRwRecs, primrec_enumStepRecs, primrec_enumParseRecs, primrec_unpackPADAG,
      primrec_dagProofLen]
  refine h.of_eq fun k => ?_
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, enumPADAG, unpackPADAG, List.getD_cons_zero,
      List.getD_cons_succ, encodek, Option.getD_some]

/-- Bounded proof search directly on a Polish token list `targetToks : List ℕ`
(`restrict = false` for `𝗣𝗔`, `restrict = true` for `𝗜𝚺₁`). -/
def proofSearchOnToks (restrict : Bool) (k : ℕ) (targetToks : List ℕ) : Bool :=
  (enumPADAG k).any fun P => checkDAGOnToks restrict P targetToks

theorem proofSearchOnToks_false (k : ℕ) (σ : ArithmeticSentence) :
    proofSearchOnToks false k (toksOfForm σ) = proofSearchPA k σ :=
  congrArg (enumPADAG k).any (funext fun P => checkDAGOnToks_eq false P σ)

theorem proofSearchOnToks_true (k : ℕ) (σ : ArithmeticSentence) :
    proofSearchOnToks true k (toksOfForm σ) = proofSearchISigma1 k σ :=
  congrArg (enumPADAG k).any (funext fun P => checkDAGOnToks_eq true P σ)

/-- Bounded proof search `proofSearchOnToks` is primitive recursive. -/
theorem primrec_proofSearchOnToks :
    Primrec (fun x : Bool × ℕ × List ℕ => proofSearchOnToks x.1 x.2.1 x.2.2) := by
  unfold proofSearchOnToks
  primrec_tac [primrec_enumPADAG, primrec_checkDAGOnToks]

end DAGPrimrec

/-! ### 3. Primitive Recursiveness of `Prog3` Coding, `decodeProg3`, and `runProg3` -/

section Prog3Primrec

theorem primrec_encodeAction3 : Primrec encodeAction3 := by
  have h : Primrec (fun a : Action3 => if a = .C then 0 else if a = .D then 1 else 2) := by
    primrec_tac
  exact h.of_eq fun a => by cases a <;> rfl

theorem primrec_decodeAction3 : Primrec decodeAction3 := by
  have h : Primrec (fun n : ℕ => if n = 0 then Action3.C else if n = 1 then .D else .E) := by
    primrec_tac
  exact h.of_eq fun n => by rcases n with _ | _ | _ <;> rfl

theorem primrec_encodeAgentRef : Primrec encodeAgentRef :=
  (Primrec.encode (α := AgentRef)).of_eq fun r => by cases r <;> rfl

theorem primrec_decodeAgentRef : Primrec decodeAgentRef :=
  (show Primrec fun n : ℕ => (decode (α := AgentRef) n).getD .self by primrec_tac).of_eq
    fun n => by rcases n with _ | _ | _ <;> rfl

private def pubHypToCode : HypTemplate → Code
  | .plays r₁ r₂ a =>
      .rfind' (ofNat Code (Nat.pair (encodeAgentRef r₁)
        (Nat.pair (encodeAgentRef r₂) (encodeAction3 a))))
  | .not h => .comp .zero (pubHypToCode h)
  | .and h₁ h₂ => .pair (pubHypToCode h₁) (pubHypToCode h₂)

private def pubHypOfCode (c : Code) : HypTemplate :=
  c.recOn default default default default
    (fun _ _ s t => .and s t)
    (fun _ _ _ t => .not t)
    (fun _ _ _ _ => default)
    (fun c _ => .plays (decodeAgentRef (encode c).unpair.1)
      (decodeAgentRef (encode c).unpair.2.unpair.1) (decodeAction3 (encode c).unpair.2.unpair.2))

private lemma pubHypOfCode_toCode (h : HypTemplate) : pubHypOfCode (pubHypToCode h) = h := by
  induction h <;> simp_all [pubHypOfCode, pubHypToCode]

private lemma decode_hypTemplate_eq_pub (n : ℕ) :
    decode (α := HypTemplate) n = some (pubHypOfCode (ofNat Code n)) := rfl

private lemma hyp_eq_pubHypOfCode (h : HypTemplate) :
    pubHypOfCode (ofNat Code (encode h)) = h :=
  Option.some.inj ((decode_hypTemplate_eq_pub (encode h)).symm.trans (encodek h))

private lemma decode_encode_pubHypToCode (h : HypTemplate) :
    (decode (α := HypTemplate) (encode (pubHypToCode h))).getD default = h := by
  rw [decode_hypTemplate_eq_pub, ofNat_encode, pubHypOfCode_toCode]; rfl

private def pubHypCodeNorm (c : Code) : Code :=
  let base := pubHypToCode default
  c.recOn base base base base
    (fun _ _ s t => Code.pair s t)
    (fun _ _ _ t => Code.comp Code.zero t)
    (fun _ _ _ _ => base)
    (fun c _ => Code.rfind' (ofNat Code (Nat.pair (encode c).unpair.1
      (Nat.pair (encode c).unpair.2.unpair.1 (min (encode c).unpair.2.unpair.2 2)))))

private lemma pubHypCodeNorm_eq (c : Code) : pubHypCodeNorm c = pubHypToCode (pubHypOfCode c) := by
  induction c with
  | rfind' c _ => simp [pubHypCodeNorm, pubHypOfCode, pubHypToCode, encodeAction3_decode_eq_min]
  | _ => simp_all [pubHypCodeNorm, pubHypOfCode, pubHypToCode]

private lemma primrec_pubHypCodeNorm : Primrec pubHypCodeNorm := by
  unfold pubHypCodeNorm
  apply Code.primrec_recOn Primrec.id <;> primrec_tac

private lemma primrec_pubHypToCode : Primrec pubHypToCode :=
  (primrec_pubHypCodeNorm.comp ((Primrec.ofNat Code).comp Primrec.encode)).of_eq fun h =>
    (pubHypCodeNorm_eq _).trans (congrArg pubHypToCode (hyp_eq_pubHypOfCode h))

private lemma primrec_of_pubHypToCode {α : Type} [Primcodable α] {f : α → HypTemplate}
    (hf : Primrec fun a => pubHypToCode (f a)) : Primrec f :=
  (show Primrec fun a : α => (decode (α := HypTemplate) (encode (pubHypToCode (f a)))).getD default
    by primrec_tac [hf]).of_eq fun a => decode_encode_pubHypToCode (f a)

private lemma primrec_pubHypOfCode : Primrec pubHypOfCode :=
  primrec_of_pubHypToCode (primrec_pubHypCodeNorm.of_eq pubHypCodeNorm_eq)

theorem primrec_hyp_plays :
    Primrec (fun x : AgentRef × AgentRef × Action3 => HypTemplate.plays x.1 x.2.1 x.2.2) :=
  primrec_of_pubHypToCode (by
    dsimp only [pubHypToCode]
    primrec_tac [primrec_encodeAgentRef, primrec_encodeAction3])

theorem primrec_hyp_not : Primrec HypTemplate.not :=
  primrec_of_pubHypToCode (by
    dsimp only [pubHypToCode]
    primrec_tac [primrec_pubHypToCode])

theorem primrec₂_hyp_and : Primrec₂ HypTemplate.and :=
  (primrec_of_pubHypToCode (f := fun x : HypTemplate × HypTemplate => .and x.1 x.2) (by
    dsimp only [pubHypToCode]
    primrec_tac [primrec_pubHypToCode])).to₂

/-- Gödel encoding `encodeHyp : HypTemplate → ℕ` is primitive recursive. -/
theorem primrec_encodeHyp : Primrec encodeHyp := by
  let base : ℕ := encodeHyp default
  let f (c : Code) : ℕ :=
    c.recOn base base base base
      (fun _ _ s t => bPair 5 (bPair s t))
      (fun _ _ _ t => bPair 4 t)
      (fun _ _ _ _ => base)
      (fun c _ => bPair (min (encode c).unpair.2.unpair.2 2 + 1)
        (bPair (encode c).unpair.1 (encode c).unpair.2.unpair.1))
  have hf : Primrec f := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac [primrec₂_bPair]
  have heq : ∀ c : Code, f c = encodeHyp (pubHypOfCode c) := by
    intro c
    induction c with
    | rfind' c _ =>
      simp [f, pubHypOfCode, encodeHyp, encodeAction3_decode_eq_min]
    | _ => simp_all [f, pubHypOfCode, encodeHyp, base]
  exact (hf.comp ((Primrec.ofNat Code).comp Primrec.encode)).of_eq fun h =>
    (heq _).trans (congrArg encodeHyp (hyp_eq_pubHypOfCode h))

private def pubProgToCode : Prog3 → Code
  | .const a => .rfind' (ofNat Code (encodeAction3 a))
  | .eqOpp t th el => .comp (pubProgToCode t) (.pair (pubProgToCode th) (pubProgToCode el))
  | .searchPA k hyp th el =>
      .prec (ofNat Code (Nat.pair 0 (Nat.pair k (encode (pubHypToCode hyp)))))
        (.pair (pubProgToCode th) (pubProgToCode el))
  | .searchISigma1 k hyp th el =>
      .prec (ofNat Code (Nat.pair 1 (Nat.pair k (encode (pubHypToCode hyp)))))
        (.pair (pubProgToCode th) (pubProgToCode el))

private def pubProgFold (c : Code) : Prog3 × Prog3 × Prog3 :=
  c.recOn (default, default, default) (default, default, default) (default, default, default)
    (default, default, default)
    (fun _ _ s t => (default, s.1, t.1))
    (fun _ _ s t => (.eqOpp s.1 t.2.1 t.2.2, default, default))
    (fun l _ _ t =>
      (if (encode l).unpair.1 = 0 then
        .searchPA (encode l).unpair.2.unpair.1
          (pubHypOfCode (ofNat Code (encode l).unpair.2.unpair.2)) t.2.1 t.2.2
      else
        .searchISigma1 (encode l).unpair.2.unpair.1
          (pubHypOfCode (ofNat Code (encode l).unpair.2.unpair.2)) t.2.1 t.2.2, default, default))
    (fun c _ => (.const (decodeAction3 (encode c)), default, default))

private lemma pubProgFold_toCode (p : Prog3) : (pubProgFold (pubProgToCode p)).1 = p := by
  induction p <;> simp_all [pubProgFold, pubProgToCode, pubHypOfCode_toCode]

private lemma decode_prog3_eq_pub (n : ℕ) :
    decode (α := Prog3) n = some (pubProgFold (ofNat Code n)).1 := rfl

private lemma prog3_eq_pubProgFold (p : Prog3) :
    (pubProgFold (ofNat Code (encode p))).1 = p :=
  Option.some.inj ((decode_prog3_eq_pub (encode p)).symm.trans (encodek p))

private lemma decode_encode_pubProgToCode (p : Prog3) :
    (decode (α := Prog3) (encode (pubProgToCode p))).getD default = p := by
  rw [decode_prog3_eq_pub, ofNat_encode, pubProgFold_toCode]; rfl

private lemma primrec_pubProgToCode : Primrec pubProgToCode := by
  let base : Code := pubProgToCode default
  let g (c : Code) : Code × Code × Code :=
    c.recOn (base, base, base) (base, base, base) (base, base, base) (base, base, base)
      (fun _ _ s t => (base, s.1, t.1))
      (fun _ _ s t => (Code.comp s.1 (Code.pair t.2.1 t.2.2), base, base))
      (fun l _ _ t =>
        (Code.prec (ofNat Code (Nat.pair (if (encode l).unpair.1 = 0 then 0 else 1)
          (Nat.pair (encode l).unpair.2.unpair.1
            (encode (pubHypCodeNorm (ofNat Code (encode l).unpair.2.unpair.2))))))
          (Code.pair t.2.1 t.2.2), base, base))
      (fun c _ => (Code.rfind' (ofNat Code (min (encode c) 2)), base, base))
  have hg : Primrec g := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac [primrec_pubHypCodeNorm]
  have heq : ∀ c : Code, g c = (pubProgToCode (pubProgFold c).1,
      pubProgToCode (pubProgFold c).2.1, pubProgToCode (pubProgFold c).2.2) := by
    intro c
    induction c with
    | prec l r _ ihr =>
      simp only [g, pubProgFold] at ihr ⊢
      split_ifs <;> simp_all [pubProgToCode, base, pubHypCodeNorm_eq]
    | rfind' c _ => simp [g, pubProgFold, pubProgToCode, base, encodeAction3_decode_eq_min]
    | _ => simp_all [g, pubProgFold, pubProgToCode, base]
  exact ((Primrec.fst.comp hg).comp ((Primrec.ofNat Code).comp Primrec.encode)).of_eq fun p =>
    (congrArg Prod.fst (heq _)).trans (congrArg pubProgToCode (prog3_eq_pubProgFold p))

private lemma primrec_of_pubProgToCode {α : Type} [Primcodable α] {f : α → Prog3}
    (hf : Primrec fun a => pubProgToCode (f a)) : Primrec f :=
  (show Primrec fun a : α => (decode (α := Prog3) (encode (pubProgToCode (f a)))).getD default
    by primrec_tac [hf]).of_eq fun a => decode_encode_pubProgToCode (f a)

theorem primrec_prog3_const : Primrec Prog3.const :=
  primrec_of_pubProgToCode (by dsimp only [pubProgToCode]; primrec_tac [primrec_encodeAction3])

theorem primrec_prog3_eqOpp :
    Primrec (fun x : Prog3 × Prog3 × Prog3 => Prog3.eqOpp x.1 x.2.1 x.2.2) :=
  primrec_of_pubProgToCode (by dsimp only [pubProgToCode]; primrec_tac [primrec_pubProgToCode])

theorem primrec_prog3_searchPA :
    Primrec (fun x : ℕ × HypTemplate × Prog3 × Prog3 =>
      Prog3.searchPA x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  primrec_of_pubProgToCode (by
    dsimp only [pubProgToCode]
    primrec_tac [primrec_pubHypToCode, primrec_pubProgToCode])

theorem primrec_prog3_searchISigma1 :
    Primrec (fun x : ℕ × HypTemplate × Prog3 × Prog3 =>
      Prog3.searchISigma1 x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  primrec_of_pubProgToCode (by
    dsimp only [pubProgToCode]
    primrec_tac [primrec_pubHypToCode, primrec_pubProgToCode])

/-- Gödel encoding `encodeProg3 : Prog3 → ℕ` is primitive recursive. -/
theorem primrec_encodeProg3 : Primrec encodeProg3 := by
  let base : ℕ := encodeProg3 default
  let g (c : Code) : ℕ × ℕ × ℕ :=
    c.recOn (base, base, base) (base, base, base) (base, base, base) (base, base, base)
      (fun _ _ s t => (base, s.1, t.1))
      (fun _ _ s t => (4 * bPair s.1 (bPair t.2.1 t.2.2) + 1, base, base))
      (fun l _ _ t =>
        let body := bPair (encode l).unpair.2.unpair.1
          (bPair (encodeHyp (pubHypOfCode (ofNat Code (encode l).unpair.2.unpair.2)))
            (bPair t.2.1 t.2.2))
        (4 * body + (if (encode l).unpair.1 = 0 then 2 else 3), base, base))
      (fun c _ => (4 * min (encode c) 2, base, base))
  have hg : Primrec g := by
    apply Code.primrec_recOn Primrec.id <;>
      primrec_tac [primrec₂_bPair, primrec_encodeHyp, primrec_pubHypOfCode]
  have heq : ∀ c : Code, g c = (encodeProg3 (pubProgFold c).1,
      encodeProg3 (pubProgFold c).2.1, encodeProg3 (pubProgFold c).2.2) := by
    intro c
    induction c with
    | prec l r _ ihr =>
      simp only [g, pubProgFold] at ihr ⊢
      split_ifs <;> simp_all [encodeProg3, base]
    | rfind' c _ => simp [g, pubProgFold, encodeProg3, base, encodeAction3_decode_eq_min]
    | _ => simp_all [g, pubProgFold, encodeProg3, base]
  exact ((Primrec.fst.comp hg).comp ((Primrec.ofNat Code).comp Primrec.encode)).of_eq fun p =>
    (congrArg Prod.fst (heq _)).trans (congrArg encodeProg3 (prog3_eq_pubProgFold p))

/-- Total raw unpacker for `encodeHyp` codes (used inside `decodeHyp`). -/
def rawDecodeHyp (hc : ℕ) : HypTemplate :=
  let p := bUnpair hc
  if h4 : p.1 = 4 then
    have : p.2 < hc := bUnpair_snd_lt_of_fst_pos (by simp [p, h4])
    .not (rawDecodeHyp p.2)
  else if h5 : p.1 = 5 then
    let ch := bUnpair p.2
    have hw : p.2 < hc := bUnpair_snd_lt_of_fst_pos (by simp [p, h5])
    have _h1 : ch.1 < hc := lt_of_le_of_lt (bUnpair_fst_le p.2) hw
    have _h2 : ch.2 < hc := lt_of_le_of_lt (bUnpair_snd_le p.2) hw
    .and (rawDecodeHyp ch.1) (rawDecodeHyp ch.2)
  else
    let r := bUnpair p.2
    .plays (decodeAgentRef r.1) (decodeAgentRef r.2) (decodeAction3 (p.1 - 1))
termination_by hc

theorem rawDecodeHyp_encodeHyp (h : HypTemplate) : rawDecodeHyp (encodeHyp h) = h := by
  induction h with
  | plays r₁ r₂ a =>
    rw [rawDecodeHyp]
    have ha : encodeAction3 a < 3 := encodeAction3_lt a
    simp only [encodeHyp, bUnpair_bPair, show encodeAction3 a + 1 ≠ 4 by omega,
      show encodeAction3 a + 1 ≠ 5 by omega, ↓reduceDIte, Nat.add_sub_cancel,
      decodeAgentRef_encode, decodeAction3_encode]
  | not h ih =>
    rw [rawDecodeHyp]
    simp [encodeHyp, ih]
  | and h₁ h₂ ih₁ ih₂ =>
    rw [rawDecodeHyp]
    simp [encodeHyp, ih₁, ih₂]

theorem primrec_rawDecodeHyp : Primrec rawDecodeHyp := by
  let step (_ : Unit) (ih : List HypTemplate) : Option HypTemplate :=
    let hc := ih.length
    let p := bUnpair hc
    some (if p.1 = 4 then
      .not (ih.getD p.2 default)
    else if p.1 = 5 then
      let ch := bUnpair p.2
      .and (ih.getD ch.1 default) (ih.getD ch.2 default)
    else
      let r := bUnpair p.2
      .plays (decodeAgentRef r.1) (decodeAgentRef r.2) (decodeAction3 (p.1 - 1)))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac [primrec_bUnpair, primrec_hyp_not, primrec₂_hyp_and, primrec_hyp_plays,
      primrec_decodeAgentRef, primrec_decodeAction3]
  have hrec : Primrec₂ (fun (_ : Unit) (hc : ℕ) => rawDecodeHyp hc) :=
    Primrec.nat_strong_rec (fun _ hc => rawDecodeHyp hc) hstep fun _ hc => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      conv_rhs => rw [rawDecodeHyp]
      by_cases h4 : (bUnpair hc).1 = 4
      · have hlt : (bUnpair hc).2 < hc := bUnpair_snd_lt_of_fst_pos (by omega)
        simp [h4, List.getD_eq_getElem?_getD, List.getElem?_range hlt]
      · by_cases h5 : (bUnpair hc).1 = 5
        · have hw : (bUnpair hc).2 < hc := bUnpair_snd_lt_of_fst_pos (by omega)
          have h1 : (bUnpair (bUnpair hc).2).1 < hc :=
            lt_of_le_of_lt (bUnpair_fst_le (bUnpair hc).2) hw
          have h2 : (bUnpair (bUnpair hc).2).2 < hc :=
            lt_of_le_of_lt (bUnpair_snd_le (bUnpair hc).2) hw
          simp [h5, List.getD_eq_getElem?_getD, List.getElem?_range h1,
            List.getElem?_range h2]
        · simp [h4, h5]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Exact partial inverse of `encodeHyp`: returns `some h` iff `encodeHyp h = n`. -/
def decodeHyp (n : ℕ) : Option HypTemplate :=
  let h0 := rawDecodeHyp n
  if encodeHyp h0 = n then some h0 else none

theorem primrec_decodeHyp : Primrec decodeHyp := by
  unfold decodeHyp
  primrec_tac [primrec_rawDecodeHyp, primrec_encodeHyp]

@[simp] theorem decodeHyp_encodeHyp (h : HypTemplate) : decodeHyp (encodeHyp h) = some h := by
  simp [decodeHyp, rawDecodeHyp_encodeHyp]

theorem decodeHyp_eq_some_iff (n : ℕ) (h : HypTemplate) :
    decodeHyp n = some h ↔ encodeHyp h = n := by
  constructor
  · dsimp only [decodeHyp]
    split_ifs with heq
    · intro hs; obtain rfl := Option.some.inj hs; exact heq
    · intro hs; cases hs
  · rintro rfl; exact decodeHyp_encodeHyp h

/-- Total raw unpacker for `encodeProg3` codes (used inside `decodeProg3`). -/
def rawDecodeProg3 (pc : ℕ) : Prog3 :=
  if h0 : pc % 4 = 0 then
    .const (decodeAction3 (pc / 4))
  else if h1 : pc % 4 = 1 then
    let w0 := bUnpair (pc / 4)
    let w2 := bUnpair w0.2
    have hq : pc / 4 < pc := by omega
    have _ht : w0.1 < pc := lt_of_le_of_lt (bUnpair_fst_le (pc / 4)) hq
    have hw2 : w0.2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
    have _hth : w2.1 < pc := lt_of_le_of_lt (bUnpair_fst_le w0.2) hw2
    have _hel : w2.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw2
    .eqOpp (rawDecodeProg3 w0.1) (rawDecodeProg3 w2.1) (rawDecodeProg3 w2.2)
  else if h2 : pc % 4 = 2 then
    let w0 := bUnpair (pc / 4)
    let w2 := bUnpair w0.2
    let w4 := bUnpair w2.2
    have hq : pc / 4 < pc := by omega
    have hw02 : w0.2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
    have hw22 : w2.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw02
    have _hth : w4.1 < pc := lt_of_le_of_lt (bUnpair_fst_le w2.2) hw22
    have _hel : w4.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w2.2) hw22
    .searchPA w0.1 (rawDecodeHyp w2.1) (rawDecodeProg3 w4.1) (rawDecodeProg3 w4.2)
  else
    let w0 := bUnpair (pc / 4)
    let w2 := bUnpair w0.2
    let w4 := bUnpair w2.2
    have hq : pc / 4 < pc := by omega
    have hw02 : w0.2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
    have hw22 : w2.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw02
    have _hth : w4.1 < pc := lt_of_le_of_lt (bUnpair_fst_le w2.2) hw22
    have _hel : w4.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w2.2) hw22
    .searchISigma1 w0.1 (rawDecodeHyp w2.1) (rawDecodeProg3 w4.1) (rawDecodeProg3 w4.2)
termination_by pc

theorem rawDecodeProg3_encodeProg3 (p : Prog3) : rawDecodeProg3 (encodeProg3 p) = p := by
  induction p with
  | const a =>
    rw [rawDecodeProg3]
    simp [encodeProg3, Nat.mul_div_right _ (by decide : 0 < 4)]
  | eqOpp t th el iht ihth ihel =>
    rw [rawDecodeProg3]
    have hm : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) % 4 = 1 :=
      by omega
    have hd : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) / 4 =
        bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) := by omega
    simp [encodeProg3, hm, hd, iht, ihth, ihel]
  | searchPA k hyp th el ihth ihel =>
    rw [rawDecodeProg3]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) % 4 =
          2 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp [encodeProg3, hm, hd, rawDecodeHyp_encodeHyp, ihth, ihel]
  | searchISigma1 k hyp th el ihth ihel =>
    rw [rawDecodeProg3]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) % 4 =
          3 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp [encodeProg3, hm, hd, rawDecodeHyp_encodeHyp, ihth, ihel]

theorem primrec_rawDecodeProg3 : Primrec rawDecodeProg3 := by
  let step (_ : Unit) (ih : List Prog3) : Option Prog3 :=
    let pc := ih.length
    some (if pc % 4 = 0 then
      .const (decodeAction3 (pc / 4))
    else if pc % 4 = 1 then
      let w0 := bUnpair (pc / 4)
      let w2 := bUnpair w0.2
      .eqOpp (ih.getD w0.1 default) (ih.getD w2.1 default) (ih.getD w2.2 default)
    else if pc % 4 = 2 then
      let w0 := bUnpair (pc / 4)
      let w2 := bUnpair w0.2
      let w4 := bUnpair w2.2
      .searchPA w0.1 (rawDecodeHyp w2.1) (ih.getD w4.1 default) (ih.getD w4.2 default)
    else
      let w0 := bUnpair (pc / 4)
      let w2 := bUnpair w0.2
      let w4 := bUnpair w2.2
      .searchISigma1 w0.1 (rawDecodeHyp w2.1) (ih.getD w4.1 default) (ih.getD w4.2 default))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac [primrec_bUnpair, primrec_decodeAction3, primrec_rawDecodeHyp,
      primrec_prog3_const, primrec_prog3_eqOpp, primrec_prog3_searchPA,
      primrec_prog3_searchISigma1]
  have hrec : Primrec₂ (fun (_ : Unit) (pc : ℕ) => rawDecodeProg3 pc) :=
    Primrec.nat_strong_rec (fun _ pc => rawDecodeProg3 pc) hstep fun _ pc => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      conv_rhs => rw [rawDecodeProg3]
      by_cases h0 : pc % 4 = 0
      · simp [h0]
      · have hq : pc / 4 < pc := by omega
        have hw01 : (bUnpair (pc / 4)).1 < pc := lt_of_le_of_lt (bUnpair_fst_le (pc / 4)) hq
        have hw02 : (bUnpair (pc / 4)).2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
        have hw21 : (bUnpair (bUnpair (pc / 4)).2).1 < pc :=
          lt_of_le_of_lt (bUnpair_fst_le (bUnpair (pc / 4)).2) hw02
        have hw22 : (bUnpair (bUnpair (pc / 4)).2).2 < pc :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (pc / 4)).2) hw02
        have hw41 : (bUnpair (bUnpair (bUnpair (pc / 4)).2).2).1 < pc :=
          lt_of_le_of_lt (bUnpair_fst_le (bUnpair (bUnpair (pc / 4)).2).2) hw22
        have hw42 : (bUnpair (bUnpair (bUnpair (pc / 4)).2).2).2 < pc :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (bUnpair (pc / 4)).2).2) hw22
        by_cases h1 : pc % 4 = 1
        · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_range hw01,
            List.getElem?_range hw21, List.getElem?_range hw22]
        · by_cases h2 : pc % 4 = 2
          · simp [h2, List.getD_eq_getElem?_getD, List.getElem?_range hw41,
              List.getElem?_range hw42]
          · simp [h0, h1, h2, List.getD_eq_getElem?_getD, List.getElem?_range hw41,
              List.getElem?_range hw42]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Exact partial inverse of `encodeProg3`: returns `some p` iff `encodeProg3 p = n`. -/
def decodeProg3 (n : ℕ) : Option Prog3 :=
  let p0 := rawDecodeProg3 n
  if encodeProg3 p0 = n then some p0 else none

theorem primrec_decodeProg3 : Primrec decodeProg3 := by
  unfold decodeProg3
  primrec_tac [primrec_rawDecodeProg3, primrec_encodeProg3]

@[simp] theorem decodeProg3_encodeProg3 (p : Prog3) : decodeProg3 (encodeProg3 p) = some p := by
  simp [decodeProg3, rawDecodeProg3_encodeProg3]

theorem decodeProg3_eq_some_iff (n : ℕ) (p : Prog3) :
    decodeProg3 n = some p ↔ encodeProg3 p = n := by
  constructor
  · dsimp only [decodeProg3]
    split_ifs with heq
    · intro hs; obtain rfl := Option.some.inj hs; exact heq
    · intro hs; cases hs
  · rintro rfl; exact decodeProg3_encodeProg3 p

/-! #### Pure `ℕ` Tokenization of `instHyp` and Primitive-Recursive `runProg3` -/

private def playsBodyToks : List ℕ := toksOfForm playsBody
private def tailCodeToks : List ℕ := bnumToks PLAYS_TAIL_CODE

/-- Polish token list of `playsSentCode x y a` computed purely on `ℕ`. -/
def playsSentToks (x y a : ℕ) : List ℕ :=
  wrapToks₀ ++ (tailCodeToks ++ (wrapToks₁ ++ (bnumToks x ++
    (wrapToks₂ ++ (bnumToks y ++ (wrapToks₃ ++ (bnumToks a ++ playsBodyToks)))))))

theorem playsSentToks_eq (x y a : ℕ) :
    playsSentToks x y a = toksOfForm (playsSentCode x y a) := by
  simp only [playsSentToks, tailCodeToks, playsBodyToks, bnumToks_eq, playsSentCode, playsWrap,
    toksOfForm_playsWrapOf]

theorem primrec_playsSentToks :
    Primrec (fun p : ℕ × ℕ × ℕ => playsSentToks p.1 p.2.1 p.2.2) := by
  unfold playsSentToks
  primrec_tac [primrec_bnumToks]

private def resolveAgentNat (selfCode oppCode rc : ℕ) : ℕ :=
  if rc = 0 then selfCode else if rc = 1 then oppCode else rc - 2

private lemma resolveAgentNat_encode (selfCode oppCode : ℕ) (r : AgentRef) :
    resolveAgentNat selfCode oppCode (encodeAgentRef r) = r.resolve selfCode oppCode := by
  cases r <;> simp [resolveAgentNat, encodeAgentRef, AgentRef.resolve]

/-- Polish token list of `instHypCode selfCode oppCode h` computed from `hc = encodeHyp h`. -/
def hypToksNat (selfCode oppCode : ℕ) (hc : ℕ) : List ℕ :=
  let p := bUnpair hc
  if h4 : p.1 = 4 then
    have : p.2 < hc := bUnpair_snd_lt_of_fst_pos (by simp [p, h4])
    (hypToksNat selfCode oppCode p.2).map flipTok
  else if h5 : p.1 = 5 then
    let ch := bUnpair p.2
    have hw : p.2 < hc := bUnpair_snd_lt_of_fst_pos (by simp [p, h5])
    have _h1 : ch.1 < hc := lt_of_le_of_lt (bUnpair_fst_le p.2) hw
    have _h2 : ch.2 < hc := lt_of_le_of_lt (bUnpair_snd_le p.2) hw
    TOK_AND :: (hypToksNat selfCode oppCode ch.1 ++ hypToksNat selfCode oppCode ch.2)
  else
    let r := bUnpair p.2
    playsSentToks (resolveAgentNat selfCode oppCode r.1)
      (resolveAgentNat selfCode oppCode r.2) (p.1 - 1)
termination_by hc

theorem hypToksNat_encodeHyp (selfCode oppCode : ℕ) (h : HypTemplate) :
    hypToksNat selfCode oppCode (encodeHyp h) = toksOfForm (instHypCode selfCode oppCode h) := by
  induction h with
  | plays r₁ r₂ a =>
    rw [hypToksNat]
    have ha : encodeAction3 a < 3 := encodeAction3_lt a
    simp only [encodeHyp, bUnpair_bPair, show encodeAction3 a + 1 ≠ 4 by omega,
      show encodeAction3 a + 1 ≠ 5 by omega, ↓reduceDIte, Nat.add_sub_cancel,
      resolveAgentNat_encode, playsSentToks_eq, instHypCode]
  | not h ih =>
    rw [hypToksNat]
    simp [encodeHyp, ih, instHypCode, toksOfForm_neg]
  | and h₁ h₂ ih₁ ih₂ =>
    rw [hypToksNat]
    simp [encodeHyp, ih₁, ih₂, instHypCode, toksOfForm]

theorem primrec_hypToksNat :
    Primrec (fun x : ℕ × ℕ × ℕ => hypToksNat x.1 x.2.1 x.2.2) := by
  let step (so : ℕ × ℕ) (ih : List (List ℕ)) : Option (List ℕ) :=
    let hc := ih.length
    let p := bUnpair hc
    some (if p.1 = 4 then
      (ih.getD p.2 []).map flipTok
    else if p.1 = 5 then
      let ch := bUnpair p.2
      TOK_AND :: (ih.getD ch.1 [] ++ ih.getD ch.2 [])
    else
      let r := bUnpair p.2
      playsSentToks (resolveAgentNat so.1 so.2 r.1) (resolveAgentNat so.1 so.2 r.2) (p.1 - 1))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    unfold resolveAgentNat
    primrec_tac [primrec_bUnpair, primrec_flipTok, primrec_playsSentToks]
  have hrec : Primrec₂ (fun (so : ℕ × ℕ) (hc : ℕ) => hypToksNat so.1 so.2 hc) :=
    Primrec.nat_strong_rec (fun so hc => hypToksNat so.1 so.2 hc) hstep fun so hc => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      conv_rhs => rw [hypToksNat]
      by_cases h4 : (bUnpair hc).1 = 4
      · have hlt : (bUnpair hc).2 < hc := bUnpair_snd_lt_of_fst_pos (by omega)
        simp [h4, List.getD_eq_getElem?_getD, List.getElem?_range hlt]
      · by_cases h5 : (bUnpair hc).1 = 5
        · have hw : (bUnpair hc).2 < hc := bUnpair_snd_lt_of_fst_pos (by omega)
          have h1 : (bUnpair (bUnpair hc).2).1 < hc :=
            lt_of_le_of_lt (bUnpair_fst_le (bUnpair hc).2) hw
          have h2 : (bUnpair (bUnpair hc).2).2 < hc :=
            lt_of_le_of_lt (bUnpair_snd_le (bUnpair hc).2) hw
          simp [h5, List.getD_eq_getElem?_getD, List.getElem?_range h1,
            List.getElem?_range h2]
        · simp [h4, h5]
  exact (show Primrec fun x : ℕ × ℕ × ℕ => (fun so hc => hypToksNat so.1 so.2 hc) (x.1, x.2.1) x.2.2
    by primrec_tac [hrec])

/-- Pure `ℕ` interpreter executing sub-program code `curCode` of `rootCode` against `qCode`. -/
def runAuxNat (rootCode qCode : ℕ) (curCode : ℕ) : ℕ :=
  if h0 : curCode % 4 = 0 then
    min (curCode / 4) 2
  else if h1 : curCode % 4 = 1 then
    let w0 := bUnpair (curCode / 4)
    let w2 := bUnpair w0.2
    have hq : curCode / 4 < curCode := by omega
    have hw2 : w0.2 < curCode := lt_of_le_of_lt (bUnpair_snd_le (curCode / 4)) hq
    have _hth : w2.1 < curCode := lt_of_le_of_lt (bUnpair_fst_le w0.2) hw2
    have _hel : w2.2 < curCode := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw2
    if qCode = w0.1 then runAuxNat rootCode qCode w2.1 else runAuxNat rootCode qCode w2.2
  else
    let restrict := decide (curCode % 4 ≠ 2)
    let w0 := bUnpair (curCode / 4)
    let w2 := bUnpair w0.2
    let w4 := bUnpair w2.2
    have hq : curCode / 4 < curCode := by omega
    have hw02 : w0.2 < curCode := lt_of_le_of_lt (bUnpair_snd_le (curCode / 4)) hq
    have hw22 : w2.2 < curCode := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw02
    have _hth : w4.1 < curCode := lt_of_le_of_lt (bUnpair_fst_le w2.2) hw22
    have _hel : w4.2 < curCode := lt_of_le_of_lt (bUnpair_snd_le w2.2) hw22
    if proofSearchOnToks restrict w0.1 (hypToksNat rootCode qCode w2.1) then
      runAuxNat rootCode qCode w4.1
    else
      runAuxNat rootCode qCode w4.2
termination_by curCode

theorem runAuxNat_encodeProg3 (root q cur : Prog3) :
    runAuxNat (encodeProg3 root) (encodeProg3 q) (encodeProg3 cur) =
      encodeAction3 (runAux root q cur) := by
  induction cur with
  | const a =>
    rw [runAuxNat]
    have ha : encodeAction3 a < 3 := encodeAction3_lt a
    simp [encodeProg3, runAux, Nat.mul_div_right _ (by decide : 0 < 4),
      Nat.min_eq_left (by omega : encodeAction3 a ≤ 2)]
  | eqOpp t th el _ ihth ihel =>
    rw [runAuxNat]
    have hm : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) % 4 = 1 :=
      by omega
    have hd : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) / 4 =
        bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) := by omega
    have heq : (encodeProg3 q = encodeProg3 t) ↔ (q = t) := encodeProg3_injective.eq_iff
    simp only [encodeProg3, hm, hd, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, bUnpair_bPair,
      runAux, heq, ihth, ihel]
    split_ifs <;> rfl
  | searchPA k hyp th el ihth ihel =>
    rw [runAuxNat]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) % 4 =
          2 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp only [encodeProg3, hm, hd, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ne_eq, not_true_eq_false, decide_false, ↓reduceDIte, bUnpair_bPair, hypToksNat_encodeHyp]
    rw [show instHypCode (encodeProg3 root) (encodeProg3 q) hyp = instHyp hyp root q from rfl,
      proofSearchOnToks_false]
    simp only [runAux]
    split_ifs <;> simp [ihth, ihel]
  | searchISigma1 k hyp th el ihth ihel =>
    rw [runAuxNat]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) % 4 =
          3 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp only [encodeProg3, hm, hd, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ne_eq, not_false_eq_true, decide_true, ↓reduceDIte, bUnpair_bPair,
      hypToksNat_encodeHyp]
    rw [show instHypCode (encodeProg3 root) (encodeProg3 q) hyp = instHyp hyp root q from rfl,
      proofSearchOnToks_true]
    simp only [runAux]
    split_ifs <;> simp [ihth, ihel]

theorem primrec_runAuxNat :
    Primrec (fun x : ℕ × ℕ × ℕ => runAuxNat x.1 x.2.1 x.2.2) := by
  let step (rq : ℕ × ℕ) (ih : List ℕ) : Option ℕ :=
    let cur := ih.length
    some (if cur % 4 = 0 then
      min (cur / 4) 2
    else if cur % 4 = 1 then
      let w0 := bUnpair (cur / 4)
      let w2 := bUnpair w0.2
      if rq.2 = w0.1 then ih.getD w2.1 2 else ih.getD w2.2 2
    else
      let restrict := decide (cur % 4 ≠ 2)
      let w0 := bUnpair (cur / 4)
      let w2 := bUnpair w0.2
      let w4 := bUnpair w2.2
      if proofSearchOnToks restrict w0.1 (hypToksNat rq.1 rq.2 w2.1) then
        ih.getD w4.1 2
      else
        ih.getD w4.2 2)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac [primrec_bUnpair, primrec_proofSearchOnToks, primrec_hypToksNat]
  have hrec : Primrec₂ (fun (rq : ℕ × ℕ) (cur : ℕ) => runAuxNat rq.1 rq.2 cur) :=
    Primrec.nat_strong_rec (fun rq cur => runAuxNat rq.1 rq.2 cur) hstep fun rq cur => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      conv_rhs => rw [runAuxNat]
      by_cases h0 : cur % 4 = 0
      · simp [h0]
      · have hq : cur / 4 < cur := by omega
        have hw02 : (bUnpair (cur / 4)).2 < cur := lt_of_le_of_lt (bUnpair_snd_le (cur / 4)) hq
        have hw21 : (bUnpair (bUnpair (cur / 4)).2).1 < cur :=
          lt_of_le_of_lt (bUnpair_fst_le (bUnpair (cur / 4)).2) hw02
        have hw22 : (bUnpair (bUnpair (cur / 4)).2).2 < cur :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (cur / 4)).2) hw02
        have hw41 : (bUnpair (bUnpair (bUnpair (cur / 4)).2).2).1 < cur :=
          lt_of_le_of_lt (bUnpair_fst_le (bUnpair (bUnpair (cur / 4)).2).2) hw22
        have hw42 : (bUnpair (bUnpair (bUnpair (cur / 4)).2).2).2 < cur :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (bUnpair (cur / 4)).2).2) hw22
        by_cases h1 : cur % 4 = 1
        · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_range hw21,
            List.getElem?_range hw22]
        · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range hw41, List.getElem?_range hw42,
            Option.map_some, Option.getD_some]
  exact (show Primrec fun x : ℕ × ℕ × ℕ => (fun rq cur => runAuxNat rq.1 rq.2 cur) (x.1, x.2.1) x.2.2
    by primrec_tac [hrec])

/-- Pure `ℕ` top-level `Prog3` evaluator: `runProg3Nat (encodeProg3 p) (encodeProg3 q) =
encodeAction3 (runProg3 p q)`. -/
def runProg3Nat (pCode qCode : ℕ) : ℕ := runAuxNat pCode qCode pCode

@[simp] theorem runProg3Nat_encodeProg3 (p q : Prog3) :
    runProg3Nat (encodeProg3 p) (encodeProg3 q) = encodeAction3 (runProg3 p q) :=
  runAuxNat_encodeProg3 p q p

theorem primrec₂_runProg3Nat : Primrec₂ runProg3Nat := by
  unfold runProg3Nat
  primrec_tac [primrec_runAuxNat]

/-- **Headline Computability Theorem (`primrec₂_runProg3`):**
open-source execution `runProg3 : Prog3 → Prog3 → Action3` is **primitive recursive**. -/
theorem primrec₂_runProg3 : Primrec₂ runProg3 := by
  have h : Primrec₂ (fun p q : Prog3 => decodeAction3 (runProg3Nat (encodeProg3 p) (encodeProg3 q))) :=
    by primrec_tac [primrec_decodeAction3, primrec₂_runProg3Nat, primrec_encodeProg3]
  exact h.of_eq fun p q => by rw [runProg3Nat_encodeProg3, decodeAction3_encode]

/-- Open-source execution `runProg3 : Prog3 → Prog3 → Action3` is computable (`Computable₂`). -/
theorem computable₂_runProg3 : Computable₂ runProg3 :=
  primrec₂_runProg3.to_comp

/-- Open-source execution `runProg3` is partial recursive (`Partrec₂`). -/
theorem partrec₂_runProg3 : Partrec₂ (fun p q : Prog3 => Part.some (runProg3 p q)) :=
  computable₂_runProg3.partrec₂

/-- Match outcome `outcomePA : Prog3 → Prog3 → Action3 × Action3` is primitive recursive. -/
theorem primrec₂_outcomePA : Primrec₂ outcomePA := by
  unfold outcomePA
  primrec_tac [primrec₂_runProg3]

/-- Match outcome `outcomePA` is computable (`Computable₂`). -/
theorem computable₂_outcomePA : Computable₂ outcomePA :=
  primrec₂_outcomePA.to_comp

/-- Rightmost default leaf of a `Prog3` program (the cautious action played when all equality and
proof-search branches take their `else` branch: `.D` for `DUPOC`, `.E` for `EUPOD` and `CDEBot`). -/
def elseLeaf : Prog3 → Action3
  | .const a => a
  | .eqOpp _ _ el => elseLeaf el
  | .searchPA _ _ _ el => elseLeaf el
  | .searchISigma1 _ _ _ el => elseLeaf el

@[simp] theorem elseLeaf_const (a : Action3) : elseLeaf (.const a) = a := rfl
@[simp] theorem elseLeaf_dupocPA (k : ℕ) : elseLeaf (dupocPA k) = .D := rfl
@[simp] theorem elseLeaf_eupodPA (k : ℕ) : elseLeaf (eupodPA k) = .E := rfl
@[simp] theorem elseLeaf_cupodPA (k : ℕ) : elseLeaf (cupodPA k) = .C := rfl
@[simp] theorem elseLeaf_naiveCDEPA (k : ℕ) : elseLeaf (naiveCDEPA k) = .E := rfl
@[simp] theorem elseLeaf_stratifiedCDEPA (k : ℕ) : elseLeaf (stratifiedCDEPA k) = .E := rfl
@[simp] theorem elseLeaf_outcomeCDEPA (k : ℕ) : elseLeaf (outcomeCDEPA k) = .E := rfl
@[simp] theorem elseLeaf_staggeredCDEPA (b1 : ℕ → ℕ) (k : ℕ) :
    elseLeaf (staggeredCDEPA b1 k) = .E := rfl
@[simp] theorem elseLeaf_staggeredOutcomeCDEPA (b1 : ℕ → ℕ) (k : ℕ) :
    elseLeaf (staggeredOutcomeCDEPA b1 k) = .E := rfl

/-- Pure `ℕ` evaluator for `encodeAction3 (elseLeaf p)` from `pCode = encodeProg3 p`. -/
def elseLeafNat (pc : ℕ) : ℕ :=
  if h0 : pc % 4 = 0 then
    min (pc / 4) 2
  else if h1 : pc % 4 = 1 then
    let w0 := bUnpair (pc / 4)
    let w2 := bUnpair w0.2
    have hq : pc / 4 < pc := by omega
    have hw2 : w0.2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
    have _hel : w2.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw2
    elseLeafNat w2.2
  else
    let w0 := bUnpair (pc / 4)
    let w2 := bUnpair w0.2
    let w4 := bUnpair w2.2
    have hq : pc / 4 < pc := by omega
    have hw02 : w0.2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
    have hw22 : w2.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w0.2) hw02
    have _hel : w4.2 < pc := lt_of_le_of_lt (bUnpair_snd_le w2.2) hw22
    elseLeafNat w4.2
termination_by pc

@[simp] theorem elseLeafNat_encodeProg3 (p : Prog3) :
    elseLeafNat (encodeProg3 p) = encodeAction3 (elseLeaf p) := by
  induction p with
  | const a =>
    rw [elseLeafNat]
    have ha : encodeAction3 a < 3 := encodeAction3_lt a
    simp [encodeProg3, elseLeaf, Nat.mul_div_right _ (by decide : 0 < 4),
      Nat.min_eq_left (by omega : encodeAction3 a ≤ 2)]
  | eqOpp t th el _ _ ihel =>
    rw [elseLeafNat]
    have hm : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) % 4 = 1 :=
      by omega
    have hd : (4 * bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) + 1) / 4 =
        bPair (encodeProg3 t) (bPair (encodeProg3 th) (encodeProg3 el)) := by omega
    simp [encodeProg3, hm, hd, elseLeaf, ihel]
  | searchPA k hyp th el _ ihel =>
    rw [elseLeafNat]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) % 4 =
          2 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 2) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp [encodeProg3, hm, hd, elseLeaf, ihel]
  | searchISigma1 k hyp th el _ ihel =>
    rw [elseLeafNat]
    have hm :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) % 4 =
          3 := by omega
    have hd :
        (4 * bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) + 3) / 4 =
          bPair k (bPair (encodeHyp hyp) (bPair (encodeProg3 th) (encodeProg3 el))) := by omega
    simp [encodeProg3, hm, hd, elseLeaf, ihel]

theorem primrec_elseLeafNat : Primrec elseLeafNat := by
  let step (_ : Unit) (ih : List ℕ) : Option ℕ :=
    let pc := ih.length
    some (if pc % 4 = 0 then
      min (pc / 4) 2
    else if pc % 4 = 1 then
      let w0 := bUnpair (pc / 4)
      let w2 := bUnpair w0.2
      ih.getD w2.2 2
    else
      let w0 := bUnpair (pc / 4)
      let w2 := bUnpair w0.2
      let w4 := bUnpair w2.2
      ih.getD w4.2 2)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    primrec_tac [primrec_bUnpair]
  have hrec : Primrec₂ (fun (_ : Unit) (pc : ℕ) => elseLeafNat pc) :=
    Primrec.nat_strong_rec (fun _ pc => elseLeafNat pc) hstep fun _ pc => by
      dsimp only [step]
      congr 1
      rw [List.length_map, List.length_range]
      conv_rhs => rw [elseLeafNat]
      by_cases h0 : pc % 4 = 0
      · simp [h0]
      · have hq : pc / 4 < pc := by omega
        have hw02 : (bUnpair (pc / 4)).2 < pc := lt_of_le_of_lt (bUnpair_snd_le (pc / 4)) hq
        have hw22 : (bUnpair (bUnpair (pc / 4)).2).2 < pc :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (pc / 4)).2) hw02
        have hw42 : (bUnpair (bUnpair (bUnpair (pc / 4)).2).2).2 < pc :=
          lt_of_le_of_lt (bUnpair_snd_le (bUnpair (bUnpair (pc / 4)).2).2) hw22
        by_cases h1 : pc % 4 = 1
        · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_range hw22]
        · simp [h0, h1, List.getD_eq_getElem?_getD, List.getElem?_range hw42]
  exact hrec.comp (Primrec.const ()) Primrec.id

theorem primrec_elseLeaf : Primrec elseLeaf := by
  have h : Primrec (fun p : Prog3 => decodeAction3 (elseLeafNat (encodeProg3 p))) := by
    primrec_tac [primrec_decodeAction3, primrec_elseLeafNat, primrec_encodeProg3]
  exact h.of_eq fun p => by rw [elseLeafNat_encodeProg3, decodeAction3_encode]

end Prog3Primrec

/-! ### 4. Direct `encodeProg3`-Input `Nat.Partrec.Code` Compiler (`prog3EvalCode`) -/

section DirectCodeEval

/-- Step function for `prog3EvalCode`: on paired input `Nat.pair pCode n`, runs `runProg3Nat pCode n`
if `n` is a valid `encodeProg3` code (`(decodeProg3 n).isSome`), and plays `elseLeafNat pCode`
otherwise. -/
def prog3EvalStep (inp : ℕ) : ℕ :=
  let pCode := inp.unpair.1
  let n := inp.unpair.2
  match decodeProg3 n with
  | some q => runProg3Nat pCode (encodeProg3 q)
  | none => elseLeafNat pCode

theorem primrec_prog3EvalStep : Primrec prog3EvalStep := by
  unfold prog3EvalStep
  primrec_tac [primrec_decodeProg3, primrec₂_runProg3Nat, primrec_encodeProg3, primrec_elseLeafNat]

/-- Universal runner `Code` for `prog3EvalStep`. -/
noncomputable def prog3EvalRunner : Code :=
  Classical.choose (Code.exists_code.mp (Partrec.nat_iff.mp primrec_prog3EvalStep.to_comp.partrec))

theorem eval_prog3EvalRunner (inp : ℕ) :
    prog3EvalRunner.eval inp = Part.some (prog3EvalStep inp) :=
  congrFun (Classical.choose_spec
    (Code.exists_code.mp (Partrec.nat_iff.mp primrec_prog3EvalStep.to_comp.partrec))) inp

/-- Curried `Nat.Partrec.Code` compiler taking raw `encodeProg3` opponent codes as input. -/
noncomputable def prog3EvalCode (p : Prog3) : Code :=
  prog3EvalRunner.curry (encodeProg3 p)

theorem primrec_prog3EvalCode : Primrec prog3EvalCode := by
  unfold prog3EvalCode
  primrec_tac [primrec_encodeProg3]

theorem eval_prog3EvalCode (p : Prog3) (n : ℕ) :
    (prog3EvalCode p).eval n =
      Part.some (encodeAction3
        (match decodeProg3 n with
         | some q => runProg3 p q
         | none => elseLeaf p)) := by
  rw [prog3EvalCode, Code.eval_curry, eval_prog3EvalRunner]
  simp only [prog3EvalStep, Nat.unpair_pair]
  cases decodeProg3 n with
  | none => simp [elseLeafNat_encodeProg3]
  | some q => simp [runProg3Nat_encodeProg3]

@[simp] theorem eval_prog3EvalCode_encodeProg3 (p q : Prog3) :
    (prog3EvalCode p).eval (encodeProg3 q) = Part.some (encodeAction3 (runProg3 p q)) := by
  rw [eval_prog3EvalCode, decodeProg3_encodeProg3]

theorem eval_prog3EvalCode_dom (p : Prog3) (n : ℕ) : ((prog3EvalCode p).eval n).Dom := by
  rw [eval_prog3EvalCode]; trivial

end DirectCodeEval

/-! ### 5. Self-Verifying `Nat.Partrec.Code` Compiler (`prog3ToCode` via `Code.fixed_point₂`) -/

section CodeCompiler

/-- Extract `n` from `Code.const n` (`zero ↦ 0`, `succ.comp c ↦ extractConst c + 1`). -/
def extractConst (c : Code) : ℕ :=
  c.recOn 0 0 0 0
    (fun _ _ _ _ => 0)
    (fun a _ _ sb => if encode a = encode Code.succ then sb + 1 else 0)
    (fun _ _ _ _ => 0)
    (fun _ _ => 0)

@[simp] theorem extractConst_const (n : ℕ) : extractConst (Code.const n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if encode Code.succ = encode Code.succ then extractConst (Code.const n) + 1 else 0) =
      n + 1
    simp [ih]

theorem primrec_extractConst : Primrec extractConst := by
  unfold extractConst
  apply Code.primrec_recOn Primrec.id <;> primrec_tac

private def curryFold (c : Code) : Option ℕ × Option ℕ :=
  c.recOn (none, none) (none, none) (none, none) (none, none)
    (fun a b _ _ => (none, if encode b = encode Code.id then some (extractConst a) else none))
    (fun _ _ _ sb => (sb.2, none))
    (fun _ _ _ _ => (none, none))
    (fun _ _ => (none, none))

/-- Syntactically recover `n` from `Code.curry f n = f.comp (.pair (.const n) .id)`. -/
def extractCurryArg (c : Code) : Option ℕ := (curryFold c).1

@[simp] theorem extractCurryArg_curry (f : Code) (n : ℕ) : extractCurryArg (f.curry n) = some n := by
  simp [extractCurryArg, Code.curry, curryFold]

theorem primrec_extractCurryArg : Primrec extractCurryArg := by
  have hf : Primrec curryFold := by
    unfold curryFold
    apply Code.primrec_recOn Primrec.id <;> primrec_tac [primrec_extractConst]
  exact Primrec.fst.comp hf

/-- Anti-forgery `Prog3` source extractor parameterized by a runner `Code`:
accepts `oppCode` as `q : Prog3` **if and only if** `oppCode = runner.curry (encodeProg3 q)`. -/
def extractProg3For (runner oppCode : Code) : Option Prog3 :=
  match extractCurryArg oppCode with
  | none => none
  | some qCode =>
    match decodeProg3 qCode with
    | none => none
    | some q => if encode oppCode = encode (runner.curry (encodeProg3 q)) then some q else none

theorem primrec₂_extractProg3For : Primrec₂ extractProg3For := by
  unfold extractProg3For
  primrec_tac [primrec_extractCurryArg, primrec_decodeProg3, primrec_encodeProg3]

@[simp] theorem extractProg3For_curry_encodeProg3 (runner : Code) (q : Prog3) :
    extractProg3For runner (runner.curry (encodeProg3 q)) = some q := by
  simp [extractProg3For]

theorem extractProg3For_eq_some_iff (runner oppCode : Code) (q : Prog3) :
    extractProg3For runner oppCode = some q ↔ oppCode = runner.curry (encodeProg3 q) := by
  constructor
  · unfold extractProg3For
    cases extractCurryArg oppCode with
    | none => intro h; cases h
    | some qCode =>
      dsimp only
      cases decodeProg3 qCode with
      | none => intro h; cases h
      | some q' =>
        dsimp only
        split_ifs with heq
        · intro hs; obtain rfl := Option.some.inj hs; exact Encodable.encode_inj.mp heq
        · intro hs; cases hs
  · rintro rfl
    exact extractProg3For_curry_encodeProg3 runner q

/-- Self-referential universal step function for `Nat.Partrec.Code` open-source agents:
on `inp = Nat.pair pCode oppEnc`, decodes `oppCode := ofNat Code oppEnc`, verifies whether
`oppCode` is a genuine `selfRunner`-compiled `Prog3` program `q`, runs `runProg3Nat` if so,
and plays the cautious leaf `elseLeafNat pCode` against any uncertified Turing machine. -/
def universalRunnerStep (selfRunner : Code) (inp : ℕ) : ℕ :=
  let pCode := inp.unpair.1
  let oppCode := ofNat Code inp.unpair.2
  match extractProg3For selfRunner oppCode with
  | some q => runProg3Nat pCode (encodeProg3 q)
  | none => elseLeafNat pCode

theorem primrec₂_universalRunnerStep : Primrec₂ universalRunnerStep := by
  unfold universalRunnerStep
  primrec_tac [primrec₂_extractProg3For, primrec₂_runProg3Nat, primrec_encodeProg3,
    primrec_elseLeafNat]

/-- Fixed-point universal runner `Code` obtained from Kleene's second recursion theorem
(`Nat.Partrec.Code.fixed_point₂`). -/
noncomputable def universalRunner : Code :=
  Classical.choose (Code.fixed_point₂ primrec₂_universalRunnerStep.to_comp.partrec₂)

theorem eval_universalRunner (inp : ℕ) :
    universalRunner.eval inp = Part.some (universalRunnerStep universalRunner inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ primrec₂_universalRunnerStep.to_comp.partrec₂)) inp

/-- **Canonical `Nat.Partrec.Code` Compiler for `Prog3` Agents:**
compiles `p : Prog3` into a concrete, always-halting Turing machine taking `Encodable.encode opp`
(`opp : Code`) as input. -/
noncomputable def prog3ToCode (p : Prog3) : Code :=
  universalRunner.curry (encodeProg3 p)

theorem primrec_prog3ToCode : Primrec prog3ToCode := by
  unfold prog3ToCode
  primrec_tac [primrec_encodeProg3]

/-- Anti-forgery extractor recovering `q : Prog3` from any `oppCode : Code`. -/
noncomputable def extractProg3 (oppCode : Code) : Option Prog3 :=
  extractProg3For universalRunner oppCode

theorem primrec_extractProg3 : Primrec extractProg3 := by
  unfold extractProg3
  primrec_tac [primrec₂_extractProg3For]

@[simp] theorem extractProg3_prog3ToCode (q : Prog3) :
    extractProg3 (prog3ToCode q) = some q :=
  extractProg3For_curry_encodeProg3 universalRunner q

/-- **Exact Anti-Forgery Characterization:** `extractProg3 oppCode = some q` holds **if and only if**
`oppCode` is literally `prog3ToCode q`. -/
theorem extractProg3_eq_some_iff (oppCode : Code) (q : Prog3) :
    extractProg3 oppCode = some q ↔ oppCode = prog3ToCode q :=
  extractProg3For_eq_some_iff universalRunner oppCode q

/-- `prog3ToCode` is injective: distinct `Prog3` ASTs compile to distinct `Nat.Partrec.Code`s. -/
theorem prog3ToCode_injective : Function.Injective prog3ToCode := fun p q h => by
  have h1 := congrArg extractProg3 h
  rwa [extractProg3_prog3ToCode, extractProg3_prog3ToCode, Option.some.injEq] at h1

theorem eval_prog3EvalCode_injective : Function.Injective prog3EvalCode := fun p q h => by
  have h1 := congrArg extractCurryArg h
  simp only [prog3EvalCode, extractCurryArg_curry, Option.some.injEq] at h1
  exact encodeProg3_injective h1

/-- Exact evaluation of `prog3ToCode p` on the Gödel code `encode opp` of **any** `opp : Code`. -/
theorem eval_prog3ToCode (p : Prog3) (opp : Code) :
    (prog3ToCode p).eval (encode opp) =
      Part.some (encodeAction3
        (match extractProg3 opp with
         | some q => runProg3 p q
         | none => elseLeaf p)) := by
  rw [prog3ToCode, Code.eval_curry, eval_universalRunner]
  simp only [universalRunnerStep, Nat.unpair_pair, ofNat_encode]
  change Part.some (match extractProg3 opp with
    | some q => runProg3Nat (encodeProg3 p) (encodeProg3 q)
    | none => elseLeafNat (encodeProg3 p)) = _
  cases extractProg3 opp with
  | none => simp [elseLeafNat_encodeProg3]
  | some q => simp [runProg3Nat_encodeProg3]

/-- On any compiled `Prog3` opponent `prog3ToCode q`, `prog3ToCode p` halts with `runProg3 p q`. -/
@[simp] theorem eval_prog3ToCode_prog3ToCode (p q : Prog3) :
    (prog3ToCode p).eval (encode (prog3ToCode q)) =
      Part.some (encodeAction3 (runProg3 p q)) := by
  rw [eval_prog3ToCode, extractProg3_prog3ToCode]

/-- On any `Code` outside `Set.range prog3ToCode`, `prog3ToCode p` halts with `elseLeaf p`. -/
theorem eval_prog3ToCode_outside (p : Prog3) {opp : Code} (h : extractProg3 opp = none) :
    (prog3ToCode p).eval (encode opp) = Part.some (encodeAction3 (elseLeaf p)) := by
  rw [eval_prog3ToCode, h]

/-- `prog3ToCode p` is a **total** Turing machine: it halts on **every** natural number `n : ℕ`. -/
theorem eval_prog3ToCode_dom (p : Prog3) (n : ℕ) : ((prog3ToCode p).eval n).Dom := by
  have hn : n = encode (ofNat Code n) := (encode_ofNat n).symm
  rw [hn, eval_prog3ToCode]
  trivial

/-- Partial-recursive 2-player open-source match outcome on `Nat.Partrec.Code`:
each machine receives the Mathlib Gödel number `Encodable.encode` of its opponent and returns an
encoded `Action3` (`0 = C, 1 = D, ≥ 2 = E`). -/
def codeOutcome (M₁ M₂ : Code) : Part (Action3 × Action3) :=
  (M₁.eval (encode M₂)).bind fun n₁ =>
  (M₂.eval (encode M₁)).map fun n₂ =>
    (decodeAction3 n₁, decodeAction3 n₂)

@[simp] theorem codeOutcome_prog3ToCode (p q : Prog3) :
    codeOutcome (prog3ToCode p) (prog3ToCode q) = Part.some (outcomePA p q) := by
  simp [codeOutcome, outcomePA]

/-- Semantics-preserving syntactic `Code` wrapper (`Code.comp Code.id c`): changes the outer AST
while computing the exact same partial function `c.eval` on every input `x : ℕ`. -/
def padCode (c : Code) : Code := Code.comp Code.id c

theorem padCode_ne (c : Code) : padCode c ≠ c := by
  intro h
  have hsz : sizeOf (padCode c) = sizeOf c := congrArg sizeOf h
  rw [padCode, Code.comp.sizeOf_spec] at hsz
  omega

@[simp] theorem padCode_eval (c : Code) (x : ℕ) : (padCode c).eval x = c.eval x := by
  have hid : Code.id.eval = Part.some := funext fun y => by
    simp [Code.id, Code.eval, Seq.seq]
  rw [padCode, Code.eval, hid]
  change (c.eval x).bind Part.some = c.eval x
  apply Part.ext
  intro z
  constructor
  · intro h
    obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.mp h
    rwa [Part.mem_some_iff.mp hz]
  · intro hz
    exact Part.mem_bind_iff.mpr ⟨z, hz, Part.mem_some z⟩

theorem padCode_eval_eq (c : Code) : (padCode c).eval = c.eval :=
  funext (padCode_eval c)

@[simp] theorem extractCurryArg_padCode_curry (f : Code) (n : ℕ) :
    extractCurryArg (padCode (f.curry n)) = none := rfl

/-- Syntactic wrapper rejection: wrapping any `prog3ToCode p` in `padCode` places it outside
`Set.range prog3ToCode`, so `extractProg3` returns `none`. -/
@[simp] theorem extractProg3_padCode_prog3ToCode (p : Prog3) :
    extractProg3 (padCode (prog3ToCode p)) = none := rfl

@[simp] theorem codeOutcome_prog3ToCode_padCode (p q : Prog3) :
    codeOutcome (prog3ToCode p) (padCode (prog3ToCode q)) =
      Part.some (elseLeaf p, runProg3 q p) := by
  simp [codeOutcome, eval_prog3ToCode_outside p (extractProg3_padCode_prog3ToCode q)]

@[simp] theorem codeOutcome_padCode_prog3ToCode (p q : Prog3) :
    codeOutcome (padCode (prog3ToCode p)) (prog3ToCode q) =
      Part.some (runProg3 p q, elseLeaf q) := by
  simp [codeOutcome, eval_prog3ToCode_outside q (extractProg3_padCode_prog3ToCode p)]

@[simp] theorem codeOutcome_padCode_padCode (p q : Prog3) :
    codeOutcome (padCode (prog3ToCode p)) (padCode (prog3ToCode q)) =
      Part.some (elseLeaf p, elseLeaf q) := by
  simp [codeOutcome, eval_prog3ToCode_outside p (extractProg3_padCode_prog3ToCode q),
    eval_prog3ToCode_outside q (extractProg3_padCode_prog3ToCode p)]

end CodeCompiler

/-! ### 6. Concrete `Nat.Partrec.Code` Agents, Open Problem 10, and Universal Unexploitability -/

section OpenProblem10Code

/-- Concrete `Nat.Partrec.Code` realization of `DUPOC(k)`. -/
noncomputable def dupocCode (k : ℕ) : Code := prog3ToCode (dupocPA k)

/-- Concrete `Nat.Partrec.Code` realization of `EUPOD(k)`. -/
noncomputable def eupodCode (k : ℕ) : Code := prog3ToCode (eupodPA k)

/-- Concrete `Nat.Partrec.Code` realization of `CUPOD(k)`. -/
noncomputable def cupodCode (k : ℕ) : Code := prog3ToCode (cupodPA k)

/-- Concrete `Nat.Partrec.Code` realization of single-theory `NaiveCDEBot(k)`. -/
noncomputable def naiveCDECode (k : ℕ) : Code := prog3ToCode (naiveCDEPA k)

/-- Concrete `Nat.Partrec.Code` realization of opponent-searching `StratifiedCDEBot(k)`. -/
noncomputable def stratifiedCDECode (k : ℕ) : Code := prog3ToCode (stratifiedCDEPA k)

/-- Concrete `Nat.Partrec.Code` realization of outcome-searching `OutcomeCDEBot(k)`. -/
noncomputable def outcomeCDECode (k : ℕ) : Code := prog3ToCode (outcomeCDEPA k)

/-- Concrete `Nat.Partrec.Code` realization of single-theory staggered `StaggeredCDEBot(b1, k)`. -/
noncomputable def staggeredCDECode (b1 : ℕ → ℕ) (k : ℕ) : Code :=
  prog3ToCode (staggeredCDEPA b1 k)

/-- Concrete `Nat.Partrec.Code` realization of single-theory outcome-searching
`StaggeredOutcomeCDEBot(b1, k)`. -/
noncomputable def staggeredOutcomeCDECode (b1 : ℕ → ℕ) (k : ℕ) : Code :=
  prog3ToCode (staggeredOutcomeCDEPA b1 k)

private lemma primrec_eupodPA : Primrec eupodPA := by
  unfold eupodPA
  primrec_tac [primrec_prog3_searchPA, primrec_prog3_const]

private lemma primrec_outcomeCDEPA : Primrec outcomeCDEPA := by
  unfold outcomeCDEPA
  primrec_tac [primrec_prog3_searchISigma1, primrec_prog3_searchPA, primrec_prog3_const]

theorem primrec_benchmark_codes :
    Primrec dupocCode ∧ Primrec eupodCode ∧ Primrec cupodCode ∧
    Primrec naiveCDECode ∧ Primrec stratifiedCDECode ∧ Primrec outcomeCDECode := by
  refine ⟨?_, primrec_prog3ToCode.comp primrec_eupodPA, ?_, ?_, ?_,
    primrec_prog3ToCode.comp primrec_outcomeCDEPA⟩
  · unfold dupocCode dupocPA
    primrec_tac [primrec_prog3ToCode, primrec_prog3_searchPA, primrec_prog3_const]
  · unfold cupodCode cupodPA
    primrec_tac [primrec_prog3ToCode, primrec_prog3_searchPA, primrec_prog3_const]
  · unfold naiveCDECode naiveCDEPA
    primrec_tac [primrec_prog3ToCode, primrec_prog3_searchPA, primrec_prog3_const, primrec_eupodPA]
  · unfold stratifiedCDECode stratifiedCDEPA
    primrec_tac [primrec_prog3ToCode, primrec_prog3_searchISigma1, primrec_prog3_const,
      primrec_eupodPA]

/-- Binary logarithm `Nat.log2 : ℕ → ℕ` is primitive recursive. -/
theorem primrec_log2 : Primrec Nat.log2 := by
  have hrel : PrimrecRel fun k l : ℕ => 2 ^ l ≤ k :=
    Primrec.nat_le.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  refine (Primrec.nat_findGreatest Primrec.id hrel).of_eq fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp
  · have hpow : 2 ^ k.log2 ≤ k := not_lt.mp (mt (Nat.log2_lt hk).mpr (Nat.lt_irrefl _))
    refine (Nat.findGreatest_eq_iff).mpr ⟨?_, fun _ => hpow, fun j hj _ => ?_⟩
    · dsimp only [id]
      have hlt : k.log2 < 2 ^ k.log2 := Nat.lt_two_pow_self
      omega
    · exact not_le.mpr ((Nat.log2_lt hk).mp hj)

/-- Canonical polylogarithmic Branch-1 budget `k ↦ (Nat.log2 k + 1) ^ D` is primitive recursive. -/
theorem primrec_polyLogBudget (D : ℕ) : Primrec (fun k : ℕ => (Nat.log2 k + 1) ^ D) := by
  primrec_tac [primrec_log2]

theorem primrec_staggeredOutcomeCDEPA {b1 : ℕ → ℕ} (hb1 : Primrec b1) :
    Primrec (staggeredOutcomeCDEPA b1) := by
  unfold staggeredOutcomeCDEPA
  primrec_tac [hb1, primrec_prog3_searchPA, primrec_prog3_const]

theorem primrec_staggeredCDEPA {b1 : ℕ → ℕ} (hb1 : Primrec b1) :
    Primrec (staggeredCDEPA b1) := by
  unfold staggeredCDEPA
  primrec_tac [hb1, primrec_prog3_searchPA, primrec_prog3_const]

theorem primrec_staggeredOutcomeCDECode {b1 : ℕ → ℕ} (hb1 : Primrec b1) :
    Primrec (staggeredOutcomeCDECode b1) :=
  primrec_prog3ToCode.comp (primrec_staggeredOutcomeCDEPA hb1)

theorem primrec_staggeredCDECode {b1 : ℕ → ℕ} (hb1 : Primrec b1) :
    Primrec (staggeredCDECode b1) :=
  primrec_prog3ToCode.comp (primrec_staggeredCDEPA hb1)

/-- Uniform primitive recursiveness of both staggered `Nat.Partrec.Code` families along every
polylogarithmic Branch-1 schedule `k ↦ (Nat.log2 k + 1) ^ D`. -/
theorem primrec_staggeredCode_polyLog (D : ℕ) :
    Primrec (staggeredOutcomeCDECode (fun k => (Nat.log2 k + 1) ^ D)) ∧
    Primrec (staggeredCDECode (fun k => (Nat.log2 k + 1) ^ D)) :=
  ⟨primrec_staggeredOutcomeCDECode (primrec_polyLogBudget D),
   primrec_staggeredCDECode (primrec_polyLogBudget D)⟩

/-- Generic lifting of `Prog3` unexploitability + `.E` fallback to **all** `opp : Nat.Partrec.Code`
(including non-halting and adversarial Turing machines outside `Prog3`). -/
private theorem unexploitable_prog3ToCode_of_prog3 (p : Prog3)
    (helse : elseLeaf p = .E)
    (hunexp : ∀ q : Prog3,
      (runProg3 p q = .C → runProg3 q p = .C) ∧
      (runProg3 p q = .D → runProg3 q p = .D) ∧
      0 ≤ (epdPayoff (runProg3 p q) (runProg3 q p)).1)
    (opp : Code) :
    ((prog3ToCode p).eval (encode opp)).Dom ∧
    ((prog3ToCode p).eval (encode opp) = Part.some (encodeAction3 .C) →
      opp.eval (encode (prog3ToCode p)) = Part.some (encodeAction3 .C)) ∧
    ((prog3ToCode p).eval (encode opp) = Part.some (encodeAction3 .D) →
      opp.eval (encode (prog3ToCode p)) = Part.some (encodeAction3 .D)) ∧
    (¬ (opp.eval (encode (prog3ToCode p))).Dom →
      (prog3ToCode p).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
    (∀ a b : Action3, (a, b) ∈ codeOutcome (prog3ToCode p) opp →
      (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1) := by
  refine ⟨eval_prog3ToCode_dom p (encode opp), ?_, ?_, ?_, ?_⟩
  · intro hC
    rw [eval_prog3ToCode] at hC
    have hact := encodeAction3_injective (Part.some_inj.mp hC)
    cases hex : extractProg3 opp with
    | none =>
      rw [hex, helse] at hact; cases hact
    | some q =>
      rw [hex] at hact
      obtain rfl := (extractProg3_eq_some_iff opp q).mp hex
      rw [eval_prog3ToCode_prog3ToCode, (hunexp q).1 hact]
  · intro hD
    rw [eval_prog3ToCode] at hD
    have hact := encodeAction3_injective (Part.some_inj.mp hD)
    cases hex : extractProg3 opp with
    | none =>
      rw [hex, helse] at hact; cases hact
    | some q =>
      rw [hex] at hact
      obtain rfl := (extractProg3_eq_some_iff opp q).mp hex
      rw [eval_prog3ToCode_prog3ToCode, (hunexp q).2.1 hact]
  · intro hdiv
    cases hex : extractProg3 opp with
    | none =>
      rw [eval_prog3ToCode_outside p hex, helse]
    | some q =>
      obtain rfl := (extractProg3_eq_some_iff opp q).mp hex
      exact False.elim (hdiv (eval_prog3ToCode_dom q _))
  · intro a b hmem
    simp only [codeOutcome, Part.mem_bind_iff, Part.mem_map_iff] at hmem
    obtain ⟨n₁, hn₁, n₂, hn₂, hab⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    rw [eval_prog3ToCode] at hn₁
    obtain rfl := Part.mem_some_iff.mp hn₁
    rw [decodeAction3_encode]
    cases hex : extractProg3 opp with
    | none =>
      dsimp only
      rw [helse]
      cases decodeAction3 n₂ <;> decide
    | some q =>
      obtain rfl := (extractProg3_eq_some_iff opp q).mp hex
      rw [eval_prog3ToCode_prog3ToCode] at hn₂
      obtain rfl := Part.mem_some_iff.mp hn₂
      rw [decodeAction3_encode]
      exact hunexp q

/-- **Universal `Code` Unexploitability of `outcomeCDECode k`:**
against **every** Turing machine `opp : Nat.Partrec.Code` (halting or non-halting, inside or
outside `Prog3`), `outcomeCDECode k`:
1. always halts on `encode opp`;
2. cooperates only if `opp` halts on `encode (outcomeCDECode k)` and cooperates;
3. defects only if `opp` halts on `encode (outcomeCDECode k)` and defects;
4. plays `.E` whenever `opp` diverges on `encode (outcomeCDECode k)`;
5. achieves non-negative payoff `0 ≤ (epdPayoff a b).1` in every halting encounter. -/
theorem outcomeCDECode_unexploitable (k : ℕ) (opp : Code) :
    ((outcomeCDECode k).eval (encode opp)).Dom ∧
    ((outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .C) →
      opp.eval (encode (outcomeCDECode k)) = Part.some (encodeAction3 .C)) ∧
    ((outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .D) →
      opp.eval (encode (outcomeCDECode k)) = Part.some (encodeAction3 .D)) ∧
    (¬ (opp.eval (encode (outcomeCDECode k))).Dom →
      (outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
    (∀ a b : Action3, (a, b) ∈ codeOutcome (outcomeCDECode k) opp →
      (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1) :=
  unexploitable_prog3ToCode_of_prog3 (outcomeCDEPA k) rfl (outcomeCDEPA_unexploitable k) opp

/-- **Universal `Code` Unexploitability of `stratifiedCDECode k`:**
against **every** Turing machine `opp : Nat.Partrec.Code` (halting or non-halting). -/
theorem stratifiedCDECode_unexploitable (k : ℕ) (opp : Code) :
    ((stratifiedCDECode k).eval (encode opp)).Dom ∧
    ((stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .C) →
      opp.eval (encode (stratifiedCDECode k)) = Part.some (encodeAction3 .C)) ∧
    ((stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .D) →
      opp.eval (encode (stratifiedCDECode k)) = Part.some (encodeAction3 .D)) ∧
    (¬ (opp.eval (encode (stratifiedCDECode k))).Dom →
      (stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
    (∀ a b : Action3, (a, b) ∈ codeOutcome (stratifiedCDECode k) opp →
      (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1) :=
  unexploitable_prog3ToCode_of_prog3 (stratifiedCDEPA k) rfl (stratifiedCDEPA_unexploitable k) opp

/-- **Critch–Dennis–Russell Open Problem 10 on `Nat.Partrec.Code` (`outcomeCDECode`):**
there exists `k_hat : ℕ` such that for all `k ≥ k_hat`, the concrete Turing machine
`outcomeCDECode k : Nat.Partrec.Code` halts in:
* `(C, C)` with `dupocCode k`,
* `(D, D)` with `eupodCode k`,
* `(C, C)` in self-play, and
* satisfies universal unexploitability against **every** `opp : Nat.Partrec.Code`! -/
theorem outcomeCDECode_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      codeOutcome (outcomeCDECode k) (dupocCode k) = Part.some (.C, .C) ∧
      codeOutcome (outcomeCDECode k) (eupodCode k) = Part.some (.D, .D) ∧
      codeOutcome (outcomeCDECode k) (outcomeCDECode k) = Part.some (.C, .C) ∧
      (∀ opp : Code,
        ((outcomeCDECode k).eval (encode opp)).Dom ∧
        ((outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .C) →
          opp.eval (encode (outcomeCDECode k)) = Part.some (encodeAction3 .C)) ∧
        ((outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .D) →
          opp.eval (encode (outcomeCDECode k)) = Part.some (encodeAction3 .D)) ∧
        (¬ (opp.eval (encode (outcomeCDECode k))).Dom →
          (outcomeCDECode k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
        (∀ a b : Action3, (a, b) ∈ codeOutcome (outcomeCDECode k) opp →
          (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1)) := by
  obtain ⟨k_hat, hk⟩ := outcomeCDEPA_open_problem_10
  refine ⟨k_hat, fun k hle => ?_⟩
  obtain ⟨hdup, heup, hself, _⟩ := hk k hle
  refine ⟨?_, ?_, ?_, outcomeCDECode_unexploitable k⟩
  · simp only [outcomeCDECode, dupocCode, codeOutcome_prog3ToCode, hdup]
  · simp only [outcomeCDECode, eupodCode, codeOutcome_prog3ToCode, heup]
  · simp only [outcomeCDECode, codeOutcome_prog3ToCode, hself]

/-- **Critch–Dennis–Russell Open Problem 10 on `Nat.Partrec.Code` (`stratifiedCDECode`):**
opponent-searching `stratifiedCDECode k : Nat.Partrec.Code` likewise achieves `(C, C)` with
`dupocCode k`, `(D, D)` with `eupodCode k`, `(C, C)` in self-play, and universal unexploitability
against **every** `opp : Nat.Partrec.Code` for all `k ≥ k_hat`. -/
theorem stratifiedCDECode_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      codeOutcome (stratifiedCDECode k) (dupocCode k) = Part.some (.C, .C) ∧
      codeOutcome (stratifiedCDECode k) (eupodCode k) = Part.some (.D, .D) ∧
      codeOutcome (stratifiedCDECode k) (stratifiedCDECode k) = Part.some (.C, .C) ∧
      (∀ opp : Code,
        ((stratifiedCDECode k).eval (encode opp)).Dom ∧
        ((stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .C) →
          opp.eval (encode (stratifiedCDECode k)) = Part.some (encodeAction3 .C)) ∧
        ((stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .D) →
          opp.eval (encode (stratifiedCDECode k)) = Part.some (encodeAction3 .D)) ∧
        (¬ (opp.eval (encode (stratifiedCDECode k))).Dom →
          (stratifiedCDECode k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
        (∀ a b : Action3, (a, b) ∈ codeOutcome (stratifiedCDECode k) opp →
          (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1)) := by
  obtain ⟨k_hat, hk⟩ := stratifiedCDEPA_open_problem_10
  refine ⟨k_hat, fun k hle => ?_⟩
  obtain ⟨hdup, heup, hself, _⟩ := hk k hle
  refine ⟨?_, ?_, ?_, stratifiedCDECode_unexploitable k⟩
  · simp only [stratifiedCDECode, dupocCode, codeOutcome_prog3ToCode, hdup]
  · simp only [stratifiedCDECode, eupodCode, codeOutcome_prog3ToCode, heup]
  · simp only [stratifiedCDECode, codeOutcome_prog3ToCode, hself]

/-- `dupocCode k` cooperates with itself in `(C, C)` for all sufficiently large `k`. -/
theorem dupocCode_self_outcome :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      codeOutcome (dupocCode k) (dupocCode k) = Part.some (.C, .C) := by
  obtain ⟨k_hat, hk⟩ := dupocPA_self_outcome
  exact ⟨k_hat, fun k hle => by simp [dupocCode, hk k hle]⟩

/-- `eupodCode k` reaches `(D, D)` with itself for all sufficiently large `k`. -/
theorem eupodCode_self_outcome :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      codeOutcome (eupodCode k) (eupodCode k) = Part.some (.D, .D) := by
  obtain ⟨k_hat, hk⟩ := eupodPA_self_outcome
  exact ⟨k_hat, fun k hle => by simp [eupodCode, hk k hle]⟩

/-- **Critch–Dennis–Russell Theorem 3.4 on `Nat.Partrec.Code` (`cupodCode_self_outcome`):**
against **every** `opp : Code` (halting or non-halting), `cupodCode k` always halts, never
encroaches, and defects only if `opp` halts and defects against it — yet two `cupodCode k`
machines reach mutual defection `Part.some (.D, .D)` for all sufficiently large `k`. -/
theorem cupodCode_self_outcome :
    (∀ (k : ℕ) (opp : Code),
      ((cupodCode k).eval (encode opp)).Dom ∧
      (cupodCode k).eval (encode opp) ≠ Part.some (encodeAction3 .E) ∧
      ((cupodCode k).eval (encode opp) = Part.some (encodeAction3 .D) →
        opp.eval (encode (cupodCode k)) = Part.some (encodeAction3 .D))) ∧
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      codeOutcome (cupodCode k) (cupodCode k) = Part.some (.D, .D) := by
  obtain ⟨hnev, k_hat, hk⟩ := cupodPA_self_outcome
  refine ⟨fun k opp => ⟨eval_prog3ToCode_dom _ _, ?_, ?_⟩,
    k_hat, fun k hle => by simp [cupodCode, hk k hle]⟩
  · intro hE
    rw [cupodCode, eval_prog3ToCode] at hE
    have hact := encodeAction3_injective (Part.some_inj.mp hE)
    cases hex : extractProg3 opp with
    | none => rw [hex] at hact; cases hact
    | some q => rw [hex] at hact; exact (hnev k q).1 hact
  · intro hD
    rw [cupodCode, eval_prog3ToCode] at hD
    have hact := encodeAction3_injective (Part.some_inj.mp hD)
    cases hex : extractProg3 opp with
    | none => rw [hex] at hact; cases hact
    | some q =>
      rw [hex] at hact
      obtain rfl := (extractProg3_eq_some_iff opp q).mp hex
      rw [cupodCode, eval_prog3ToCode_prog3ToCode, (hnev k q).2 hact]

/-- **Part I Consistency Hinge on `Nat.Partrec.Code` (`naiveCDECode_reduces_to_conPA`):**
if single-theory `naiveCDECode k` reaches `(D, D)` with `eupodCode k`, then `𝗣𝗔` proves its own
bounded consistency up to length `k` within length `k + g k` (`g` polylogarithmic). -/
theorem naiveCDECode_reduces_to_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      codeOutcome (naiveCDECode k) (eupodCode k) = Part.some (.D, .D) →
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = true := by
  obtain ⟨g, hg, hcon⟩ := naiveCDEPA_reduces_to_conPA
  refine ⟨g, hg, fun k hout => hcon k ?_⟩
  simp only [naiveCDECode, eupodCode, codeOutcome_prog3ToCode, Part.some_inj] at hout
  exact hout

/-- **Part I Stall Corollary on `Nat.Partrec.Code` (`naiveCDECode_stalls_without_short_conPA`):**
whenever `𝗣𝗔` has no length-`(k + g k)` proof of `∼ boxPA k ⊥`, equal-budget `naiveCDECode k` and
`eupodCode k` both halt in mutual encroachment `Part.some (.E, .E)`. -/
theorem naiveCDECode_stalls_without_short_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = false →
      codeOutcome (naiveCDECode k) (eupodCode k) = Part.some (.E, .E) := by
  obtain ⟨g, hg, hstall⟩ := naiveCDEPA_stalls_without_short_conPA
  exact ⟨g, hg, fun k hno => by simp [naiveCDECode, eupodCode, hstall k hno]⟩

/-- **Universal `Code` Unexploitability of `staggeredOutcomeCDECode b1 k`:**
against **every** `opp : Nat.Partrec.Code` (halting or non-halting). -/
theorem staggeredOutcomeCDECode_unexploitable (b1 : ℕ → ℕ) (k : ℕ) (opp : Code) :
    ((staggeredOutcomeCDECode b1 k).eval (encode opp)).Dom ∧
    ((staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .C) →
      opp.eval (encode (staggeredOutcomeCDECode b1 k)) = Part.some (encodeAction3 .C)) ∧
    ((staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .D) →
      opp.eval (encode (staggeredOutcomeCDECode b1 k)) = Part.some (encodeAction3 .D)) ∧
    (¬ (opp.eval (encode (staggeredOutcomeCDECode b1 k))).Dom →
      (staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
    (∀ a b : Action3, (a, b) ∈ codeOutcome (staggeredOutcomeCDECode b1 k) opp →
      (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1) :=
  unexploitable_prog3ToCode_of_prog3 (staggeredOutcomeCDEPA b1 k) rfl
    (staggeredOutcomeCDEPA_unexploitable b1 k) opp

/-- **Universal `Code` Unexploitability of `staggeredCDECode b1 k`:**
against **every** `opp : Nat.Partrec.Code` (halting or non-halting). -/
theorem staggeredCDECode_unexploitable (b1 : ℕ → ℕ) (k : ℕ) (opp : Code) :
    ((staggeredCDECode b1 k).eval (encode opp)).Dom ∧
    ((staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .C) →
      opp.eval (encode (staggeredCDECode b1 k)) = Part.some (encodeAction3 .C)) ∧
    ((staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .D) →
      opp.eval (encode (staggeredCDECode b1 k)) = Part.some (encodeAction3 .D)) ∧
    (¬ (opp.eval (encode (staggeredCDECode b1 k))).Dom →
      (staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
    (∀ a b : Action3, (a, b) ∈ codeOutcome (staggeredCDECode b1 k) opp →
      (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1) :=
  unexploitable_prog3ToCode_of_prog3 (staggeredCDEPA b1 k) rfl
    (staggeredCDEPA_unexploitable b1 k) opp

/-- **Part III Single-Theory Staggered Open Problem 10 on `Nat.Partrec.Code`
(`staggeredOutcomeCDECode_open_problem_10`):**
under `PudlakConPA`, there exists a uniform primitive-recursive polylogarithmic monomial Branch-1
schedule `b1 : ℕ → ℕ` (`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence `PolyBdd Nat.log2 b1`
and `Primrec (staggeredOutcomeCDECode b1)`) such that the pure single-checker
`staggeredOutcomeCDECode b1 k : Code` halts in `(C, C)` with `dupocCode k`, `(D, D)` with
`eupodCode k`, `(C, C)` in self-play, and satisfies universal unexploitability against **every**
`opp : Nat.Partrec.Code` for all `k ≥ k_hat`. -/
theorem staggeredOutcomeCDECode_open_problem_10 (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      Primrec (staggeredOutcomeCDECode b1) ∧ ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        codeOutcome (staggeredOutcomeCDECode b1 k) (dupocCode k) = Part.some (.C, .C) ∧
        codeOutcome (staggeredOutcomeCDECode b1 k) (eupodCode k) = Part.some (.D, .D) ∧
        codeOutcome (staggeredOutcomeCDECode b1 k) (staggeredOutcomeCDECode b1 k) =
          Part.some (.C, .C) ∧
        (∀ opp : Code,
          ((staggeredOutcomeCDECode b1 k).eval (encode opp)).Dom ∧
          ((staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .C) →
            opp.eval (encode (staggeredOutcomeCDECode b1 k)) = Part.some (encodeAction3 .C)) ∧
          ((staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .D) →
            opp.eval (encode (staggeredOutcomeCDECode b1 k)) = Part.some (encodeAction3 .D)) ∧
          (¬ (opp.eval (encode (staggeredOutcomeCDECode b1 k))).Dom →
            (staggeredOutcomeCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
          (∀ a b : Action3, (a, b) ∈ codeOutcome (staggeredOutcomeCDECode b1 k) opp →
            (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1)) := by
  obtain ⟨b1, hD, hb1, k_hat, hk⟩ := staggeredOutcomeCDEPA_open_problem_10 hPudlak
  have hprim : Primrec (staggeredOutcomeCDECode b1) := by
    obtain ⟨D, rfl⟩ := hD
    exact (primrec_staggeredCode_polyLog D).1
  refine ⟨b1, hD, hb1, hprim, k_hat, fun k hle => ?_⟩
  obtain ⟨hdup, heup, hself, _⟩ := hk k hle
  refine ⟨?_, ?_, ?_, staggeredOutcomeCDECode_unexploitable b1 k⟩
  · simp only [staggeredOutcomeCDECode, dupocCode, codeOutcome_prog3ToCode, hdup]
  · simp only [staggeredOutcomeCDECode, eupodCode, codeOutcome_prog3ToCode, heup]
  · simp only [staggeredOutcomeCDECode, codeOutcome_prog3ToCode, hself]

/-- **Part III Opponent-Searching Staggered Open Problem 10 on `Nat.Partrec.Code`
(`staggeredCDECode_open_problem_10`):**
under `PudlakConPA`, there exists a uniform primitive-recursive polylogarithmic monomial Branch-1
schedule `b1 : ℕ → ℕ` (`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence `PolyBdd Nat.log2 b1`
and `Primrec (staggeredCDECode b1)`) such that `staggeredCDECode b1 k : Code` achieves `(C, C)`
with `dupocCode k`, `(D, D)` with `eupodCode k`, `(C, C)` in self-play, and universal
unexploitability against **every** `opp : Nat.Partrec.Code` for all `k ≥ k_hat`. -/
theorem staggeredCDECode_open_problem_10 (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      Primrec (staggeredCDECode b1) ∧ ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        codeOutcome (staggeredCDECode b1 k) (dupocCode k) = Part.some (.C, .C) ∧
        codeOutcome (staggeredCDECode b1 k) (eupodCode k) = Part.some (.D, .D) ∧
        codeOutcome (staggeredCDECode b1 k) (staggeredCDECode b1 k) = Part.some (.C, .C) ∧
        (∀ opp : Code,
          ((staggeredCDECode b1 k).eval (encode opp)).Dom ∧
          ((staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .C) →
            opp.eval (encode (staggeredCDECode b1 k)) = Part.some (encodeAction3 .C)) ∧
          ((staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .D) →
            opp.eval (encode (staggeredCDECode b1 k)) = Part.some (encodeAction3 .D)) ∧
          (¬ (opp.eval (encode (staggeredCDECode b1 k))).Dom →
            (staggeredCDECode b1 k).eval (encode opp) = Part.some (encodeAction3 .E)) ∧
          (∀ a b : Action3, (a, b) ∈ codeOutcome (staggeredCDECode b1 k) opp →
            (a = .C → b = .C) ∧ (a = .D → b = .D) ∧ 0 ≤ (epdPayoff a b).1)) := by
  obtain ⟨b1, hD, hb1, k_hat, hk⟩ := staggeredCDEPA_open_problem_10 hPudlak
  have hprim : Primrec (staggeredCDECode b1) := by
    obtain ⟨D, rfl⟩ := hD
    exact (primrec_staggeredCode_polyLog D).2
  refine ⟨b1, hD, hb1, hprim, k_hat, fun k hle => ?_⟩
  obtain ⟨hdup, heup, hself, _⟩ := hk k hle
  refine ⟨?_, ?_, ?_, staggeredCDECode_unexploitable b1 k⟩
  · simp only [staggeredCDECode, dupocCode, codeOutcome_prog3ToCode, hdup]
  · simp only [staggeredCDECode, eupodCode, codeOutcome_prog3ToCode, heup]
  · simp only [staggeredCDECode, codeOutcome_prog3ToCode, hself]

/-! #### Syntactic Wrapper Fragility (`padCode`) & Architectural Weld to `ZKProgramEquilibrium`

Because `extractProg3 oppCode = some q ↔ oppCode = prog3ToCode q`, `prog3ToCode` is a **verified
interpreter embedding of the `Prog3` open-source sublanguage into `Nat.Partrec.Code`**, rather than
a Kleene-$T$ proof search over arbitrary `Code` ASTs. Unpadded `outcomeCDECode k` and
`stratifiedCDECode k` retain universal minimax safety (`0 ≤ payoff`) against **all** `opp : Code`,
yet syntactic source equality is fragile under semantics-preserving compilation (`padCode`):

1. **Compiler-pass collapse (`padCode_compiler_fragility`):** Applying `padCode` to both agents
   preserves each machine's input-output function (`(padCode c).eval = c.eval`), yet collapses
   `(outcomeCDECode k, dupocCode k)` from `(C, C)` to `(E, D)` and `(dupocCode k, dupocCode k)` from
   `(C, C)` to `(D, D)` for every `k : ℕ`.
2. **Unilateral wrapper asymmetry (`padCode_zero_budget_fragility`, `padCode_asymptotic_fragility`):**
   Wrapping only `dupocCode k` gives `extractProg3 (padCode (dupocCode k)) = none`, yielding
   `(E, D)` and `(D, D)` at `k = 0`, and collapsing asymptotic `(C, C)` cooperation to `(E, C)` and
   `(D, C)` for `k ≥ k_hat` (while wrapping `outcomeCDECode k` itself exposes it to `(C, E)` against
   unpadded `outcomeCDECode k`, since its internal `Prog3` quine still names unpadded
   `outcomeCDEPA k`).

In `SOA.Agency.Translucency.ZKProgramEquilibrium`, replacing raw AST inspection with **behavioral
zero-knowledge receipts** restores full invariance under `padCode` while preserving translucency. -/

@[simp] theorem extractProg3_padCode_dupocCode (k : ℕ) :
    extractProg3 (padCode (dupocCode k)) = none := rfl

@[simp] theorem extractProg3_padCode_outcomeCDECode (k : ℕ) :
    extractProg3 (padCode (outcomeCDECode k)) = none := rfl

/-- **Bilateral Compiler-Pass Fragility (`padCode_compiler_fragility`):**
compiling open-source `Code` agents through the semantics-preserving wrapper `padCode` leaves every
agent's partial function `Code.eval` unchanged, yet collapses `(outcomeCDECode k, dupocCode k)` to
`(E, D)`, `(dupocCode k, dupocCode k)` to `(D, D)`, and `(outcomeCDECode k, outcomeCDECode k)` to
`(E, E)` for **all** `k : ℕ`. -/
theorem padCode_compiler_fragility (k : ℕ) :
    (padCode (outcomeCDECode k)).eval = (outcomeCDECode k).eval ∧
    (padCode (dupocCode k)).eval = (dupocCode k).eval ∧
    extractProg3 (padCode (dupocCode k)) = none ∧
    extractProg3 (padCode (outcomeCDECode k)) = none ∧
    codeOutcome (padCode (outcomeCDECode k)) (padCode (dupocCode k)) = Part.some (.E, .D) ∧
    codeOutcome (padCode (stratifiedCDECode k)) (padCode (dupocCode k)) = Part.some (.E, .D) ∧
    codeOutcome (padCode (dupocCode k)) (padCode (dupocCode k)) = Part.some (.D, .D) ∧
    codeOutcome (padCode (outcomeCDECode k)) (padCode (outcomeCDECode k)) = Part.some (.E, .E) := by
  refine ⟨padCode_eval_eq _, padCode_eval_eq _, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [outcomeCDECode, stratifiedCDECode, dupocCode]

/-- **Unilateral Zero-Budget Wrapper Fragility (`padCode_zero_budget_fragility`):**
at `k = 0`, wrapping `dupocCode 0` in `padCode` yields `(E, D)` against `outcomeCDECode 0` and
`(D, D)` against `dupocCode 0`. -/
theorem padCode_zero_budget_fragility :
    extractProg3 (padCode (dupocCode 0)) = none ∧
    codeOutcome (outcomeCDECode 0) (padCode (dupocCode 0)) = Part.some (.E, .D) ∧
    codeOutcome (dupocCode 0) (padCode (dupocCode 0)) = Part.some (.D, .D) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [outcomeCDECode, dupocCode, runProg3_dupocPA]
  · simp [dupocCode, runProg3_dupocPA]

/-- **Asymptotic Unilateral Wrapper Fragility (`padCode_asymptotic_fragility`):**
for all sufficiently large `k`, even though `(padCode (dupocCode k)).eval = (dupocCode k).eval`:
* `extractProg3 (padCode (dupocCode k)) = none`;
* mutual cooperation `(C, C)` between `outcomeCDECode k` and `dupocCode k` collapses to `(E, C)`
  when `dupocCode k` is wrapped in `padCode`;
* mutual cooperation `(C, C)` between `dupocCode k` and itself collapses to unilateral exploitation
  `(D, C)` when the opponent copy is wrapped in `padCode`; and
* wrapping `outcomeCDECode k` in `padCode` exposes the wrapped copy to `(C, E)` (payoff `-1 < 0`)
  against unpadded `outcomeCDECode k`, because its internal `Prog3` self-reference still names
  `outcomeCDEPA k` rather than the outer `padCode` wrapper. -/
theorem padCode_asymptotic_fragility :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      (padCode (dupocCode k)).eval = (dupocCode k).eval ∧
      extractProg3 (padCode (dupocCode k)) = none ∧
      codeOutcome (outcomeCDECode k) (padCode (dupocCode k)) = Part.some (.E, .C) ∧
      codeOutcome (dupocCode k) (padCode (dupocCode k)) = Part.some (.D, .C) ∧
      codeOutcome (padCode (outcomeCDECode k)) (outcomeCDECode k) = Part.some (.C, .E) ∧
      (epdPayoff .C .E).1 < 0 := by
  obtain ⟨k₁, hk₁⟩ := outcomeCDEPA_open_problem_10
  obtain ⟨k₂, hk₂⟩ := dupocPA_self_outcome
  refine ⟨max k₁ k₂, fun k hle => ?_⟩
  have h1 := hk₁ k (le_of_max_le_left hle)
  have h2 := hk₂ k (le_of_max_le_right hle)
  have hdup_out : runProg3 (dupocPA k) (outcomeCDEPA k) = .C :=
    (Prod.mk.inj h1.1).2
  have hout_self : runProg3 (outcomeCDEPA k) (outcomeCDEPA k) = .C :=
    (Prod.mk.inj h1.2.2.1).1
  have hdup_self : runProg3 (dupocPA k) (dupocPA k) = .C :=
    (Prod.mk.inj h2).1
  refine ⟨padCode_eval_eq _, rfl, ?_, ?_, ?_, by decide⟩
  · simp [outcomeCDECode, dupocCode, hdup_out]
  · simp [dupocCode, hdup_self]
  · simp [outcomeCDECode, hout_self]

end OpenProblem10Code

end SOA.Agency.OpenSource.CDEBotPA
