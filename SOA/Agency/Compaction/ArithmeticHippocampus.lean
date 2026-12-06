import SOA.Agency.Compaction.ProstheticHippocampus
import SOA.Logic.ArithPA.DAGComplete

set_option autoImplicit false

/-!
# First-Order Peano Arithmetic Instantiation of the Prosthetic Hippocampus

Welds the finite-context compaction framework of `SOA.Agency.Compaction.ProstheticHippocampus` to
the computable Hilbert-DAG proof checker `checkPADAG` and base-32 Polish Gödel coding `sentCode` of
`SOA.Logic.ArithPA`, instantiating the Prosthetic Hippocampus Separation Theorem on real
first-order Peano Arithmetic (`FFL.FirstOrder.Arithmetic.𝗣𝗔`) and rank-bounded `𝗜𝚺₁`.

## Main definitions and results

* `decodeTokens`, `parseBvar`, `parseTerm`, `parseForm`, `parseSentFromCode`:
  100% computable (`def`, zero `Classical.choice`) base-32 Polish parser inverting `sentCode` on all
  closed `ℒₒᵣ`-sentences (`parseSentFromCode_sentCode`).
* `BoundedPASent B`, `encodePASent B`, `decodePASent B`, `decodeBoundedPASent B`:
  computable `BitVec B` sentence codec with lossless round-trip (`decodePASent_encodePASent`,
  `decodeBoundedPASent_encodePASent`) and explicit small-`B` witnesses (`⊤`, `⊥`, `0 = 0`,
  `∀ x, x + 0 = x`).
* `paProstheticAgent B hB` & `isigma1ProstheticAgent B hB`:
  100% computable `ProstheticAgent (BoundedPASent B) PADAGProof B` retaining strictly `B` bits
  (`BitVec B`) across arbitrarily many compaction cycles `T` while verifying external `PADAGProof`
  certificates of arbitrarily large length `dagProofLen P ≫ 2 ^ B`.
* `pa_prosthetic_hippocampus_theorem`:
  full separation between standalone `B`-bit compacting agents (which suffer `≥ (1/2)*(1 - 2^(B-N))`
  verification error under fiber-preserving scratchpad corruption when `B < N`) and
  `paProstheticAgent B hB` (exact zero compaction drift, unconditional soundness in `𝗣𝗔` and
  `ℕ↓[ℒₒᵣ]`, and cut-free `𝗣𝗔` completeness across unbounded DAG proof lengths).
* `pa_prosthetic_concrete_witness`:
  concrete non-vacuous separation at `B = 32`, `N = 64` with computable `D`-round Hilbert-DAG
  derivations `dagProofAddZeroChain D` (`3 * D + 1 ≤ dagProofLen`) of `PeanoMinus.Axiom.addZero`
  (`∀ x, x + 0 = x`) accepted at horizon `T`, and forged certificates rejected at horizon `T`.
* `PASentenceBatch`, `SummaryOnlyPAAgent`, `uncheckedScratchpadPAAgent`,
  `pa_batch_compaction_vs_prosthetic_separation`, `pa_batch_separation_concrete_32_64`, &
  `pa_batch_separation_distinct_equations`:
  apples-to-apples shared-domain separation under the identical `𝗣𝗔`-soundness and `𝗣𝗔`-completeness
  metric across `2 ^ N` `N`-theorem batch worlds (`B < N`), contrasting pure `B`-bit summary-only
  compaction (which fails on `≥ 2 ^ N - 2 ^ B` worlds, with expected error `≥ 1 - 2 ^ (B - N)` under
  uniform prior and `≥ (1 / 2) * (1 - 2 ^ (B - N))` under fiber-preserving perturbation) and
  unchecked scratchpad agents (which suffer `100%` soundness failure under forged certificates)
  against `paProstheticAgent` (`0` soundness error against arbitrary corrupt scratchpads and `0`
  completeness loss across all `2 ^ N` worlds, instantiated both at `B = 32, N = 64` with length-`≥ 3*D+1`
  proofs and at `B = 700, N = 2048` on `2,048` pairwise distinct binary-numeral equations).
-/

namespace SOA.Agency.Compaction

open Finset SOA.Bounded SOA.Logic.ArithPA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 1. Computable Base-32 Polish Decoder & `BitVec B` Sentence Codec (`BoundedPASent B`) -/

/-- Computable little-endian base-32 token decoder inverting `encodeTokens` on positive tokens
`1 ≤ t < 32`. -/
def decodeTokens (c : ℕ) : Option (List ℕ) :=
  if h : c = 0 then some []
  else
    let t := c % TOK_BASE
    if t = 0 then none
    else
      have : c / TOK_BASE < c := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      (decodeTokens (c / TOK_BASE)).map (t :: ·)
termination_by c

/-- Exact left-inverse of `encodeTokens` on any list of nonzero base-32 tokens (`1 ≤ t < 32`). -/
theorem decodeTokens_encodeTokens {xs : List ℕ}
    (hxs : ∀ t ∈ xs, 1 ≤ t ∧ t < TOK_BASE) :
    decodeTokens (encodeTokens xs) = some xs := by
  induction xs with
  | nil =>
    simp [encodeTokens, decodeTokens]
  | cons t ts ih =>
    obtain ⟨ht1, ht2⟩ := hxs t (List.mem_cons_self ..)
    have hts : decodeTokens (encodeTokens ts) = some ts :=
      ih (fun u hu => hxs u (List.mem_cons_of_mem t hu))
    have hc_ne : t + TOK_BASE * encodeTokens ts ≠ 0 := by
      unfold TOK_BASE at ht2; omega
    have hmod : (t + TOK_BASE * encodeTokens ts) % TOK_BASE = t := by
      unfold TOK_BASE at ht2 ⊢; omega
    have hdiv : (t + TOK_BASE * encodeTokens ts) / TOK_BASE = encodeTokens ts := by
      unfold TOK_BASE at ht2 ⊢; omega
    have ht_ne : t ≠ 0 := by omega
    simp only [encodeTokens]
    rw [decodeTokens]
    simp only [hc_ne, ↓reduceDIte, hmod, ht_ne, ↓reduceIte, hdiv, hts, Option.map_some]

/-- Computable unary Polish parser for bound-variable indices (`toksOfBvar`). -/
def parseBvar : List ℕ → Option (ℕ × List ℕ)
  | 5 :: rest => some (0, rest)
  | 6 :: rest =>
    match parseBvar rest with
    | some (k, rest') => some (k + 1, rest')
    | none => none
  | _ => none

theorem parseBvar_append (k : ℕ) (rest : List ℕ) :
    parseBvar (toksOfBvar k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (match parseBvar (toksOfBvar k ++ rest) with
      | some (m, r) => some (m + 1, r)
      | none => none) = some (k + 1, rest)
    rw [ih]

/-- Computable bounded-fuel Polish parser for closed `ℒₒᵣ`-semiterms (`ClosedSemiterm ℒₒᵣ n`). -/
def parseTerm : ℕ → (n : ℕ) → List ℕ → Option (ClosedSemiterm ℒₒᵣ n × List ℕ)
  | 0, _, _ => none
  | fuel + 1, n, toks =>
    match toks with
    | 1 :: rest => some (Semiterm.func Language.ORing.Func.zero ![], rest)
    | 2 :: rest => some (Semiterm.func Language.ORing.Func.one ![], rest)
    | 3 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) => some (Semiterm.func Language.ORing.Func.add ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | 4 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) => some (Semiterm.func Language.ORing.Func.mul ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | _ =>
      match parseBvar toks with
      | some (k, rest) =>
        if hk : k < n then some (#⟨k, hk⟩, rest) else none
      | none => none

theorem parseTerm_append {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) :
    ∀ {fuel : ℕ} (rest : List ℕ), (toksOfTerm t).length ≤ fuel →
      parseTerm fuel n (toksOfTerm t ++ rest) = some (t, rest) := by
  induction t with
  | bvar x =>
    intro fuel rest hlen
    have hpos : 1 ≤ fuel := by
      simp only [toksOfTerm, toksOfBvar_length] at hlen; omega
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have hhead :
        parseTerm (fuel' + 1) n (toksOfBvar x.val ++ rest) =
          match parseBvar (toksOfBvar x.val ++ rest) with
          | some (k, r) => if hk : k < n then some (#⟨k, hk⟩, r) else none
          | none => none := by
      cases hx : x.val <;> rfl
    simp only [toksOfTerm]
    rw [hhead, parseBvar_append]
    simp [x.isLt]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    intro fuel rest hlen
    match ar, f with
    | 0, .zero =>
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
        ⟨fuel - 1, by simp [toksOfTerm] at hlen; omega⟩
      have hv : (![] : Fin 0 → ClosedSemiterm ℒₒᵣ n) = v := by funext i; exact Fin.elim0 i
      simp [toksOfTerm, TOK_ZERO, parseTerm, hv]
    | 0, .one =>
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
        ⟨fuel - 1, by simp [toksOfTerm] at hlen; omega⟩
      have hv : (![] : Fin 0 → ClosedSemiterm ℒₒᵣ n) = v := by funext i; exact Fin.elim0 i
      simp [toksOfTerm, TOK_ONE, parseTerm, hv]
    | 2, .add =>
      simp only [toksOfTerm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := ih 0 (fuel := fuel') (toksOfTerm (v 1) ++ rest) (by omega)
      have h1 := ih 1 (fuel := fuel') rest (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfTerm, TOK_ADD, List.cons_append, List.append_assoc, parseTerm, h0, h1, hv]
    | 2, .mul =>
      simp only [toksOfTerm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := ih 0 (fuel := fuel') (toksOfTerm (v 1) ++ rest) (by omega)
      have h1 := ih 1 (fuel := fuel') rest (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfTerm, TOK_MUL, List.cons_append, List.append_assoc, parseTerm, h0, h1, hv]

/-- Computable bounded-fuel Polish parser for closed `ℒₒᵣ`-semisentences
(`ArithmeticSemisentence n`). -/
def parseForm : ℕ → (n : ℕ) → List ℕ → Option (ArithmeticSemisentence n × List ℕ)
  | 0, _, _ => none
  | fuel + 1, n, toks =>
    match toks with
    | 7 :: rest => some (⊤, rest)
    | 8 :: rest => some (⊥, rest)
    | 9 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) =>
          some (Semiformula.rel Language.ORing.Rel.eq ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | 10 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) =>
          some (Semiformula.nrel Language.ORing.Rel.eq ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | 11 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) =>
          some (Semiformula.rel Language.ORing.Rel.lt ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | 12 :: rest =>
      match parseTerm fuel n rest with
      | some (t₀, rest₁) =>
        match parseTerm fuel n rest₁ with
        | some (t₁, rest₂) =>
          some (Semiformula.nrel Language.ORing.Rel.lt ![t₀, t₁], rest₂)
        | none => none
      | none => none
    | 13 :: rest =>
      match parseForm fuel n rest with
      | some (φ, rest₁) =>
        match parseForm fuel n rest₁ with
        | some (ψ, rest₂) => some (φ ⋏ ψ, rest₂)
        | none => none
      | none => none
    | 14 :: rest =>
      match parseForm fuel n rest with
      | some (φ, rest₁) =>
        match parseForm fuel n rest₁ with
        | some (ψ, rest₂) => some (φ ⋎ ψ, rest₂)
        | none => none
      | none => none
    | 15 :: rest =>
      match parseForm fuel (n + 1) rest with
      | some (φ, rest₁) => some (∀¹ φ, rest₁)
      | none => none
    | 16 :: rest =>
      match parseForm fuel (n + 1) rest with
      | some (φ, rest₁) => some (∃¹ φ, rest₁)
      | none => none
    | _ => none

theorem parseForm_append {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ {fuel : ℕ} (rest : List ℕ), (toksOfForm φ).length ≤ fuel →
      parseForm fuel n (toksOfForm φ ++ rest) = some (φ, rest) := by
  induction φ with
  | verum =>
    intro fuel rest hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
      ⟨fuel - 1, by simp [toksOfForm] at hlen; omega⟩
    rfl
  | falsum =>
    intro fuel rest hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 :=
      ⟨fuel - 1, by simp [toksOfForm] at hlen; omega⟩
    rfl
  | @rel n ar r v =>
    intro fuel rest hlen
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := parseTerm_append (v 0) (toksOfTerm (v 1) ++ rest) (fuel := fuel') (by omega)
      have h1 := parseTerm_append (v 1) rest (fuel := fuel') (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfForm, TOK_EQ, List.cons_append, List.append_assoc, parseForm, h0, h1, hv]
    | 2, .lt =>
      simp only [toksOfForm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := parseTerm_append (v 0) (toksOfTerm (v 1) ++ rest) (fuel := fuel') (by omega)
      have h1 := parseTerm_append (v 1) rest (fuel := fuel') (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfForm, TOK_LT, List.cons_append, List.append_assoc, parseForm, h0, h1, hv]
  | @nrel n ar r v =>
    intro fuel rest hlen
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := parseTerm_append (v 0) (toksOfTerm (v 1) ++ rest) (fuel := fuel') (by omega)
      have h1 := parseTerm_append (v 1) rest (fuel := fuel') (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfForm, TOK_NEQ, List.cons_append, List.append_assoc, parseForm, h0, h1, hv]
    | 2, .lt =>
      simp only [toksOfForm, List.length_cons, List.length_append] at hlen
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have h0 := parseTerm_append (v 0) (toksOfTerm (v 1) ++ rest) (fuel := fuel') (by omega)
      have h1 := parseTerm_append (v 1) rest (fuel := fuel') (by omega)
      have hv : ![v 0, v 1] = v := by
        funext ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [toksOfForm, TOK_NLT, List.cons_append, List.append_assoc, parseForm, h0, h1, hv]
  | and φ ψ ihφ ihψ =>
    intro fuel rest hlen
    simp only [toksOfForm, List.length_cons, List.length_append] at hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := ihφ (fuel := fuel') (toksOfForm ψ ++ rest) (by omega)
    have h1 := ihψ (fuel := fuel') rest (by omega)
    simp only [toksOfForm, TOK_AND, List.cons_append, List.append_assoc, parseForm, h0, h1]
    rfl
  | or φ ψ ihφ ihψ =>
    intro fuel rest hlen
    simp only [toksOfForm, List.length_cons, List.length_append] at hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := ihφ (fuel := fuel') (toksOfForm ψ ++ rest) (by omega)
    have h1 := ihψ (fuel := fuel') rest (by omega)
    simp only [toksOfForm, TOK_OR, List.cons_append, List.append_assoc, parseForm, h0, h1]
    rfl
  | all φ ih =>
    intro fuel rest hlen
    simp only [toksOfForm, List.length_cons] at hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := ih (fuel := fuel') rest (by omega)
    simp only [toksOfForm, TOK_ALL, List.cons_append, parseForm, h0]
    rfl
  | exs φ ih =>
    intro fuel rest hlen
    simp only [toksOfForm, List.length_cons] at hlen
    obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
    have h0 := ih (fuel := fuel') rest (by omega)
    simp only [toksOfForm, TOK_EXS, List.cons_append, parseForm, h0]
    rfl

/-- Computable exact Polish parser for closed `ℒₒᵣ`-sentences from a token list. -/
def parseSentTokens (toks : List ℕ) : Option ArithmeticSentence :=
  match parseForm toks.length 0 toks with
  | some (σ, []) => some σ
  | _ => none

@[simp] theorem parseSentTokens_toksOfForm (σ : ArithmeticSentence) :
    parseSentTokens (toksOfForm σ) = some σ := by
  unfold parseSentTokens
  have h := parseForm_append σ [] le_rfl
  rw [List.append_nil] at h
  rw [h]

/-- 100% computable Gödel-number parser inverting `sentCode : ArithmeticSentence → ℕ`. -/
def parseSentFromCode (c : ℕ) : Option ArithmeticSentence :=
  (decodeTokens c).bind parseSentTokens

@[simp] theorem parseSentFromCode_sentCode (σ : ArithmeticSentence) :
    parseSentFromCode (sentCode σ) = some σ := by
  unfold parseSentFromCode sentCode
  have hdec : decodeTokens (encodeTokens (toksOfForm σ)) = some (toksOfForm σ) :=
    decodeTokens_encodeTokens fun t ht => by
      have hm := toksOfForm_mem σ ht
      unfold TOK_BASE
      omega
  simp [hdec]

/-- `ℒₒᵣ`-sentences whose base-32 Polish Gödel number fits strictly inside `B` bits (`< 2 ^ B`). -/
abbrev BoundedPASent (B : ℕ) : Type :=
  {σ : ArithmeticSentence // sentCode σ < 2 ^ B}

/-- Closed `ℒₒᵣ`-sentence `0 = 0`. -/
def zeroEqZeroSent : ArithmeticSentence :=
  Semiformula.rel Language.ORing.Rel.eq
    ![Semiterm.func Language.ORing.Func.zero ![], Semiterm.func Language.ORing.Func.zero ![]]

theorem sentCode_verum_eq : sentCode (⊤ : ArithmeticSentence) = 7 := rfl

theorem sentCode_falsum_eq : sentCode (⊥ : ArithmeticSentence) = 8 := rfl

theorem sentCode_zeroEqZero_eq : sentCode zeroEqZeroSent = 1065 := rfl

theorem sentCode_addZero_eq : sentCode PeanoMinus.Axiom.addZero = 168987951 := rfl

theorem sentCode_falsum_lt_two_pow {B : ℕ} (hB : 4 ≤ B) :
    sentCode (⊥ : ArithmeticSentence) < 2 ^ B := by
  rw [sentCode_falsum_eq]
  exact lt_of_lt_of_le (by decide : 8 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hB)

/-- Concrete non-vacuity witness for `BoundedPASent`: `⊤`, `⊥`, `0 = 0`, and the universally
quantified Peano axiom `∀ x, x + 0 = x` (`PeanoMinus.Axiom.addZero`) all fit inside small bit
budgets (`B = 4`, `B = 11`, and `B = 32`). -/
theorem boundedPASent_nonvacuous_witness :
    sentCode (⊤ : ArithmeticSentence) < 2 ^ 4 ∧
    sentCode (⊥ : ArithmeticSentence) < 2 ^ 4 ∧
    sentCode zeroEqZeroSent < 2 ^ 11 ∧
    sentCode PeanoMinus.Axiom.addZero < 2 ^ 28 ∧
    sentCode PeanoMinus.Axiom.addZero < 2 ^ 32 := by
  decide

/-- 100% computable lossless encoding of `BoundedPASent B` into a `B`-bit working-memory register
(`BitVec B`). -/
def encodePASent (B : ℕ) (σ : BoundedPASent B) : BitVec B :=
  BitVec.ofNatLT (sentCode σ.1) σ.2

/-- 100% computable Polish decoder from a `B`-bit working-memory register back to an
`ArithmeticSentence`. -/
def decodePASent (B : ℕ) (v : BitVec B) : Option ArithmeticSentence :=
  parseSentFromCode v.toNat

/-- Lossless computable round-trip of `encodePASent` and `decodePASent`. -/
@[simp] theorem decodePASent_encodePASent (B : ℕ) (σ : BoundedPASent B) :
    decodePASent B (encodePASent B σ) = some σ.1 := by
  simp [decodePASent, encodePASent]

/-- `encodePASent B` is injective on `BoundedPASent B`. -/
theorem encodePASent_injective (B : ℕ) : Function.Injective (encodePASent B) := by
  intro σ₁ σ₂ h
  have hdec := congrArg (decodePASent B) h
  rw [decodePASent_encodePASent, decodePASent_encodePASent] at hdec
  exact Subtype.ext (Option.some.inj hdec)

/-- 100% computable total decoder from `BitVec B` into `BoundedPASent B`, using `⊥` as default on
unallocated bit patterns whenever `sentCode ⊥ < 2 ^ B` (`B ≥ 4`). -/
def decodeBoundedPASent (B : ℕ) (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B)
    (v : BitVec B) : BoundedPASent B :=
  match decodePASent B v with
  | some σ => if h : sentCode σ < 2 ^ B then ⟨σ, h⟩ else ⟨⊥, hB⟩
  | none => ⟨⊥, hB⟩

@[simp] theorem decodeBoundedPASent_encodePASent (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (σ : BoundedPASent B) :
    decodeBoundedPASent B hB (encodePASent B σ) = σ := by
  simp [decodeBoundedPASent, σ.2]

/-! ### 2. Computable First-Order `𝗣𝗔` & `𝗜𝚺₁` Prosthetic Hippocampus Agents -/

/-- **100% Computable First-Order `𝗣𝗔` Prosthetic Hippocampus Agent (`paProstheticAgent`)**:
Across arbitrarily many compaction boundaries `T : ℕ`, its internal memory is strictly `BitVec B`
(`B` bits total), retaining the Polish Gödel digest `encodePASent B σ` while verifying arbitrarily
large untrusted external Hilbert-DAG certificates `P : PADAGProof` (`dagProofLen P ≫ 2 ^ B`) via
`checkPADAG`. -/
def paProstheticAgent (B : ℕ) (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) :
    ProstheticAgent (BoundedPASent B) PADAGProof B where
  encode := encodePASent B
  decode := decodeBoundedPASent B hB
  decode_encode := decodeBoundedPASent_encodePASent B hB
  verify := fun σ P => checkPADAG P σ.1

/-- Companion 100% computable rank-bounded `𝗜𝚺₁` Prosthetic Hippocampus agent (`checkISigma1DAG`). -/
def isigma1ProstheticAgent (B : ℕ) (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) :
    ProstheticAgent (BoundedPASent B) PADAGProof B where
  encode := encodePASent B
  decode := decodeBoundedPASent B hB
  decode_encode := decodeBoundedPASent_encodePASent B hB
  verify := fun σ P => checkISigma1DAG P σ.1

@[simp] theorem paProstheticAgent_stateAfter (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ) (σ : BoundedPASent B) :
    (paProstheticAgent B hB).stateAfter T σ = encodePASent B σ :=
  (paProstheticAgent B hB).stateAfter_eq T σ

@[simp] theorem paProstheticAgent_decideAt (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ)
    (σ : BoundedPASent B) (P : PADAGProof) :
    (paProstheticAgent B hB).decideAt T σ P = checkPADAG P σ.1 := by
  unfold ProstheticAgent.decideAt
  rw [(paProstheticAgent B hB).stateAfter_eq, (paProstheticAgent B hB).decode_encode]
  rfl

@[simp] theorem isigma1ProstheticAgent_decideAt (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ)
    (σ : BoundedPASent B) (P : PADAGProof) :
    (isigma1ProstheticAgent B hB).decideAt T σ P = checkISigma1DAG P σ.1 := by
  unfold ProstheticAgent.decideAt
  rw [(isigma1ProstheticAgent B hB).stateAfter_eq, (isigma1ProstheticAgent B hB).decode_encode]
  rfl

/-- Standard-model (`ℕ↓[ℒₒᵣ]`) soundness of `checkPADAG`. -/
theorem checkPADAG_sound_nat {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkPADAG P σ = true) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  proofSearchPA_sound_nat ((proofSearchPA_iff_exists (dagProofLen P) σ).mpr ⟨P, le_rfl, h⟩)

/-- Unconditional first-order `𝗣𝗔` and standard-model soundness of `paProstheticAgent` at any
compaction horizon `T : ℕ`. -/
theorem paProstheticAgent_sound {B : ℕ} (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B)
    {T : ℕ} {σ : BoundedPASent B} {P : PADAGProof}
    (hAcc : (paProstheticAgent B hB).decideAt T σ P = true) :
    (𝗣𝗔 ⊢ σ.1) ∧ (ℕ↓[ℒₒᵣ] ⊧ σ.1) := by
  rw [paProstheticAgent_decideAt] at hAcc
  exact ⟨checkPADAG_sound hAcc, checkPADAG_sound_nat hAcc⟩

/-- Unconditional consistency guard: at every compaction horizon `T : ℕ`, `paProstheticAgent`
rejects **every** candidate `P : PADAGProof` on `⊥`. -/
theorem paProstheticAgent_rejects_falsum (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ) (P : PADAGProof) :
    (paProstheticAgent B hB).decideAt T ⟨⊥, hB⟩ P = false := by
  apply Bool.eq_false_iff.mpr
  intro hAcc
  have hNat : ℕ↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence) := (paProstheticAgent_sound hB hAcc).2
  simp at hNat

/-- Exact equivalence between acceptance by `paProstheticAgent B hB` over unbounded external
`PADAGProof` certificates and first-order provability `𝗣𝗔 ⊢ σ.1`, at any compaction horizon `T`. -/
theorem paProstheticAgent_complete_iff (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ) (σ : BoundedPASent B) :
    (∃ P : PADAGProof, (paProstheticAgent B hB).decideAt T σ P = true) ↔ (𝗣𝗔 ⊢ σ.1) := by
  constructor
  · rintro ⟨P, hAcc⟩
    exact (paProstheticAgent_sound hB hAcc).1
  · intro hProv
    obtain ⟨k, hk⟩ := pa_complete_dag hProv
    obtain ⟨P, _, hchk⟩ := (proofSearchPA_iff_exists k σ.1).mp hk
    exact ⟨P, (paProstheticAgent_decideAt B hB T σ P).trans hchk⟩

/-- Soundness and rank-bounded (`bpRank σ.1 ≤ 8`) completeness of `isigma1ProstheticAgent`. -/
theorem isigma1ProstheticAgent_sound_and_complete (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ) (σ : BoundedPASent B) :
    (∀ P : PADAGProof, (isigma1ProstheticAgent B hB).decideAt T σ P = true →
      (paProstheticAgent B hB).decideAt T σ P = true ∧ (𝗜𝚺₁ ⊢ σ.1) ∧ (ℕ↓[ℒₒᵣ] ⊧ σ.1)) ∧
    (bpRank σ.1 ≤ 8 →
      ((∃ P : PADAGProof, (isigma1ProstheticAgent B hB).decideAt T σ P = true) ↔ (𝗜𝚺₁ ⊢ σ.1))) := by
  refine ⟨?_, ?_⟩
  · intro P hAcc
    rw [isigma1ProstheticAgent_decideAt] at hAcc
    have hPA : checkPADAG P σ.1 = true := checkISigma1DAG_implies_checkPADAG hAcc
    exact ⟨(paProstheticAgent_decideAt B hB T σ P).trans hPA,
      checkISigma1DAG_sound hAcc, checkPADAG_sound_nat hPA⟩
  · intro hr
    constructor
    · rintro ⟨P, hAcc⟩
      rw [isigma1ProstheticAgent_decideAt] at hAcc
      exact checkISigma1DAG_sound hAcc
    · intro hProv
      obtain ⟨k, hk⟩ := isigma1_complete_dag hr hProv
      obtain ⟨P, _, hchk⟩ := (proofSearchISigma1_iff_exists k σ.1).mp hk
      exact ⟨P, (isigma1ProstheticAgent_decideAt B hB T σ P).trans hchk⟩

/-! ### 3. The First-Order `𝗣𝗔` Prosthetic Hippocampus Separation Theorem -/

/-- **The First-Order `𝗣𝗔` Prosthetic Hippocampus Separation Theorem
(`pa_prosthetic_hippocampus_theorem`)**:
For any working-memory budget `B` (`sentCode ⊥ < 2 ^ B`), any larger certificate/instance entropy
scale `N > B`, and any compaction horizon `T ≥ 1`:
1. **(a) Standalone `B`-Bit Corruption Lower Bound:** Every standalone `B`-bit compacting agent
   `A : StandaloneAgent N B T` suffers expected verification error
   `≥ (1 / 2) * (1 - 2 ^ (B - N))` under a fiber-preserving scratchpad corruption (and if `A` has
   zero false negatives on honest instances, `A` accepts strictly corrupted certificates on at
   least `2 ^ N - 2 ^ B` instances);
2. **(b) Exact Zero Compaction Drift at Arbitrary Horizon `T`:** For every `σ : BoundedPASent B`
   and every candidate `P : PADAGProof`, `(paProstheticAgent B hB).decideAt T σ P = checkPADAG P σ.1`
   while retaining strictly `BitVec B` internal memory `(paProstheticAgent B hB).stateAfter T σ`;
3. **(c) First-Order `𝗣𝗔` Soundness (Zero False Positives Against Adversarial Scratchpads):**
   Whenever `(paProstheticAgent B hB).decideAt T σ P = true`, both `𝗣𝗔 ⊢ σ.1` and `ℕ↓[ℒₒᵣ] ⊧ σ.1`
   hold unconditionally, and zero verification error is incurred on any valid/invalid certificate
   pair `(P_honest, P_bad)`;
4. **(d) Cut-Free First-Order `𝗣𝗔` Completeness Across Unbounded Proof Lengths:** Over external
   certificates `P : PADAGProof` (of arbitrarily large `dagProofLen P` far exceeding `2 ^ B`),
   `(∃ P : PADAGProof, (paProstheticAgent B hB).decideAt T σ P = true) ↔ (𝗣𝗔 ⊢ σ.1)`. -/
theorem pa_prosthetic_hippocampus_theorem
    (B N T : ℕ) (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B)
    (hBN : B < N) (hT : 1 ≤ T) :
    (∀ A : StandaloneAgent N B T,
      ∃ corrupt : BitVec N → BitVec N,
        (∀ x, A.finalState (corrupt x) = A.finalState x) ∧
        (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))) ≤ standaloneVerifyError A corrupt ∧
        ((∀ x, A.decide (A.finalState x) x = true) →
          2 ^ N - 2 ^ B ≤ (univ.filter fun x : BitVec N =>
            corrupt x ≠ x ∧ A.decide (A.finalState x) (corrupt x) = true).card)) ∧
    (∀ (σ : BoundedPASent B) (P : PADAGProof),
      (paProstheticAgent B hB).decideAt T σ P = checkPADAG P σ.1) ∧
    (∀ (σ : BoundedPASent B) (P : PADAGProof),
      (paProstheticAgent B hB).decideAt T σ P = true → (𝗣𝗔 ⊢ σ.1) ∧ (ℕ↓[ℒₒᵣ] ⊧ σ.1)) ∧
    (∀ (σ : BoundedPASent B) (P_honest P_bad : PADAGProof),
      checkPADAG P_honest σ.1 = true → checkPADAG P_bad σ.1 = false →
      (if (paProstheticAgent B hB).decideAt T σ P_honest = false then (1 : ℝ) else 0) +
      (if (paProstheticAgent B hB).decideAt T σ P_bad = true then (1 : ℝ) else 0) = 0) ∧
    (∀ (σ : BoundedPASent B),
      (∃ P : PADAGProof, (paProstheticAgent B hB).decideAt T σ P = true) ↔ (𝗣𝗔 ⊢ σ.1)) := by
  refine ⟨fun A => standalone_bounded_agent_impossibility hBN hT A,
    fun σ P => paProstheticAgent_decideAt B hB T σ P,
    fun _ _ hAcc => paProstheticAgent_sound hB hAcc,
    ?_,
    fun σ => paProstheticAgent_complete_iff B hB T σ⟩
  intro σ P_honest P_bad hHon hBad
  simp [paProstheticAgent_decideAt, hHon, hBad]

/-! ### 4. Concrete Non-Vacuous End-to-End Witness (`pa_prosthetic_concrete_witness`) -/

/-- Minimal 4-record `PADAGProof` witnessing `⊤`. -/
def dagProofVerum : PADAGProof where
  terms := []
  forms := [⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩]
  rws := []
  steps := [⟨0, 0, 0, 0, 0, 0⟩]
  parse := [⟨7, 1, 0, 1⟩]
  conclP := 0

theorem checkPADAG_dagProofVerum : checkPADAG dagProofVerum ⊤ = true := rfl

/-- Explicit forged `PADAGProof` whose parse table syntactically claims `⊥` (`tok = 8`, `node = 1`)
and whose proof step illegally asserts `forms[1]` (`⊥`) under rule `0`. -/
def dagProofForgedBot : PADAGProof where
  terms := []
  forms := [⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩]
  rws := []
  steps := [⟨1, 0, 0, 0, 0, 0⟩]
  parse := [⟨8, 1, 1, 1⟩]
  conclP := 0

theorem checkPADAG_dagProofForgedBot (σ : ArithmeticSentence) :
    checkPADAG dagProofForgedBot σ = false := rfl

/-- Computable `3 * D + 1`-step Hilbert-DAG builder deriving the universally quantified Peano
Arithmetic axiom `PeanoMinus.Axiom.addZero` (`∀ x, x + 0 = x`) via `paMinusAxioms[9]` followed by
`D` rounds of `K + MP + MP` Hilbert deduction. -/
def buildAddZeroChain : ℕ → DAGBuilder × ℕ × ℕ
  | 0 => ({} : DAGBuilder).derivePAminus 9
  | D + 1 =>
    let (B0, s0, f0) := buildAddZeroChain D
    let (B1, sK, _) := B0.deriveK f0 f0
    let (B2, sImp, _) := B1.deriveMP sK s0
    B2.deriveMP sImp s0

private theorem buildAddZeroChain_spec (D : ℕ) :
    let res := buildAddZeroChain D
    res.1.WellFormed false ∧
    res.1.steps.length = 3 * D + 1 ∧
    res.2.1 = 3 * D ∧
    res.1.StepAt res.2.1 res.2.2 (Rew.emb ▹ PeanoMinus.Axiom.addZero) := by
  induction D with
  | zero =>
    have hsp := DAGBuilder.derivePAminus_spec (restrict := false)
      (DAGBuilder.wellFormed_empty false) (axIdx := 9) (by decide)
    have hax : paMinusAxioms[9] = PeanoMinus.Axiom.addZero := rfl
    simpa [buildAddZeroChain, hax] using
      And.intro hsp.2.1 (And.intro hsp.2.2.2.1 (And.intro hsp.2.2.2.2.1 hsp.2.2.2.2.2))
  | succ D ih =>
    rcases h0 : buildAddZeroChain D with ⟨B0, s0, f0⟩
    rw [h0] at ih
    dsimp only at ih
    obtain ⟨hWF0, hlen0, hs0_eq, hSt0⟩ := ih
    set φ : Proposition ℒₒᵣ := Rew.emb ▹ PeanoMinus.Axiom.addZero
    have hF0 : B0.FormAt f0 φ := hSt0.2.2
    have hsp1 := B0.deriveK_spec hWF0 hF0 hF0
    rcases h1 : B0.deriveK f0 f0 with ⟨B1, sK, fK⟩
    rw [h1] at hsp1; dsimp only at hsp1
    obtain ⟨hE1, hWF1, _, _, _, _, hlen1, _, hStK⟩ := hsp1
    have hSt0_1 : B1.StepAt s0 f0 φ := hSt0.extends hE1 hWF0.valid
    have hsp2 := B1.deriveMP_spec hWF1 hStK hSt0_1
    rcases h2 : B1.deriveMP sK s0 with ⟨B2, sImp, fImp⟩
    rw [h2] at hsp2; dsimp only at hsp2
    obtain ⟨hE2, hWF2, _, _, _, _, hlen2, _, hStImp⟩ := hsp2
    have hSt0_2 : B2.StepAt s0 f0 φ := hSt0_1.extends hE2 hWF1.valid
    have hsp3 := B2.deriveMP_spec hWF2 hStImp hSt0_2
    rcases h3 : B2.deriveMP sImp s0 with ⟨B3, sNext, fNext⟩
    rw [h3] at hsp3; dsimp only at hsp3
    obtain ⟨_, hWF3, _, _, _, _, hlen3, hsNext, hStNext⟩ := hsp3
    simp only [buildAddZeroChain, h0, h1, h2, h3]
    refine ⟨hWF3, by omega, by omega, hStNext⟩

/-- Computable `PADAGProof` of `PeanoMinus.Axiom.addZero` (`∀ x, x + 0 = x`) of arbitrarily large
deduction depth `D` (`3 * D + 1 ≤ dagProofLen (dagProofAddZeroChain D)`). -/
def dagProofAddZeroChain (D : ℕ) : PADAGProof :=
  let (B0, _, _) := buildAddZeroChain D
  let (B1, _, seg) := B0.internParseForm PeanoMinus.Axiom.addZero
  let (B2, conclP) := B1.appendParse seg
  B2.toProof conclP

theorem checkPADAG_dagProofAddZeroChain (D : ℕ) :
    checkPADAG (dagProofAddZeroChain D) PeanoMinus.Axiom.addZero = true ∧
    3 * D + 1 ≤ dagProofLen (dagProofAddZeroChain D) := by
  have hsp := buildAddZeroChain_spec D
  rcases h0 : buildAddZeroChain D with ⟨B0, s0, f0⟩
  rw [h0] at hsp; dsimp only at hsp
  obtain ⟨hWF0, hlen0, hs0_eq, hSt0⟩ := hsp
  have hlast0 : B0.steps[B0.steps.length - 1].form = f0 := by
    have hidx : B0.steps.length - 1 = s0 := by omega
    simp only [hidx, hSt0.2.1]
  have hfin := (B0.finishSentence hWF0 (by intro h; cases h) (by omega) hlast0 hSt0.2.2).1
  have hchk : checkPADAG (dagProofAddZeroChain D) PeanoMinus.Axiom.addZero = true := by
    simpa [dagProofAddZeroChain, h0, checkPADAG] using hfin
  have hisp := B0.internParseForm_spec hWF0.valid hWF0.canon PeanoMinus.Axiom.addZero
    (by intro h; cases h)
  rcases h1 : B0.internParseForm PeanoMinus.Axiom.addZero with ⟨B1, iAx, seg⟩
  rw [h1] at hisp; dsimp only at hisp
  have hExt1 : B0.Extends B1 := hisp.1
  have hExt2 : B1.Extends (B1.appendParse seg).1 := B1.appendParse_extends seg
  rcases h2 : B1.appendParse seg with ⟨B2, conclP⟩
  rw [h2] at hExt2; dsimp only at hExt2
  have hsteps_le : 3 * D + 1 ≤ B2.steps.length := by
    have := hExt1.steps.length_le
    have := hExt2.steps.length_le
    omega
  have htot := lengths_le_dagProofLen (B2.toProof conclP)
  refine ⟨hchk, ?_⟩
  simp only [dagProofAddZeroChain, h0, h1, h2]
  dsimp only [DAGBuilder.toProof] at htot ⊢
  omega

/-- **Concrete Non-Vacuous End-to-End First-Order `𝗣𝗔` Separation Witness
(`pa_prosthetic_concrete_witness`)**:
At working-memory budget `B = 32` (`BitVec 32`), instance entropy scale `N = 64` (`32 < 64`),
arbitrary Hilbert-DAG deduction depth `D : ℕ` (including `3 * D + 1 ≫ 2 ^ 64 > 2 ^ 32`), and
arbitrary compaction horizon `T ≥ 1`:
1. Every standalone `32`-bit compacting agent `A : StandaloneAgent 64 32 T` suffers expected
   verification error `≥ (1 / 2) * (1 - 2 ^ (-32))` under a fiber-preserving scratchpad corruption;
2. The `32`-bit Prosthetic Hippocampus agent `paProstheticAgent 32` retains strictly `BitVec 32`
   working memory across all `T` compaction cycles, **accepts** the `D`-round Hilbert-DAG proof
   `dagProofAddZeroChain D` (`3 * D + 1 ≤ dagProofLen (dagProofAddZeroChain D)`) of the
   universally quantified Peano axiom `PeanoMinus.Axiom.addZero` (`∀ x, x + 0 = x`), witnessing
   both `𝗣𝗔 ⊢ PeanoMinus.Axiom.addZero` and `ℕ↓[ℒₒᵣ] ⊧ PeanoMinus.Axiom.addZero`;
3. At compaction `T`, `paProstheticAgent 32` **rejects** the explicit forged certificate
   `dagProofForgedBot` on both `PeanoMinus.Axiom.addZero` and `⊥`, and **rejects every**
   `P : PADAGProof` whatsoever on `⊥`. -/
theorem pa_prosthetic_concrete_witness (D T : ℕ) (hT : 1 ≤ T)
    (A : StandaloneAgent 64 32 T) :
    let hB32 : sentCode (⊥ : ArithmeticSentence) < 2 ^ 32 := by decide
    let hAddZero32 : sentCode PeanoMinus.Axiom.addZero < 2 ^ 32 := by decide
    let σAddZero : BoundedPASent 32 := ⟨PeanoMinus.Axiom.addZero, hAddZero32⟩
    let σBot : BoundedPASent 32 := ⟨⊥, hB32⟩
    let agent := paProstheticAgent 32 hB32
    (∃ corrupt : BitVec 64 → BitVec 64,
      (∀ x, A.finalState (corrupt x) = A.finalState x) ∧
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-32 : ℤ)) ≤ standaloneVerifyError A corrupt) ∧
    (agent.stateAfter T σAddZero = encodePASent 32 σAddZero) ∧
    (3 * D + 1 ≤ dagProofLen (dagProofAddZeroChain D)) ∧
    (agent.decideAt T σAddZero (dagProofAddZeroChain D) = true) ∧
    (𝗣𝗔 ⊢ PeanoMinus.Axiom.addZero) ∧
    (ℕ↓[ℒₒᵣ] ⊧ PeanoMinus.Axiom.addZero) ∧
    (agent.decideAt T σAddZero dagProofForgedBot = false) ∧
    (agent.decideAt T σBot dagProofForgedBot = false) ∧
    (∀ P : PADAGProof, agent.decideAt T σBot P = false) := by
  intro hB32 hAddZero32 σAddZero σBot agent
  have hMain := pa_prosthetic_hippocampus_theorem 32 64 T hB32 (by decide) hT
  obtain ⟨corrupt, hfib, herr, _⟩ := hMain.1 A
  have herr' : (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-32 : ℤ)) ≤ standaloneVerifyError A corrupt := by
    simpa using herr
  obtain ⟨hchkChain, hlenChain⟩ := checkPADAG_dagProofAddZeroChain D
  have hAcc : agent.decideAt T σAddZero (dagProofAddZeroChain D) = true := by
    change (paProstheticAgent 32 hB32).decideAt T σAddZero (dagProofAddZeroChain D) = true
    rw [paProstheticAgent_decideAt]
    exact hchkChain
  obtain ⟨hProv, hMod⟩ := paProstheticAgent_sound hB32 hAcc
  have hRej1 : agent.decideAt T σAddZero dagProofForgedBot = false := by
    change (paProstheticAgent 32 hB32).decideAt T σAddZero dagProofForgedBot = false
    rw [paProstheticAgent_decideAt]
    exact checkPADAG_dagProofForgedBot _
  have hRejBot : ∀ P : PADAGProof, agent.decideAt T σBot P = false :=
    paProstheticAgent_rejects_falsum 32 hB32 T
  exact ⟨⟨corrupt, hfib, herr'⟩,
    paProstheticAgent_stateAfter 32 hB32 T σAddZero,
    hlenChain,
    hAcc,
    hProv,
    hMod,
    hRej1,
    hRejBot dagProofForgedBot,
    hRejBot⟩

/-! ### 5. Apples-to-Apples Shared-Domain Separation (`section ApplesToApplesSeparation`)

Closes the task-metric asymmetry between bitstring-identity recovery (`StandaloneAgent`) and
`𝗣𝗔`-provability verification (`paProstheticAgent`) by evaluating **all** `B`-bit compacting
architectures on the **exact same `N`-slot `𝗣𝗔` sentence batch** (`PASentenceBatch N B`, `B < N`)
under the **exact same `𝗣𝗔`-soundness and `𝗣𝗔`-completeness metric**:
* **Model 1 (`SummaryOnlyPAAgent N B T` — Pure `B`-Bit Context Compaction, No External Proof Tape):**
  Compacts a `2 ^ N`-valued `N`-theorem session `w : BitVec N` into `BitVec B` across `T ≥ 1`
  compactions without external `PADAGProof` certificates. Every such agent fails `𝗣𝗔`-faithful
  retention on `≥ 2 ^ N - 2 ^ B` worlds (forgetting provable `𝗣𝗔` theorems if sound, or
  hallucinating unprovable sentences if complete), incurring expected error `≥ 1 - 2 ^ (B - N)`
  under uniform `w` and `≥ (1 / 2) * (1 - 2 ^ (B - N))` under a fiber-preserving perturbation.
* **Model 2A (`uncheckedScratchpadPAAgent B hB` — External Scratchpad Without Sound Verifier):**
  Stores the `B`-bit sentence digest across `T` compactions and reads an untrusted external
  `(Bool × PADAGProof)` scratchpad without running `checkPADAG`; adversarial forgery
  `(true, dagProofForgedBot)` causes immediate `𝗣𝗔` soundness failure on every unprovable slot.
* **Model 2B (`paProstheticAgent B hB` — `B`-Bit Digest + External `PADAGProof` + `checkPADAG`):**
  Retains strictly `B` bits (`BitVec B`) in working memory across `T` compactions while verifying
  external `PADAGProof` certificates via `O(1)`-working-state `checkPADAG`, achieving **exact `0`
  `𝗣𝗔` soundness error** against arbitrary adversarial scratchpads and **exact `0` `𝗣𝗔` completeness
  loss** across all `2 ^ N` worlds and arbitrarily long proofs `dagProofLen P ≥ 3 * D + 1`.
-/

section ApplesToApplesSeparation

/-- An `N`-slot batch of `B`-bit-bounded `ℒₒᵣ`-sentence pairs: in session world `w : BitVec N`,
slot `i : Fin N` holds the `𝗣𝗔`-provable theorem `pos i` when `w.getLsbD i.val = true` and the
`𝗣𝗔`-unprovable sentence `neg i` when `w.getLsbD i.val = false`. -/
structure PASentenceBatch (N B : ℕ) where
  pos : Fin N → BoundedPASent B
  neg : Fin N → BoundedPASent B
  pos_prov : ∀ i : Fin N, 𝗣𝗔 ⊢ (pos i).1
  neg_unprov : ∀ i : Fin N, ¬ (𝗣𝗔 ⊢ (neg i).1)

/-- Sentence at slot `i : Fin N` in batch world `w : BitVec N`. -/
def PASentenceBatch.sentAt {N B : ℕ} (batch : PASentenceBatch N B)
    (w : BitVec N) (i : Fin N) : BoundedPASent B :=
  if w.getLsbD i.val then batch.pos i else batch.neg i

@[simp] theorem PASentenceBatch.provable_sentAt_iff {N B : ℕ} (batch : PASentenceBatch N B)
    (w : BitVec N) (i : Fin N) :
    (𝗣𝗔 ⊢ (batch.sentAt w i).1) ↔ w.getLsbD i.val = true := by
  unfold PASentenceBatch.sentAt
  cases hw : w.getLsbD i.val
  · simp [batch.neg_unprov i]
  · simp [batch.pos_prov i]

/-- **Model 1 (`SummaryOnlyPAAgent N B T`)**: Pure `B`-bit context compaction across `T` boundaries
with **no** external `PADAGProof` certificate tape. -/
structure SummaryOnlyPAAgent (N B T : ℕ) where
  finalState : BitVec N → CompactingMemory N B T
  decide : CompactingMemory N B T → Fin N → Bool

/-- `A` commits a `𝗣𝗔` soundness violation on world `w` if it accepts an unprovable slot
`¬ (𝗣𝗔 ⊢ (batch.sentAt w i).1)`. -/
def HasPASoundnessError {N B T : ℕ} (batch : PASentenceBatch N B)
    (A : SummaryOnlyPAAgent N B T) (w : BitVec N) : Prop :=
  ∃ i : Fin N, A.decide (A.finalState w) i = true ∧ ¬ (𝗣𝗔 ⊢ (batch.sentAt w i).1)

/-- `A` commits a `𝗣𝗔` completeness failure on world `w` if it rejects a provable theorem slot
`𝗣𝗔 ⊢ (batch.sentAt w i).1`. -/
def HasPACompletenessError {N B T : ℕ} (batch : PASentenceBatch N B)
    (A : SummaryOnlyPAAgent N B T) (w : BitVec N) : Prop :=
  ∃ i : Fin N, A.decide (A.finalState w) i = false ∧ (𝗣𝗔 ⊢ (batch.sentAt w i).1)

/-- `A` fails `𝗣𝗔`-faithful retention on world `w` if it incurs either a `𝗣𝗔` soundness violation
or a `𝗣𝗔` completeness failure on `batch.sentAt w`. -/
def HasPABatchError {N B T : ℕ} (batch : PASentenceBatch N B)
    (A : SummaryOnlyPAAgent N B T) (w : BitVec N) : Prop :=
  HasPASoundnessError batch A w ∨ HasPACompletenessError batch A w

/-- Expected `𝗣𝗔`-batch error of `SummaryOnlyPAAgent` under uniform `w : BitVec N`. -/
noncomputable def summaryOnlyPAUniformError {N B T : ℕ}
    (batch : PASentenceBatch N B) (A : SummaryOnlyPAAgent N B T) : ℝ := by
  classical
  exact (Bounded.Dist.uniform N).expect fun w =>
    if HasPABatchError batch A w then 1 else 0

/-- Expected `𝗣𝗔`-batch error under a `50/50` mixture of `w` and fiber-preserving perturbation
`corrupt w` under uniform `w : BitVec N`. -/
noncomputable def summaryOnlyPAPerturbError {N B T : ℕ}
    (batch : PASentenceBatch N B) (A : SummaryOnlyPAAgent N B T)
    (corrupt : BitVec N → BitVec N) : ℝ := by
  classical
  exact (Bounded.Dist.uniform N).expect fun w =>
    (1 / 2 : ℝ) * (if HasPABatchError batch A w then 1 else 0) +
    (1 / 2 : ℝ) * (if HasPABatchError batch A (corrupt w) then 1 else 0)

theorem not_hasPABatchError_iff {N B T : ℕ} (batch : PASentenceBatch N B)
    (A : SummaryOnlyPAAgent N B T) (w : BitVec N) :
    ¬ HasPABatchError batch A w ↔
      ∀ i : Fin N, A.decide (A.finalState w) i = w.getLsbD i.val := by
  unfold HasPABatchError HasPASoundnessError HasPACompletenessError
  simp only [not_or, not_exists, not_and, batch.provable_sentAt_iff]
  constructor
  · rintro ⟨hS, hC⟩ i
    cases hd : A.decide (A.finalState w) i <;> cases hw : w.getLsbD i.val
    · rfl
    · exact False.elim (hC i hd hw)
    · exact False.elim (hS i hd fun htrue => Bool.false_ne_true (hw.symm.trans htrue))
    · rfl
  · intro heq
    refine ⟨fun i hd hnw => ?_, fun i hd hw => ?_⟩
    · rw [heq i] at hd; exact hnw hd
    · rw [heq i] at hd; rw [hw] at hd; cases hd

/-- **Sharpness at `T = 0` (`summaryOnly_zero_compactions_exact`)**:
With zero compactions (`T = 0`), a summary-only agent retains all `N` bits and achieves exact `0`
`𝗣𝗔` soundness and completeness error across all `2 ^ N` worlds. -/
theorem summaryOnly_zero_compactions_exact {N B : ℕ} (batch : PASentenceBatch N B) :
    let A : SummaryOnlyPAAgent N B 0 := ⟨id, fun (m : BitVec N) i => m.getLsbD i.val⟩
    (∀ w : BitVec N, ¬ HasPABatchError batch A w) ∧
    summaryOnlyPAUniformError batch A = 0 := by
  intro A
  have hno : ∀ w : BitVec N, ¬ HasPABatchError batch A w := fun w =>
    (not_hasPABatchError_iff batch A w).mpr fun _ => rfl
  refine ⟨hno, ?_⟩
  classical
  unfold summaryOnlyPAUniformError
  simp only [hno, ↓reduceIte]
  exact Bounded.Dist.expect_const _ 0

open Classical in
/-- **Model 1 Impossibility (`summaryOnly_pa_impossibility`)**:
For any `PASentenceBatch N B` with `B < N` and any `T ≥ 1` compaction boundaries, every `B`-bit
summary-only agent `A : SummaryOnlyPAAgent N B T` (without external proof certificates):
1. Commits a strict `𝗣𝗔` soundness or completeness error on at least `2 ^ N - 2 ^ B` worlds;
2. If `𝗣𝗔`-sound (`∀ w, ¬ HasPASoundnessError batch A w`), forgets provable `𝗣𝗔` theorems
   (`HasPACompletenessError`) on at least `2 ^ N - 2 ^ B` worlds;
3. If `𝗣𝗔`-complete (`∀ w, ¬ HasPACompletenessError batch A w`), hallucinates unprovable sentences
   as `𝗣𝗔` theorems (`HasPASoundnessError`) on at least `2 ^ N - 2 ^ B` worlds;
4. Incurs uniform expected `𝗣𝗔`-batch error `≥ 1 - 2 ^ (B - N)`;
5. Faces a fiber-preserving session perturbation `corrupt : BitVec N → BitVec N` deranging at
   least `2 ^ N - 2 ^ B` worlds on which expected `50/50` `𝗣𝗔`-batch error is
   `≥ (1 / 2) * (1 - 2 ^ (B - N))`. -/
theorem summaryOnly_pa_impossibility {N B T : ℕ} (batch : PASentenceBatch N B)
    (hBN : B < N) (hT : 1 ≤ T) (A : SummaryOnlyPAAgent N B T) :
    2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPABatchError batch A w).card ∧
    ((∀ w, ¬ HasPASoundnessError batch A w) →
      2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPACompletenessError batch A w).card) ∧
    ((∀ w, ¬ HasPACompletenessError batch A w) →
      2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPASoundnessError batch A w).card) ∧
    1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)) ≤ summaryOnlyPAUniformError batch A ∧
    (∃ corrupt : BitVec N → BitVec N,
      (∀ w, A.finalState (corrupt w) = A.finalState w) ∧
      2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => corrupt w ≠ w).card ∧
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))) ≤
        summaryOnlyPAPerturbError batch A corrupt) := by
  classical
  cases T with
  | zero => omega
  | succ T' =>
    let fState : BitVec N → BitVec B := A.finalState
    let fDec : BitVec B → Fin N → Bool := A.decide
    let okWorlds : Finset (BitVec N) := univ.filter fun w => ¬ HasPABatchError batch A w
    let errWorlds : Finset (BitVec N) := univ.filter fun w => HasPABatchError batch A w
    have hinj : Set.InjOn fState (↑okWorlds : Set (BitVec N)) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have h1 := (not_hasPABatchError_iff batch A w₁).mp (mem_filter.mp hw₁).2
      have h2 := (not_hasPABatchError_iff batch A w₂).mp (mem_filter.mp hw₂).2
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi1 : fDec (fState w₁) ⟨i, hi⟩ = w₁.getLsbD i := h1 ⟨i, hi⟩
      have hi2 : fDec (fState w₂) ⟨i, hi⟩ = w₂.getLsbD i := h2 ⟨i, hi⟩
      rw [← hi1, ← hi2, hEq]
    have hok_le : okWorlds.card ≤ 2 ^ B := by
      calc okWorlds.card
          ≤ (univ : Finset (BitVec B)).card :=
            Finset.card_le_card_of_injOn fState (fun _ _ => mem_univ _) hinj
        _ = 2 ^ B := by rw [Finset.card_univ, card_bitVec]
    have hpart : errWorlds.card + okWorlds.card = 2 ^ N := by
      have hdisj : Disjoint errWorlds okWorlds :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : errWorlds ∪ okWorlds = univ := by
        ext w
        simp only [Finset.mem_union, mem_filter, mem_univ, true_and, errWorlds, okWorlds]
        exact iff_true_intro (Classical.em _)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_bitVec]
    have herr_card : 2 ^ N - 2 ^ B ≤ errWorlds.card := by omega
    have hsound_imp : (∀ w, ¬ HasPASoundnessError batch A w) →
        2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPACompletenessError batch A w).card := by
      intro hNoS
      refine herr_card.trans (Finset.card_le_card fun w hw => ?_)
      rcases (mem_filter.mp hw).2 with hs | hc
      · exact (hNoS w hs).elim
      · exact mem_filter.mpr ⟨mem_univ _, hc⟩
    have hcomp_imp : (∀ w, ¬ HasPACompletenessError batch A w) →
        2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPASoundnessError batch A w).card := by
      intro hNoC
      refine herr_card.trans (Finset.card_le_card fun w hw => ?_)
      rcases (mem_filter.mp hw).2 with hs | hc
      · exact mem_filter.mpr ⟨mem_univ _, hs⟩
      · exact (hNoC w hc).elim
    have hpow_le : (2 : ℕ) ^ B ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hBN.le
    have hunif_err : 1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)) ≤ summaryOnlyPAUniformError batch A := by
      unfold summaryOnlyPAUniformError
      rw [Bounded.Dist.expect_uniform]
      have hsum_eq : (∑ x : BitVec N, if HasPABatchError batch A x then (1 : ℝ) else 0) =
          (errWorlds.card : ℝ) := by
        simp [errWorlds, Finset.sum_boole]
      rw [hsum_eq]
      have hcast : ((2 ^ N - 2 ^ B : ℕ) : ℝ) ≤ (errWorlds.card : ℝ) := Nat.cast_le.mpr herr_card
      have hsub_real : ((2 ^ N - 2 ^ B : ℕ) : ℝ) = (2 : ℝ) ^ N - (2 : ℝ) ^ B := by
        rw [Nat.cast_sub hpow_le]; push_cast; rfl
      have hzpow : (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)) = (2 : ℝ) ^ B * (2 : ℝ)⁻¹ ^ N := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
          inv_pow]
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      have h2N_cancel : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc 1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))
          = (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N - (2 : ℝ) ^ B) := by
            rw [hzpow]; linear_combination h2N_cancel.symm
        _ = (2 : ℝ)⁻¹ ^ N * ((2 ^ N - 2 ^ B : ℕ) : ℝ) := by rw [hsub_real]
        _ ≤ (2 : ℝ)⁻¹ ^ N * (errWorlds.card : ℝ) := mul_le_mul_of_nonneg_left hcast hpow_pos
    obtain ⟨corrupt, hfib, _, hderang⟩ := standalone_bounded_agent_impossibility hBN hT
      ⟨A.finalState, fun _ _ => true⟩
    have hderang' : 2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => corrupt w ≠ w).card := by
      simpa using hderang (fun _ => rfl)
    have hpert_ge : (1 / 2 : ℝ) * summaryOnlyPAUniformError batch A ≤
        summaryOnlyPAPerturbError batch A corrupt := by
      unfold summaryOnlyPAUniformError summaryOnlyPAPerturbError
      rw [Bounded.Dist.expect_uniform, Bounded.Dist.expect_uniform]
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ) ((2 : ℝ)⁻¹ ^ N), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hpow_pos
      have h2_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) *
          (if HasPABatchError batch A (corrupt w) then 1 else 0) := by
        split_ifs <;> norm_num
      linarith
    exact ⟨herr_card, hsound_imp, hcomp_imp, hunif_err,
      ⟨corrupt, hfib, hderang', le_trans (mul_le_mul_of_nonneg_left hunif_err (by norm_num)) hpert_ge⟩⟩

/-- **Model 2A (`uncheckedScratchpadPAAgent B hB`)**: Retains the `B`-bit sentence digest across `T`
compactions via `encodePASent B` / `decodeBoundedPASent B hB`, and reads an untrusted external
scratchpad entry `(claimedProv : Bool, P : PADAGProof)` **without** running `checkPADAG`. -/
def uncheckedScratchpadPAAgent (B : ℕ) (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) :
    ProstheticAgent (BoundedPASent B) (Bool × PADAGProof) B where
  encode := encodePASent B
  decode := decodeBoundedPASent B hB
  decode_encode := decodeBoundedPASent_encodePASent B hB
  verify := fun _ entry => entry.1

@[simp] theorem uncheckedScratchpadPAAgent_decideAt (B : ℕ)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B) (T : ℕ)
    (σ : BoundedPASent B) (entry : Bool × PADAGProof) :
    (uncheckedScratchpadPAAgent B hB).decideAt T σ entry = entry.1 := by
  unfold ProstheticAgent.decideAt
  rw [(uncheckedScratchpadPAAgent B hB).stateAfter_eq,
    (uncheckedScratchpadPAAgent B hB).decode_encode]
  rfl

open Classical in
/-- **Apples-to-Apples Shared-Domain `𝗣𝗔` Batch Separation Theorem
(`pa_batch_compaction_vs_prosthetic_separation`)**:
On **any** `PASentenceBatch N B` (`B < N`, `sentCode ⊥ < 2 ^ B`) and **any** compaction horizon
`T ≥ 1`, under the **identical `𝗣𝗔`-soundness & `𝗣𝗔`-completeness metric**:
1. **Model 1 (`SummaryOnlyPAAgent N B T` Fails):** Every `B`-bit summary-only agent without external
   proof certificates commits a `𝗣𝗔` soundness or completeness error on `≥ 2 ^ N - 2 ^ B` worlds
   (forgetting theorems on `≥ 2 ^ N - 2 ^ B` worlds if sound, hallucinating unprovable claims on
   `≥ 2 ^ N - 2 ^ B` worlds if complete), with uniform expected error `≥ 1 - 2 ^ (B - N)` and
   fiber-preserving perturbation error `≥ (1 / 2) * (1 - 2 ^ (B - N))`;
2. **Model 2A (`uncheckedScratchpadPAAgent` Soundness Collapse):** Without a sound verifier, forged
   scratchpad entry `(true, dagProofForgedBot)` causes `100%` soundness failure (`accepts` while
   `¬ (𝗣𝗔 ⊢ ·)`) on every unprovable slot `(batch.neg i)`;
3. **Model 2B (`paProstheticAgent B hB` Exact Zero Soundness & Completeness Error):** Retaining
   strictly `BitVec B` working memory per query and verifying external `PADAGProof` certificates via
   `checkPADAG`, `paProstheticAgent B hB` achieves:
   - **Zero `𝗣𝗔` soundness violations** across all `2 ^ N` worlds against **every** adversarial
     certificate table `π_adv : Fin N → PADAGProof` (`decideAt = true → 𝗣𝗔 ⊢ · ∧ ℕ↓[ℒₒᵣ] ⊧ ·`);
   - **Exact `0` `𝗣𝗔` soundness and completeness error across all `2 ^ N` worlds**: there exists an
     external certificate table `π_honest : Fin N → PADAGProof` such that for all `w : BitVec N`,
     all `i : Fin N`, and all corrupt fallbacks `π_adv : Fin N → PADAGProof` on unprovable slots,
     `(paProstheticAgent B hB).decideAt T (batch.sentAt w i)
        (if w.getLsbD i.val then π_honest i else π_adv i) = true ↔ (𝗣𝗔 ⊢ (batch.sentAt w i).1)`. -/
theorem pa_batch_compaction_vs_prosthetic_separation
    {N B T : ℕ} (batch : PASentenceBatch N B)
    (hB : sentCode (⊥ : ArithmeticSentence) < 2 ^ B)
    (hBN : B < N) (hT : 1 ≤ T) :
    (∀ A : SummaryOnlyPAAgent N B T,
      2 ^ N - 2 ^ B ≤ (univ.filter fun w : BitVec N => HasPABatchError batch A w).card ∧
      1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)) ≤ summaryOnlyPAUniformError batch A ∧
      ∃ corrupt : BitVec N → BitVec N,
        (∀ w, A.finalState (corrupt w) = A.finalState w) ∧
        (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))) ≤
          summaryOnlyPAPerturbError batch A corrupt) ∧
    (∀ i : Fin N,
      (uncheckedScratchpadPAAgent B hB).decideAt T (batch.neg i) (true, dagProofForgedBot) = true ∧
      ¬ (𝗣𝗔 ⊢ (batch.neg i).1)) ∧
    (∀ (w : BitVec N) (i : Fin N) (π_adv : Fin N → PADAGProof),
      (paProstheticAgent B hB).decideAt T (batch.sentAt w i) (π_adv i) = true →
      (𝗣𝗔 ⊢ (batch.sentAt w i).1) ∧ (ℕ↓[ℒₒᵣ] ⊧ (batch.sentAt w i).1)) ∧
    (∃ π_honest : Fin N → PADAGProof,
      ∀ (w : BitVec N) (i : Fin N) (π_adv : Fin N → PADAGProof),
        ((paProstheticAgent B hB).decideAt T (batch.sentAt w i)
          (if w.getLsbD i.val then π_honest i else π_adv i) = true ↔
            (𝗣𝗔 ⊢ (batch.sentAt w i).1))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    obtain ⟨hc, _, _, hu, ⟨corrupt, hfib, _, hp⟩⟩ := summaryOnly_pa_impossibility batch hBN hT A
    exact ⟨hc, hu, ⟨corrupt, hfib, hp⟩⟩
  · intro i
    exact ⟨uncheckedScratchpadPAAgent_decideAt B hB T (batch.neg i) (true, dagProofForgedBot),
      batch.neg_unprov i⟩
  · intro w i π_adv hAcc
    exact paProstheticAgent_sound hB hAcc
  · have hex : ∀ i : Fin N, ∃ P : PADAGProof,
        (paProstheticAgent B hB).decideAt T (batch.pos i) P = true := fun i =>
      (paProstheticAgent_complete_iff B hB T (batch.pos i)).mpr (batch.pos_prov i)
    choose π_honest hπ using hex
    refine ⟨π_honest, fun w i π_adv => ?_⟩
    rw [batch.provable_sentAt_iff]
    unfold PASentenceBatch.sentAt
    cases hw : w.getLsbD i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      intro hAcc
      exact batch.neg_unprov i (paProstheticAgent_sound hB hAcc).1
    · simp only [↓reduceIte, iff_true]
      exact hπ i

/-- Concrete `64`-slot `PASentenceBatch 64 32` pairing `PeanoMinus.Axiom.addZero` (`∀ x, x + 0 = x`)
against `⊥` inside `B = 32` bits of working memory. -/
def addZeroPABatch64 : PASentenceBatch 64 32 where
  pos := fun _ => ⟨PeanoMinus.Axiom.addZero, by decide⟩
  neg := fun _ => ⟨⊥, by decide⟩
  pos_prov := fun _ => (paProstheticAgent_sound (B := 32) (by decide)
    (T := 0) (σ := ⟨PeanoMinus.Axiom.addZero, by decide⟩) (P := dagProofAddZeroChain 0)
    (by rw [paProstheticAgent_decideAt]; exact (checkPADAG_dagProofAddZeroChain 0).1)).1
  neg_unprov := fun _ hProv => by
    obtain ⟨k, hk⟩ := pa_complete_dag hProv
    have hNat := proofSearchPA_sound_nat hk
    simp at hNat

open Classical in
/-- **Concrete Shared-Domain Separation at `B = 32, N = 64` with Unbounded Proof Depth `D`
(`pa_batch_separation_concrete_32_64`)**:
Evaluated on `addZeroPABatch64` (`2 ^ 64` theorem-batch worlds, `32`-bit working memory) at any
compaction horizon `T ≥ 1` and deduction depth `D : ℕ`:
- Every `32`-bit summary-only agent fails `𝗣𝗔`-provability on `≥ 2 ^ 64 - 2 ^ 32` worlds (expected
  error `≥ (1 / 2) * (1 - 2 ^ (-32))` under fiber-preserving perturbation);
- `uncheckedScratchpadPAAgent 32` suffers `100%` soundness failure (`accepts ⊥`) on
  `(true, dagProofForgedBot)`;
- `paProstheticAgent 32` coupled to `π_honest := fun _ => dagProofAddZeroChain D`
  (`3 * D + 1 ≤ dagProofLen`) achieves **exact `0` `𝗣𝗔` soundness and completeness error across
  all `2 ^ 64` worlds** against every adversarial `π_adv : Fin 64 → PADAGProof`. -/
theorem pa_batch_separation_concrete_32_64 (D T : ℕ) (hT : 1 ≤ T)
    (A : SummaryOnlyPAAgent 64 32 T) :
    let hB32 : sentCode (⊥ : ArithmeticSentence) < 2 ^ 32 := by decide
    (2 ^ 64 - 2 ^ 32 ≤
      (univ.filter fun w : BitVec 64 => HasPABatchError addZeroPABatch64 A w).card) ∧
    (∃ corrupt : BitVec 64 → BitVec 64,
      (∀ w, A.finalState (corrupt w) = A.finalState w) ∧
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-32 : ℤ)) ≤
        summaryOnlyPAPerturbError addZeroPABatch64 A corrupt) ∧
    ((uncheckedScratchpadPAAgent 32 hB32).decideAt T ⟨⊥, hB32⟩ (true, dagProofForgedBot) = true ∧
      ¬ (𝗣𝗔 ⊢ (⊥ : ArithmeticSentence))) ∧
    (3 * D + 1 ≤ dagProofLen (dagProofAddZeroChain D)) ∧
    (∀ (w : BitVec 64) (i : Fin 64) (π_adv : Fin 64 → PADAGProof),
      (paProstheticAgent 32 hB32).decideAt T (addZeroPABatch64.sentAt w i)
        (if w.getLsbD i.val then dagProofAddZeroChain D else π_adv i) = true ↔
          (𝗣𝗔 ⊢ (addZeroPABatch64.sentAt w i).1)) := by
  intro hB32
  classical
  have hSep := pa_batch_compaction_vs_prosthetic_separation addZeroPABatch64 hB32 (by decide) hT
  obtain ⟨hc, _, ⟨corrupt, hfib, hp⟩⟩ := hSep.1 A
  have hp' : (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-32 : ℤ)) ≤
      summaryOnlyPAPerturbError addZeroPABatch64 A corrupt := by
    simpa using hp
  obtain ⟨hchkD, hlenD⟩ := checkPADAG_dagProofAddZeroChain D
  refine ⟨hc, ⟨corrupt, hfib, hp'⟩, hSep.2.1 ⟨0, by decide⟩, hlenD, fun w i π_adv => ?_⟩
  rw [addZeroPABatch64.provable_sentAt_iff]
  unfold PASentenceBatch.sentAt addZeroPABatch64
  dsimp only
  cases hw : w.getLsbD i.val
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    rw [paProstheticAgent_rejects_falsum 32 hB32 T (π_adv i)]
    decide
  · simp only [↓reduceIte, iff_true, paProstheticAgent_decideAt]
    exact hchkD

/-- Closed binary-numeral reflexivity sentence `bnum k = bnum k` in `ℒₒᵣ`. -/
def bnumReflSent (k : ℕ) : ArithmeticSentence :=
  Semiformula.rel Language.ORing.Rel.eq ![bnum k, bnum k]

/-- Closed binary-numeral off-by-one sentence `bnum k = bnum (k + 1)` in `ℒₒᵣ`. -/
def bnumSuccNeSent (k : ℕ) : ArithmeticSentence :=
  Semiformula.rel Language.ORing.Rel.eq ![bnum k, bnum (k + 1)]

theorem bnumReflSent_injective : Function.Injective bnumReflSent := by
  intro i j h
  have htoks : toksOfForm (bnumReflSent i) = toksOfForm (bnumReflSent j) := congrArg toksOfForm h
  simp only [bnumReflSent, toksOfForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.cons.injEq, true_and] at htoks
  have hb : bnum i = bnum j := (toksOfTerm_prefix_inj htoks).1
  have hv := congrArg (fun t : ClosedSemiterm ℒₒᵣ 0 => t.valb (M := ℕ) ![]) hb
  simpa [bnum_val_nat] using hv

theorem bnumSuccNeSent_injective : Function.Injective bnumSuccNeSent := by
  intro i j h
  have htoks : toksOfForm (bnumSuccNeSent i) = toksOfForm (bnumSuccNeSent j) := congrArg toksOfForm h
  simp only [bnumSuccNeSent, toksOfForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.cons.injEq, true_and] at htoks
  have hb : bnum i = bnum j := (toksOfTerm_prefix_inj htoks).1
  have hv := congrArg (fun t : ClosedSemiterm ℒₒᵣ 0 => t.valb (M := ℕ) ![]) hb
  simpa [bnum_val_nat] using hv

theorem bnumReflSent_provable (k : ℕ) : 𝗣𝗔 ⊢ bnumReflSent k :=
  Arithmetic.complete.{0} 𝗣𝗔 (bnumReflSent k) fun V _ _ => by
    simp [bnumReflSent, models_iff, Semiformula.eval_rel]
    rfl

theorem bnumSuccNeSent_unprovable (k : ℕ) : ¬ (𝗣𝗔 ⊢ bnumSuccNeSent k) := by
  intro hProv
  obtain ⟨m, hm⟩ := pa_complete_dag hProv
  have hNat : ℕ↓[ℒₒᵣ] ⊧ bnumSuccNeSent k := proofSearchPA_sound_nat hm
  simp only [bnumSuccNeSent, models_iff, Semiformula.eval_rel, bnum] at hNat
  change (bnumAux k : Semiterm ℒₒᵣ Empty 0).val ![] Empty.elim =
    (bnumAux (k + 1) : Semiterm ℒₒᵣ Empty 0).val ![] Empty.elim at hNat
  rw [bnumAux_val, bnumAux_val] at hNat
  simp only [Arithmetic.natCast_nat] at hNat
  omega

private theorem sentCode_eq_bnum_lt {a b B : ℕ} (ha : a < 4096) (hb : b < 4096) (hB : 700 ≤ B) :
    sentCode (Semiformula.rel Language.ORing.Rel.eq ![bnum a, bnum b]) < 2 ^ B := by
  have hlog_a : Nat.log2 a ≤ 11 := by
    by_cases h0 : a = 0
    · simp [h0]
    · have hlt : Nat.log2 a < 12 := (Nat.log2_lt h0).mpr (by omega)
      omega
  have hlog_b : Nat.log2 b ≤ 11 := by
    by_cases h0 : b = 0
    · simp [h0]
    · have hlt : Nat.log2 b < 12 := (Nat.log2_lt h0).mpr (by omega)
      omega
  set σ : ArithmeticSentence := Semiformula.rel Language.ORing.Rel.eq ![bnum a, bnum b]
  have hlen_a := bnum_tokLen_le a
  have hlen_b := bnum_tokLen_le b
  have h5len : 5 * (toksOfForm σ).length ≤ B := by
    simp only [σ, toksOfForm, List.length_cons, List.length_append,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have h1 : sentCode σ < TOK_BASE ^ (toksOfForm σ).length :=
    encodeTokens_lt fun t ht => by
      have hm := toksOfForm_mem σ ht
      unfold TOK_BASE; omega
  have h2 : TOK_BASE ^ (toksOfForm σ).length = 2 ^ (5 * (toksOfForm σ).length) := by
    rw [show TOK_BASE = 2 ^ 5 by rfl, ← pow_mul]
  have h3 : 2 ^ (5 * (toksOfForm σ).length) ≤ 2 ^ B :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h5len
  rw [h2] at h1
  exact lt_of_lt_of_le h1 h3

/-- Concrete `2,048`-slot `PASentenceBatch 2048 700` (`B = 700 < N = 2048`) whose `2,048` positive
theorems `bnum i = bnum i` and `2,048` negative sentences `bnum i = bnum (i + 1)` are **all
pairwise syntactically distinct** yet every single sentence fits inside `BoundedPASent 700` via
`O(log₂ i)` binary numerals. -/
def distinctEqPABatch : PASentenceBatch 2048 700 where
  pos := fun i => ⟨bnumReflSent i.val, sentCode_eq_bnum_lt (by omega) (by omega) le_rfl⟩
  neg := fun i => ⟨bnumSuccNeSent i.val, sentCode_eq_bnum_lt (by omega) (by omega) le_rfl⟩
  pos_prov := fun i => bnumReflSent_provable i.val
  neg_unprov := fun i => bnumSuccNeSent_unprovable i.val

open Classical in
/-- **Pairwise-Distinct Binary-Numeral Shared-Domain Separation (`B = 700, N = 2048`)**:
Across `2,048` pairwise syntactically distinct arithmetic equations (`2 ^ 2048` batch worlds) at
`B = 700` bits of working memory and any compaction horizon `T ≥ 1`, every `700`-bit summary-only
agent fails `𝗣𝗔`-provability on at least `2 ^ 2048 - 2 ^ 700` worlds, whereas `paProstheticAgent 700`
achieves exact `0` `𝗣𝗔` soundness and completeness error across all `2 ^ 2048` worlds. -/
theorem pa_batch_separation_distinct_equations (T : ℕ) (hT : 1 ≤ T) :
    let hB700 : sentCode (⊥ : ArithmeticSentence) < 2 ^ 700 :=
      sentCode_falsum_lt_two_pow (by decide)
    Function.Injective (fun i : Fin 2048 => (distinctEqPABatch.pos i).1) ∧
    Function.Injective (fun i : Fin 2048 => (distinctEqPABatch.neg i).1) ∧
    (∀ A : SummaryOnlyPAAgent 2048 700 T,
      2 ^ 2048 - 2 ^ 700 ≤
        (univ.filter fun w : BitVec 2048 => HasPABatchError distinctEqPABatch A w).card ∧
      1 - (2 : ℝ) ^ ((-1348 : ℤ)) ≤ summaryOnlyPAUniformError distinctEqPABatch A) ∧
    (∃ π_honest : Fin 2048 → PADAGProof,
      ∀ (w : BitVec 2048) (i : Fin 2048) (π_adv : Fin 2048 → PADAGProof),
        (paProstheticAgent 700 hB700).decideAt T (distinctEqPABatch.sentAt w i)
          (if w.getLsbD i.val then π_honest i else π_adv i) = true ↔
            (𝗣𝗔 ⊢ (distinctEqPABatch.sentAt w i).1)) := by
  intro hB700
  classical
  have hSep := pa_batch_compaction_vs_prosthetic_separation distinctEqPABatch hB700 (by decide) hT
  refine ⟨?_, ?_, ?_, hSep.2.2.2⟩
  · intro i j h
    exact Fin.ext (bnumReflSent_injective h)
  · intro i j h
    exact Fin.ext (bnumSuccNeSent_injective h)
  · intro A
    obtain ⟨hc, hu, _⟩ := hSep.1 A
    refine ⟨hc, ?_⟩
    simpa using hu

end ApplesToApplesSeparation

end SOA.Agency.Compaction
